import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
A parsimonious truth-table encoding of acyclic fan-in-two Boolean circuits.
Each gate adds one variable and four clauses of width three. Repeated inputs,
unused inputs and arbitrary binary truth tables are allowed. This proves the
unique-extension part of `prop:sparse-compiled-subexp`, not the construction
of its balanced population-count circuit or any machine-runtime bound.
-/
namespace PhdThesisLean.CountingCircuitCNF
set_option backward.isDefEq.respectTransparency false

abbrev Literal (α : Type) := α × Bool
abbrev CNF (α : Type) := List (List (Literal α))

def Satisfies {α : Type} (f : CNF α) (x : α → Bool) : Prop :=
  ∀ clause ∈ f, ∃ l ∈ clause, x l.1 = l.2

/-- Executable evaluation of the actual clause lists. -/
def check {α : Type} (f : CNF α) (x : α → Bool) : Bool :=
  f.all fun cl => cl.any fun l => x l.1 == l.2

@[simp] theorem check_eq_true {α : Type} (f : CNF α) (x : α → Bool) :
    check f x = true ↔ Satisfies f x := by
  simp [check, Satisfies]

instance {α : Type} (f : CNF α) (x : α → Bool) : Decidable (Satisfies f x) :=
  decidable_of_iff (check f x = true) (check_eq_true f x)

def rename {α β : Type} (f : CNF α) (e : α → β) : CNF β :=
  f.map (List.map fun l => (e l.1, l.2))

@[simp] theorem satisfies_rename {α β : Type} (f : CNF α)
    (e : α → β) (x : β → Bool) :
    Satisfies (rename f e) x ↔ Satisfies f (x ∘ e) := by
  simp [Satisfies, rename]

@[simp] theorem satisfies_append {α : Type} (f g : CNF α) (x : α → Bool) :
    Satisfies (f ++ g) x ↔ Satisfies f x ∧ Satisfies g x := by
  simp [Satisfies, or_imp, forall_and]

/-- Renumbering by a bijection changes no assignment multiplicity. -/
def renameEquiv {α β : Type} (f : CNF α) (e : α ≃ β) :
    {x : α → Bool // Satisfies f x} ≃
      {y : β → Bool // Satisfies (rename f e) y} where
  toFun x := ⟨x.1 ∘ e.symm, by simpa [Function.comp_def] using x.2⟩
  invFun y := ⟨y.1 ∘ e, (satisfies_rename f e y.1).mp y.2⟩
  left_inv x := Subtype.ext (by funext a; simp)
  right_inv y := Subtype.ext (by funext b; simp)

/-- Binary truth tables and constants. Constants also support circuits with
no input variables. Unary operations ignore one of a binary gate's arguments. -/
inductive Gate (α : Type) where
  | binary (left right : α) (op : Bool → Bool → Bool)
  | constant (value : Bool)

def Gate.value {α : Type} : Gate α → (α → Bool) → Bool
  | .binary l r op, x => op (x l) (x r)
  | .constant b, _ => b

/-- For each binary input pair, forbid exactly the incorrect output. `none`
is the fresh output wire. Constant gates repeat their output literal so that
every gate has the same exact four-clause, width-three format. -/
def Gate.cnf {α : Type} : Gate α → CNF (Option α)
  | .binary l r op =>
    [false, true].flatMap fun a => [false, true].map fun b =>
      [(some l, !a), (some r, !b), (none, op a b)]
  | .constant b => List.replicate 4 [(none, b), (none, b), (none, b)]

@[simp] theorem Gate.cnf_length {α : Type} (g : Gate α) : g.cnf.length = 4 := by
  cases g <;> simp [Gate.cnf]

theorem Gate.cnf_width {α : Type} (g : Gate α) :
    ∀ cl ∈ g.cnf, cl.length = 3 := by
  cases g <;> simp [Gate.cnf]

@[simp] theorem Gate.satisfies_cnf {α : Type} (g : Gate α) (x : Option α → Bool) :
    Satisfies g.cnf x ↔ x none = g.value (x ∘ some) := by
  cases g with
  | constant b => simp [Satisfies, Gate.cnf, Gate.value]
  | binary l r op =>
    simp only [Satisfies, Gate.cnf, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, forall_eq_or_imp, exists_eq_or_imp,
      Gate.value, Function.comp_apply]
    cases x (some l) <;> cases x (some r) <;> simp

/-- A gate can only refer to existing wires. The next stage receives exactly
one new wire. This indexed syntax rules out cycles and forward references. -/
inductive Circuit : Type → Type 1 where
  | nil {α : Type} : Circuit α
  | cons {α : Type} (gate : Gate α) (rest : Circuit (Option α)) : Circuit α

namespace Circuit

def Wires {α : Type} : Circuit α → Type
  | .nil => α
  | .cons _ c => c.Wires

def gates {α : Type} : Circuit α → ℕ
  | .nil => 0
  | .cons _ c => c.gates + 1

def input {α : Type} : (c : Circuit α) → α → c.Wires
  | .nil => id
  | .cons _ c => c.input ∘ some

def eval {α : Type} : (c : Circuit α) → (α → Bool) → (c.Wires → Bool)
  | .nil, x => x
  | .cons g c, x => c.eval (fun v => v.elim (g.value x) x)

def cnf {α : Type} : (c : Circuit α) → CNF c.Wires
  | .nil => []
  | .cons g c => rename g.cnf c.input ++ c.cnf

@[instance_reducible] def wiresFintype {α : Type} (c : Circuit α) (i : Fintype α) : Fintype c.Wires :=
  match c with
  | .nil => i
  | .cons _ c => c.wiresFintype (letI := i; inferInstance)

instance instFintypeWires {α : Type} [Fintype α] (c : Circuit α) : Fintype c.Wires :=
  c.wiresFintype inferInstance

@[simp] theorem wires_card {α : Type} [Fintype α] (c : Circuit α) :
    Fintype.card c.Wires = Fintype.card α + c.gates := by
  revert ‹Fintype α›
  induction c with
  | nil => intro; simp [Wires, gates]
  | cons g c ih =>
    intro
    simpa [Wires, gates, instFintypeWires, wiresFintype, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

@[simp] theorem eval_input {α : Type} (c : Circuit α) (x : α → Bool) :
    c.eval x ∘ c.input = x := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    funext a
    exact congrFun (ih (fun v => v.elim (g.value x) x)) (some a)

/-- The gate constraints characterize exactly the deterministic circuit
extension of the assignment on the original input wires. -/
theorem satisfies_iff_eval {α : Type} (c : Circuit α) (w : c.Wires → Bool) :
    Satisfies c.cnf w ↔ w = c.eval (w ∘ c.input) := by
  induction c with
  | nil => simp [cnf, Satisfies, eval, input]
  | cons g c ih =>
    simp only [cnf, satisfies_append, satisfies_rename, Gate.satisfies_cnf, ih]
    constructor
    · rintro ⟨hg, hw⟩
      have he : w ∘ c.input = fun v => v.elim
          (g.value (w ∘ (c.input ∘ some))) (w ∘ (c.input ∘ some)) := by
        funext v
        cases v with
        | none => exact hg
        | some a => rfl
      simpa only [eval, input] using hw.trans (congrArg c.eval he)
    · intro hw
      have he : w ∘ c.input = fun v => v.elim
          (g.value (w ∘ (c.input ∘ some))) (w ∘ (c.input ∘ some)) :=
        (congrArg (fun f => f ∘ c.input) hw).trans (c.eval_input _)
      constructor
      · have hn := congrFun he none
        have hs : (w ∘ c.input) ∘ some = w ∘ (c.input ∘ some) := rfl
        simpa only [Option.elim_none, hs] using hn
      · rw [he]
        exact hw

@[simp] theorem eval_satisfies {α : Type} (c : Circuit α) (x : α → Bool) :
    Satisfies c.cnf (c.eval x) := by
  rw [satisfies_iff_eval, eval_input]

theorem unique_extension {α : Type} (c : Circuit α) (x : α → Bool) :
    ∃! w, Satisfies c.cnf w ∧ w ∘ c.input = x := by
  refine ⟨c.eval x, ⟨c.eval_satisfies x, c.eval_input x⟩, ?_⟩
  intro w hw
  rw [c.satisfies_iff_eval] at hw
  exact hw.1.trans (congrArg c.eval hw.2)

@[simp] theorem cnf_length {α : Type} (c : Circuit α) :
    c.cnf.length = 4 * c.gates := by
  induction c with
  | nil => simp [cnf, gates]
  | cons g c ih => simp [cnf, rename, ih, gates]; omega

theorem cnf_width {α : Type} (c : Circuit α) :
    ∀ cl ∈ c.cnf, cl.length = 3 := by
  induction c with
  | nil => simp [cnf]
  | cons g c ih =>
    intro cl hc
    simp only [cnf, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hc
      simpa using g.cnf_width old ho
    · exact ih cl hc

/-- Force an existing output wire to true with a unit clause. No padding
variables are introduced, so the counting bijection is preserved. -/
def accepting {α : Type} (c : Circuit α) (out : c.Wires) : CNF c.Wires :=
  c.cnf ++ [[(out, true)]]

@[simp] theorem satisfies_accepting {α : Type} (c : Circuit α)
    (out : c.Wires) (w : c.Wires → Bool) :
    Satisfies (c.accepting out) w ↔ Satisfies c.cnf w ∧ w out = true := by
  simp only [accepting, satisfies_append]
  simp [Satisfies]

@[simp] theorem accepting_length {α : Type} (c : Circuit α) (out : c.Wires) :
    (c.accepting out).length = 4 * c.gates + 1 := by simp [accepting]

theorem accepting_width {α : Type} (c : Circuit α) (out : c.Wires) :
    ∀ cl ∈ c.accepting out, cl.length ≤ 3 := by
  intro cl hc
  rcases List.mem_append.mp hc with hc | hc
  · exact (c.cnf_width cl hc).le
  · obtain rfl := List.mem_singleton.mp hc
    simp

/-- Restriction to the original inputs and circuit evaluation are inverse
maps, even when some input wires are unused. -/
def acceptingEquiv {α : Type} (c : Circuit α) (out : c.Wires) :
    {x : α → Bool // c.eval x out = true} ≃
      {w : c.Wires → Bool // Satisfies (c.accepting out) w} where
  toFun x := ⟨c.eval x, (c.satisfies_accepting out _).mpr ⟨c.eval_satisfies x, x.2⟩⟩
  invFun w := ⟨w.1 ∘ c.input, by
    obtain ⟨hc, ho⟩ := (c.satisfies_accepting out _).mp w.2
    rw [← (c.satisfies_iff_eval w.1).mp hc]
    exact ho⟩
  left_inv x := Subtype.ext (c.eval_input x.1)
  right_inv w := Subtype.ext (by
    exact ((c.satisfies_iff_eval w.1).mp
      ((c.satisfies_accepting out _).mp w.2).1).symm)

/-- Exact assignment counts, not just equisatisfiability. -/
theorem count_accepting {α : Type} [Fintype α] (c : Circuit α) (out : c.Wires) :
    Nat.card {w : c.Wires → Bool // Satisfies (c.accepting out) w} =
      Nat.card {x : α → Bool // c.eval x out = true} :=
  Nat.card_congr (c.acceptingEquiv out).symm

/-- Export to consecutive variable identifiers. This is only a finite
renumbering theorem; no binary serialization or construction runtime is claimed. -/
noncomputable def indexed {α : Type} [Fintype α] (c : Circuit α) (out : c.Wires) :
    CNF (Fin (Fintype.card c.Wires)) :=
  rename (c.accepting out) (Fintype.equivFin c.Wires)

@[simp] theorem indexed_length {α : Type} [Fintype α] (c : Circuit α)
    (out : c.Wires) : (c.indexed out).length = 4 * c.gates + 1 := by
  simp [indexed, rename]

theorem indexed_width {α : Type} [Fintype α] (c : Circuit α) (out : c.Wires) :
    ∀ cl ∈ c.indexed out, cl.length ≤ 3 := by
  intro cl hc
  obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hc
  simpa using c.accepting_width out old ho

theorem count_indexed {α : Type} [Fintype α] (c : Circuit α) (out : c.Wires) :
    Nat.card {w : Fin (Fintype.card c.Wires) → Bool // Satisfies (c.indexed out) w} =
      Nat.card {x : α → Bool // c.eval x out = true} := by
  calc
    _ = Nat.card {w : c.Wires → Bool // Satisfies (c.accepting out) w} :=
      Nat.card_congr (renameEquiv (c.accepting out) (Fintype.equivFin c.Wires)).symm
    _ = _ := c.count_accepting out

/-- Combined exact size and counting guarantee for the exported 3-CNF. -/
theorem parsimonious_encoding {α : Type} [Fintype α] (c : Circuit α)
    (out : c.Wires) :
    Fintype.card c.Wires = Fintype.card α + c.gates ∧
    (c.indexed out).length = 4 * c.gates + 1 ∧
    (∀ cl ∈ c.indexed out, cl.length ≤ 3) ∧
    Nat.card {w : Fin (Fintype.card c.Wires) → Bool // Satisfies (c.indexed out) w} =
      Nat.card {x : α → Bool // c.eval x out = true} :=
  ⟨c.wires_card, c.indexed_length out, c.indexed_width out, c.count_indexed out⟩

end Circuit
end PhdThesisLean.CountingCircuitCNF
