import PhdThesisLean.CountingCircuitCNF

/-!
Balanced population counting by actual fan-in-two circuits. Gate counts measure
syntax, not machine time. The threshold comparator and domain compiler are
separate obligations.
-/
namespace PhdThesisLean.BalancedPopulationCount
open CountingCircuitCNF
set_option backward.isDefEq.respectTransparency false

namespace Circuit

def append {α : Type} (c : CountingCircuitCNF.Circuit α)
    (d : CountingCircuitCNF.Circuit c.Wires) : CountingCircuitCNF.Circuit α :=
  match c with
  | .nil => d
  | .cons g c => .cons g (append c d)

def appendEquiv {α : Type} (c : CountingCircuitCNF.Circuit α)
    (d : CountingCircuitCNF.Circuit c.Wires) : (append c d).Wires ≃ d.Wires :=
  match c with
  | .nil => Equiv.refl _
  | .cons _ c => appendEquiv c d

@[simp] theorem append_gates {α : Type} (c : CountingCircuitCNF.Circuit α)
    (d : CountingCircuitCNF.Circuit c.Wires) : (append c d).gates = c.gates + d.gates := by
  induction c with
  | nil => simp [append, CountingCircuitCNF.Circuit.gates]
  | cons g c ih => simp [append, CountingCircuitCNF.Circuit.gates, ih, Nat.add_assoc, Nat.add_comm]

@[simp] theorem append_eval {α : Type} (c : CountingCircuitCNF.Circuit α)
    (d : CountingCircuitCNF.Circuit c.Wires) (x : α → Bool) (w : d.Wires) :
    (append c d).eval x ((appendEquiv c d).symm w) = d.eval (c.eval x) w := by
  induction c with
  | nil => rfl
  | cons g c ih => exact ih _ _ _

end Circuit

/-- A circuit with a little-endian list of output wires. -/
structure Counter (α : Type) where
  circuit : CountingCircuitCNF.Circuit α
  output : List circuit.Wires

def Counter.bits {α : Type} (c : Counter α) (x : α → Bool) : List Bool :=
  c.output.map (c.circuit.eval x)

def value : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs

/-- Five binary gates implement one full adder. -/
def full {α : Type} (a b carry : α) : CountingCircuitCNF.Circuit α :=
  .cons (.binary a b Bool.xor)
  (.cons (.binary none (some carry) Bool.xor)
  (.cons (.binary (some (some a)) (some (some b)) Bool.and)
  (.cons (.binary (some (some none)) (some (some (some carry))) Bool.and)
  (.cons (.binary (some none) none Bool.or) .nil))))

abbrev lift5 {α : Type} (a : α) : Option (Option (Option (Option (Option α)))) :=
  some (some (some (some (some a))))

abbrev sumWire {α : Type} : Option (Option (Option (Option (Option α)))) :=
  some (some (some none))

@[simp] theorem full_gates {α : Type} (a b c : α) : (full a b c).gates = 5 := rfl

@[simp] theorem full_old {α : Type} (a b c w : α) (x : α → Bool) :
    (full a b c).eval x (lift5 w) = x w := rfl

theorem full_value {α : Type} (a b c : α) (x : α → Bool) :
    ((full a b c).eval x sumWire).toNat + 2 * ((full a b c).eval x none).toNat =
      (x a).toNat + (x b).toNat + (x c).toNat := by
  simp only [full, CountingCircuitCNF.Circuit.eval, Gate.value, sumWire,
    Option.elim_some, Option.elim_none]
  cases x a <;> cases x b <;> cases x c <;> decide

/-- Ripple addition of paired equal-width operands; the final carry is retained. -/
def ripple {α : Type} (pairs : List (α × α)) (carry : α) : Counter α :=
  match pairs with
  | [] => ⟨.nil, [carry]⟩
  | (a,b) :: ps =>
    let tail := ripple (ps.map fun p => (lift5 p.1, lift5 p.2)) (none : (full a b carry).Wires)
    ⟨Circuit.append (full a b carry) tail.circuit,
      (Circuit.appendEquiv _ _).symm (tail.circuit.input sumWire) ::
        tail.output.map (Circuit.appendEquiv _ _).symm⟩
termination_by pairs.length

@[simp] theorem add_length {α : Type} (ps : List (α × α)) (c : α) :
    (ripple ps c).output.length = ps.length + 1 := by
  cases ps with
  | nil => rw [ripple.eq_1]; rfl
  | cons p ps =>
    rcases p with ⟨a,b⟩
    rw [ripple.eq_2]
    simp only [ List.length_cons, List.length_map]
    rw [add_length (ps.map fun p => (lift5 p.1, lift5 p.2))]
    simp [Nat.add_comm]
termination_by ps.length

@[simp] theorem add_gates {α : Type} (ps : List (α × α)) (c : α) :
    (ripple ps c).circuit.gates = 5 * ps.length := by
  cases ps with
  | nil => rw [ripple.eq_1]; rfl
  | cons p ps =>
    rcases p with ⟨a,b⟩
    rw [ripple.eq_2]
    simp only [ Circuit.append_gates, full_gates, List.length_cons]
    rw [add_gates (ps.map fun p => (lift5 p.1, lift5 p.2))]
    simp; omega
termination_by ps.length

theorem add_correct {α : Type} (ps : List (α × α)) (c : α) (x : α → Bool) :
    value ((ripple ps c).bits x) =
      value (ps.map fun p => x p.1) + value (ps.map fun p => x p.2) + (x c).toNat := by
  cases ps with
  | nil => rw [ripple.eq_1]; simp [Counter.bits, value, CountingCircuitCNF.Circuit.eval]
  | cons p ps =>
    rcases p with ⟨a,b⟩
    rw [ripple.eq_2]
    simp only [ Counter.bits, List.map_cons, List.map_map, value]
    simp only [Function.comp_def, Circuit.append_eval]
    have hi := add_correct (ps.map fun p => (lift5 p.1, lift5 p.2))
      (none : (full a b c).Wires) ((full a b c).eval x)
    simp only [Counter.bits, List.map_map, Function.comp_def, full_old] at hi
    have he := congrFun (CountingCircuitCNF.Circuit.eval_input
      (ripple (ps.map fun p => (lift5 p.1, lift5 p.2)) (none : (full a b c).Wires)).circuit
      ((full a b c).eval x)) sumWire
    simp only [Function.comp_apply] at he
    rw [he, hi]
    have hf := full_value a b c x
    omega
termination_by ps.length

/-- Compose two counters, then add their equal-width outputs. The zero carry
is a constrained constant gate, never a new independent input. -/
def join {α : Type} (l : Counter α) (r : Counter l.circuit.Wires) : Counter α :=
  let ps := (l.output.map r.circuit.input).zip r.output
  let s := ripple (ps.map fun p => (some p.1, some p.2)) none
  let t := CountingCircuitCNF.Circuit.cons (.constant false) s.circuit
  ⟨Circuit.append l.circuit (Circuit.append r.circuit t),
    s.output.map (fun w => (Circuit.appendEquiv l.circuit _).symm
      ((Circuit.appendEquiv r.circuit t).symm w))⟩

@[simp] theorem join_length {α : Type} (l : Counter α) (r : Counter l.circuit.Wires)
    (h : l.output.length = r.output.length) :
    (join l r).output.length = l.output.length + 1 := by
  dsimp only [join]
  rw [List.length_map, add_length]
  simp [h]

theorem join_gates {α : Type} (l : Counter α) (r : Counter l.circuit.Wires)
    (h : l.output.length = r.output.length) :
    (join l r).circuit.gates = l.circuit.gates + r.circuit.gates + 5*l.output.length + 1 := by
  simp [join, CountingCircuitCNF.Circuit.gates, h]; omega

theorem join_correct {α : Type} (l : Counter α) (r : Counter l.circuit.Wires)
    (h : l.output.length = r.output.length) (x : α → Bool) :
    value ((join l r).bits x) = value (l.bits x) + value (r.bits (l.circuit.eval x)) := by
  let ps := (l.output.map r.circuit.input).zip r.output
  let y := r.circuit.eval (l.circuit.eval x)
  have hi := add_correct (ps.map fun p => (some p.1, some p.2))
    none (fun v : Option r.circuit.Wires => v.elim false y)
  simp only [List.map_map, Function.comp_def, Option.elim_some, Option.elim_none,
    Bool.toNat_false, Nat.add_zero] at hi
  have hf : ps.map Prod.fst = l.output.map r.circuit.input := by
    apply List.map_fst_zip; simpa using h.le
  have hs : ps.map Prod.snd = r.output := by
    apply List.map_snd_zip; simpa using h.ge
  have hleft : ps.map (fun p => y p.1) = l.bits x := by
    change (ps.map (y ∘ Prod.fst)) = _
    rw [← List.map_map, hf, List.map_map]
    congr 1
    exact r.circuit.eval_input _
  have hright : ps.map (fun p => y p.2) = r.bits (l.circuit.eval x) := by
    change (ps.map (y ∘ Prod.snd)) = _
    rw [← List.map_map, hs]; rfl
  rw [hleft, hright] at hi
  convert hi using 1
  all_goals
    simp [join, Counter.bits, List.map_map, Function.comp_def,
      CountingCircuitCNF.Circuit.eval, Gate.value, ps, y]

/-- Every leaf at level h is at exactly depth h. -/
inductive Tree (α : Type) : ℕ → Type where
  | leaf (wire : α) : Tree α 0
  | fork {h : ℕ} (left right : Tree α h) : Tree α (h+1)

def Tree.map {α β : Type} (f : α → β) : {h : ℕ} → Tree α h → Tree β h
  | _, .leaf a => .leaf (f a)
  | _, .fork l r => .fork (l.map f) (r.map f)

def Tree.total {α : Type} (x : α → Bool) : {h : ℕ} → Tree α h → ℕ
  | _, .leaf a => (x a).toNat
  | _, .fork l r => l.total x + r.total x

@[simp] theorem Tree.total_map {α β : Type} (f : α → β) (x : β → Bool)
    {h : ℕ} (t : Tree α h) : (t.map f).total x = t.total (x ∘ f) := by
  induction t with
  | leaf a => rfl
  | fork l r il ir => simp [Tree.map, Tree.total, il, ir]

/-- Balanced tree of ripple adders. -/
def count {α : Type} : {h : ℕ} → Tree α h → Counter α
  | _, .leaf a => ⟨.nil, [a]⟩
  | _, .fork l r =>
    let cl := count l
    join cl (count (r.map cl.circuit.input))
termination_by h => h

def gateCount : ℕ → ℕ
  | 0 => 0
  | h+1 => 2*gateCount h + 5*(h+1) + 1

@[simp] theorem count_length {α : Type} {h : ℕ} (t : Tree α h) :
    (count t).output.length = h+1 := by
  cases t with
  | leaf a => rw [count.eq_1]; rfl
  | fork l r =>
    rw [count.eq_2]
    rw [join_length _ _ (by rw [count_length l, count_length])]
    rw [count_length l]
termination_by h

@[simp] theorem count_gates {α : Type} {h : ℕ} (t : Tree α h) :
    (count t).circuit.gates = gateCount h := by
  cases t with
  | leaf a => rw [count.eq_1]; rfl
  | fork l r =>
    rw [count.eq_2]
    rw [join_gates _ _ (by rw [count_length l, count_length])]
    rw [count_gates l, count_gates, count_length l]
    simp [gateCount]; omega
termination_by h

theorem count_correct {α : Type} {h : ℕ} (t : Tree α h) (x : α → Bool) :
    value ((count t).bits x) = t.total x := by
  cases t with
  | leaf a => rw [count.eq_1]; simp [Counter.bits, value, Tree.total, CountingCircuitCNF.Circuit.eval]
  | fork l r =>
    rw [count.eq_2]
    rw [join_correct _ _ (by rw [count_length l, count_length])]
    rw [count_correct l, count_correct, Tree.total_map, CountingCircuitCNF.Circuit.eval_input]
    rfl
termination_by h

/-- Exact finite identity replaces the informal infinite series estimate. -/
theorem gateCount_exact (h : ℕ) : gateCount h + 5*h + 11 = 11*2^h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [gateCount, pow_succ]; omega

theorem gateCount_linear (h : ℕ) : gateCount h ≤ 11*2^h := by
  have := gateCount_exact h
  omega

/-- Fill a complete tree with the given wires in order and zero padding. -/
def Tree.ofList {α : Type} : (h : ℕ) → List α → α → Tree α h
  | 0, xs, z => .leaf (xs.headD z)
  | h+1, xs, z => .fork (ofList h (xs.take (2^h)) z) (ofList h (xs.drop (2^h)) z)

theorem Tree.ofList_total {α : Type} (h : ℕ) (xs : List α) (z : α)
    (x : α → Bool) (hz : x z = false) (hlen : xs.length ≤ 2^h) :
    (ofList h xs z).total x = (xs.map fun a => (x a).toNat).sum := by
  induction h generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [ofList, total, hz]
    | cons a as =>
      have he : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst as
      simp [ofList, total]
  | succ h ih =>
    simp only [ofList, total]
    rw [ih (xs.take (2^h)) (by simp), ih (xs.drop (2^h)) (by
      simp only [List.length_drop]; simp only [pow_succ] at hlen; omega)]
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]

/-- Arbitrary input length, including empty lists. A single constrained false
wire supplies every padded leaf; repeated inputs retain their multiplicities. -/
def population {α : Type} (xs : List α) : Counter α :=
  let h := if xs.isEmpty then 0 else Nat.log 2 xs.length + 1
  let c := count (Tree.ofList h (xs.map some) none)
  ⟨.cons (.constant false) c.circuit, c.output⟩

theorem population_correct {α : Type} (xs : List α) (x : α → Bool) :
    value ((population xs).bits x) = (xs.map fun a => (x a).toNat).sum := by
  let h := if xs.isEmpty then 0 else Nat.log 2 xs.length + 1
  have hl : xs.length ≤ 2^h := by
    dsimp [h]
    split
    · have : xs = [] := List.isEmpty_iff.mp ‹_›
      simp [this]
    · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) xs.length).le
  have hc := count_correct (Tree.ofList h (xs.map some) none)
    (fun v : Option α => v.elim false x)
  rw [Tree.ofList_total h _ _ _ rfl (by simpa using hl)] at hc
  simpa [population, Counter.bits, CountingCircuitCNF.Circuit.eval, Gate.value,
    h, List.map_map, Function.comp_def] using hc

theorem population_gates {α : Type} (xs : List α) :
    (population xs).circuit.gates ≤ 22*xs.length + 1 := by
  simp only [population, CountingCircuitCNF.Circuit.gates, count_gates]
  split
  · have : xs = [] := List.isEmpty_iff.mp ‹_›
    simp [this, gateCount]
  · have hn : xs.length ≠ 0 := by
      intro hz
      have : xs = [] := List.eq_nil_of_length_eq_zero hz
      simp [this] at *
    have hp := Nat.pow_log_le_self 2 hn
    have hg := gateCount_linear (Nat.log 2 xs.length + 1)
    simp only [pow_succ] at hg
    omega

/-- Actual circuit size and sum semantics, with no supplied gate-bound premise. -/
theorem population_spec {α : Type} (xs : List α) :
    (population xs).circuit.gates ≤ 22*xs.length+1 ∧
    ∀ x, value ((population xs).bits x) = (xs.map fun a => (x a).toNat).sum :=
  ⟨population_gates xs, population_correct xs⟩

/-- The balanced adder's gate clauses retain unique extensions and linear size.
This formula does not yet constrain a threshold comparison. -/
theorem population_cnf {α : Type} [Fintype α] (xs : List α) :
    Fintype.card (population xs).circuit.Wires ≤ Fintype.card α + 22*xs.length + 1 ∧
    (population xs).circuit.cnf.length ≤ 88*xs.length+4 ∧
    (∀ cl ∈ (population xs).circuit.cnf, cl.length = 3) ∧
    ∀ x : α → Bool, ∃! w, Satisfies (population xs).circuit.cnf w ∧
      w ∘ (population xs).circuit.input = x := by
  have hg := population_gates xs
  refine ⟨?_, ?_, (population xs).circuit.cnf_width, (population xs).circuit.unique_extension⟩
  · rw [CountingCircuitCNF.Circuit.wires_card]; omega
  · rw [CountingCircuitCNF.Circuit.cnf_length]; omega

end PhdThesisLean.BalancedPopulationCount
