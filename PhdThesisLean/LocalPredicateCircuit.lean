import PhdThesisLean.PopulationThreshold

/-!
Truth-table compilation for local Boolean predicates. Shannon expansion builds
actual fan-in-two circuits, with an exact exponential-in-arity gate count.
For fixed arity this is a constant per predicate. The construction is executable;
its syntactic size bound is not a binary-machine construction-time theorem.
-/
namespace PhdThesisLean.LocalPredicateCircuit
open CountingCircuitCNF BalancedPopulationCount PopulationThreshold
set_option backward.isDefEq.respectTransparency false

/-- Sequentially evaluate a test and then a test on its available wires. -/
def chain {α : Type} (c : Test α) (d : Test c.circuit.Wires) : Test α :=
  ⟨BalancedPopulationCount.Circuit.append c.circuit d.circuit,
    (BalancedPopulationCount.Circuit.appendEquiv _ _).symm d.output⟩

@[simp] theorem chain_result {α : Type} (c : Test α) (d : Test c.circuit.Wires)
    (x : α → Bool) : (chain c d).result x = d.result (c.circuit.eval x) := by
  simp [chain, Test.result]

@[simp] theorem chain_gates {α : Type} (c : Test α) (d : Test c.circuit.Wires) :
    (chain c d).circuit.gates = c.circuit.gates + d.circuit.gates := by
  simp [chain]

/-- Three binary gates select the false/true branch without a free selector. -/
def mux {α : Type} (s f t : α) : Test α :=
  ⟨.cons (.binary s t Bool.and)
    (.cons (.binary (some s) (some f) (fun a b => !a && b))
    (.cons (.binary (some none) none Bool.or) .nil)), none⟩

@[simp] theorem mux_gates {α : Type} (s f t : α) : (mux s f t).circuit.gates = 3 := rfl

@[simp] theorem mux_result {α : Type} (s f t : α) (x : α → Bool) :
    (mux s f t).result x = if x s then x t else x f := by
  simp only [mux, Test.result, CountingCircuitCNF.Circuit.eval, Gate.value,
    Option.elim_none, Option.elim_some]
  cases x s <;> cases x t <;> cases x f <;> rfl

/-- A truth table on a supplied ordered list of wires. Repetitions are allowed;
only table values on words of that list's length are inspected. -/
def compile {α : Type} (xs : List α) (f : List Bool → Bool) : Test α :=
  match xs with
  | [] => ⟨.cons (.constant (f [])) .nil, none⟩
  | a :: as =>
    let c := compile as (fun bs => f (false :: bs))
    let d := compile (as.map c.circuit.input) (fun bs => f (true :: bs))
    chain c (chain d (mux (d.circuit.input (c.circuit.input a))
      (d.circuit.input c.output) d.output))
termination_by xs.length

/-- Exact gate count, including both constant leaves and all selector gates. -/
theorem compile_gates {α : Type} (xs : List α) (f : List Bool → Bool) :
    (compile xs f).circuit.gates + 3 = 4 * 2^xs.length := by
  cases xs with
  | nil => rw [compile.eq_1]; rfl
  | cons a as =>
    rw [compile.eq_2, chain_gates, chain_gates, mux_gates]
    have hc := compile_gates as (fun bs => f (false :: bs))
    have hd := compile_gates (as.map (compile as (fun bs => f (false :: bs))).circuit.input)
      (fun bs => f (true :: bs))
    simp only [List.length_map] at hd
    simp only [List.length_cons, pow_succ]
    omega
termination_by xs.length

@[simp] theorem eval_input_wire {α : Type} (c : CountingCircuitCNF.Circuit α)
    (x : α → Bool) (a : α) : c.eval x (c.input a) = x a :=
  congrFun (c.eval_input x) a

/-- The emitted circuit computes the supplied truth table on the actual inputs. -/
theorem compile_correct {α : Type} (xs : List α) (f : List Bool → Bool)
    (x : α → Bool) : (compile xs f).result x = f (xs.map x) := by
  cases xs with
  | nil => rw [compile.eq_1]; rfl
  | cons a as =>
    rw [compile.eq_2, chain_result, chain_result, mux_result]
    simp only [eval_input_wire]
    change (if x a then
      (compile (as.map (compile as (fun bs => f (false :: bs))).circuit.input)
        (fun bs => f (true :: bs))).result
        ((compile as (fun bs => f (false :: bs))).circuit.eval x)
      else (compile as (fun bs => f (false :: bs))).result x) = _
    rw [compile_correct, compile_correct]
    simp only [List.map_map, Function.comp_def, eval_input_wire, List.map_cons]
    cases x a <;> rfl
termination_by xs.length

/-- Local predicates carry their dependency list, including multiplicities. -/
structure Predicate (α : Type) where
  inputs : List α
  table : List Bool → Bool

def Predicate.value {α : Type} (p : Predicate α) (x : α → Bool) : Bool :=
  p.table (p.inputs.map x)

def Predicate.rename {α β : Type} (p : Predicate α) (e : α → β) : Predicate β :=
  ⟨p.inputs.map e, p.table⟩

@[simp] theorem Predicate.rename_value {α β : Type} (p : Predicate α)
    (e : α → β) (x : β → Bool) : (p.rename e).value x = p.value (x ∘ e) := by
  simp [Predicate.rename, Predicate.value, List.map_map]

/-- Evaluate every predicate, retaining one output wire per occurrence. -/
def batch {α : Type} (ps : List (Predicate α)) : Counter α :=
  match ps with
  | [] => ⟨.nil, []⟩
  | p :: ps =>
    let c := compile p.inputs p.table
    let d := batch (ps.map fun p => p.rename c.circuit.input)
    ⟨BalancedPopulationCount.Circuit.append c.circuit d.circuit,
      (BalancedPopulationCount.Circuit.appendEquiv _ _).symm (d.circuit.input c.output) ::
        d.output.map (BalancedPopulationCount.Circuit.appendEquiv _ _).symm⟩
termination_by ps.length

@[simp] theorem batch_length {α : Type} (ps : List (Predicate α)) :
    (batch ps).output.length = ps.length := by
  cases ps with
  | nil => rw [batch.eq_1]; rfl
  | cons p ps =>
    rw [batch.eq_2]
    simp only [List.length_cons, List.length_map]
    rw [batch_length]; simp
termination_by ps.length

theorem batch_correct {α : Type} (ps : List (Predicate α)) (x : α → Bool) :
    (batch ps).bits x = ps.map (fun p => p.value x) := by
  cases ps with
  | nil => rw [batch.eq_1]; rfl
  | cons p ps =>
    rw [batch.eq_2]
    simp only [Counter.bits, List.map_cons, List.map_map, Function.comp_def,
      BalancedPopulationCount.Circuit.append_eval, eval_input_wire]
    rw [← Test.result, compile_correct]
    change _ :: (batch _).bits _ = _
    rw [batch_correct]
    simp [Predicate.value, Predicate.rename, List.map_map, Function.comp_def]
termination_by ps.length

/-- At bounded Boolean arity k, the actual circuit has at most 4*2^k gates
per predicate occurrence. This constant does not depend on the variable count. -/
theorem batch_gates {α : Type} (ps : List (Predicate α)) (k : ℕ)
    (h : ∀ p ∈ ps, p.inputs.length ≤ k) :
    (batch ps).circuit.gates ≤ (4*2^k)*ps.length := by
  cases ps with
  | nil => rw [batch.eq_1]; simp [CountingCircuitCNF.Circuit.gates]
  | cons p ps =>
    rw [batch.eq_2, BalancedPopulationCount.Circuit.append_gates]
    have hc := compile_gates p.inputs p.table
    have hp : 2^p.inputs.length ≤ 2^k := Nat.pow_le_pow_right (by decide) (h p (by simp))
    have hd := batch_gates (ps.map fun q => q.rename (compile p.inputs p.table).circuit.input) k
      (by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        simpa [Predicate.rename] using h r (by simp [hr]))
    simp only [List.length_map] at hd
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega
termination_by ps.length

/-- Compile local cost predicates and then the balanced population threshold. -/
def objective {α : Type} (ps : List (Predicate α)) (t : ℕ) : Test α :=
  let c := batch ps
  let d := threshold c.output t
  ⟨BalancedPopulationCount.Circuit.append c.circuit d.circuit,
    (BalancedPopulationCount.Circuit.appendEquiv _ _).symm d.output⟩

theorem objective_correct {α : Type} (ps : List (Predicate α)) (t : ℕ)
    (x : α → Bool) : (objective ps t).result x = true ↔
      (ps.map fun p => (p.value x).toNat).sum ≤ t := by
  simp only [objective, Test.result, BalancedPopulationCount.Circuit.append_eval]
  rw [← Test.result, threshold_correct]
  have h := congrArg (List.map Bool.toNat) (batch_correct ps x)
  simp only [Counter.bits, List.map_map, Function.comp_def] at h
  rw [h]

theorem objective_gates {α : Type} (ps : List (Predicate α)) (t k : ℕ)
    (h : ∀ p ∈ ps, p.inputs.length ≤ k) :
    (objective ps t).circuit.gates ≤ (4*2^k+23)*ps.length+5 := by
  have hb := batch_gates ps k h
  have ht := threshold_gates (batch ps).output t
  rw [batch_length] at ht
  simp only [objective, BalancedPopulationCount.Circuit.append_gates]
  rw [Nat.add_mul]
  omega

/-- Parsimonious 3-CNF for m local Boolean cost predicates of arity at most k.
Original unused inputs still contribute independent choices. -/
theorem objective_cnf {α : Type} [Fintype α] (ps : List (Predicate α)) (t k : ℕ)
    (h : ∀ p ∈ ps, p.inputs.length ≤ k) :
    Fintype.card (objective ps t).circuit.Wires ≤
      Fintype.card α + (4*2^k+23)*ps.length+5 ∧
    ((objective ps t).circuit.indexed (objective ps t).output).length ≤
      4*((4*2^k+23)*ps.length+5)+1 ∧
    (∀ cl ∈ (objective ps t).circuit.indexed (objective ps t).output, cl.length ≤ 3) ∧
    Nat.card {w : Fin (Fintype.card (objective ps t).circuit.Wires) → Bool //
      Satisfies ((objective ps t).circuit.indexed (objective ps t).output) w} =
      Nat.card {x : α → Bool // (ps.map fun p => (p.value x).toNat).sum ≤ t} := by
  have hg := objective_gates ps t k h
  refine ⟨?_, ?_, (objective ps t).circuit.indexed_width _, ?_⟩
  · rw [CountingCircuitCNF.Circuit.wires_card]; omega
  · rw [CountingCircuitCNF.Circuit.indexed_length]; omega
  · rw [CountingCircuitCNF.Circuit.count_indexed]
    congr 1
    apply congrArg
    funext x
    exact propext (objective_correct ps t x)

/-- A validity predicate becomes a unit penalty for its failure. -/
def Predicate.violation {α : Type} (p : Predicate α) : Predicate α :=
  ⟨p.inputs, fun bs => !(p.table bs)⟩

/-- Enforce all local validity predicates, alongside the unit-cost threshold. -/
def constrained {α : Type} (valid costs : List (Predicate α)) (t : ℕ) : Test α :=
  let c := objective (valid.map Predicate.violation) 0
  let d := objective (costs.map fun p => p.rename c.circuit.input) t
  chain c (chain d ⟨.cons (.binary (d.circuit.input c.output) d.output Bool.and) .nil, none⟩)

theorem violations_zero {α : Type} (ps : List (Predicate α)) (x : α → Bool) :
    ((ps.map Predicate.violation).map fun p => (p.value x).toNat).sum ≤ 0 ↔
      ∀ p ∈ ps, p.value x = true := by
  simp only [List.map_map, Function.comp_def, Predicate.value, Predicate.violation]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases h : p.table (p.inputs.map x) <;> simp_all

theorem constrained_correct {α : Type} (valid costs : List (Predicate α)) (t : ℕ)
    (x : α → Bool) : (constrained valid costs t).result x = true ↔
      (∀ p ∈ valid, p.value x = true) ∧
      (costs.map fun p => (p.value x).toNat).sum ≤ t := by
  rw [constrained, chain_result, chain_result]
  simp only [Test.result, CountingCircuitCNF.Circuit.eval,
    Gate.value, Option.elim_none, Bool.and_eq_true, eval_input_wire]
  change (objective _ _).result x = true ∧ (objective _ _).result _ = true ↔ _
  rw [objective_correct, objective_correct, violations_zero]
  simp [Predicate.rename, Predicate.value, List.map_map, Function.comp_def]

theorem constrained_gates {α : Type} (valid costs : List (Predicate α)) (t k : ℕ)
    (hv : ∀ p ∈ valid, p.inputs.length ≤ k)
    (hc : ∀ p ∈ costs, p.inputs.length ≤ k) :
    (constrained valid costs t).circuit.gates ≤
      (4*2^k+23)*(valid.length+costs.length)+11 := by
  have h₁ := objective_gates (valid.map Predicate.violation) 0 k (by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hv q hq)
  have h₂ := objective_gates (costs.map fun p =>
    p.rename (objective (valid.map Predicate.violation) 0).circuit.input) t k (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      simpa [Predicate.rename] using hc q hq)
  simp only [List.length_map] at h₁ h₂
  simp only [constrained, chain_gates, CountingCircuitCNF.Circuit.gates]
  rw [Nat.mul_add]
  omega

/-- Acceptance has exactly one gate extension, or none when any guard fails. -/
theorem constrained_unique_extension {α : Type} (valid costs : List (Predicate α))
    (t : ℕ) (x : α → Bool) :
    (∃! w, Satisfies ((constrained valid costs t).circuit.accepting
      (constrained valid costs t).output) w ∧
      w ∘ (constrained valid costs t).circuit.input = x) ↔
      (∀ p ∈ valid, p.value x = true) ∧
      (costs.map fun p => (p.value x).toNat).sum ≤ t := by
  let c := constrained valid costs t
  constructor
  · rintro ⟨w, ⟨hw, hx⟩, _⟩
    obtain ⟨hg, ho⟩ := c.circuit.satisfies_accepting c.output w |>.mp hw
    have he := c.circuit.satisfies_iff_eval w |>.mp hg
    rw [hx] at he
    apply (constrained_correct valid costs t x).mp
    change c.circuit.eval x c.output = true
    rwa [← he]
  · intro h
    refine ⟨c.circuit.eval x, ⟨?_, c.circuit.eval_input x⟩, ?_⟩
    · rw [CountingCircuitCNF.Circuit.satisfies_accepting]
      exact ⟨c.circuit.eval_satisfies x, (constrained_correct valid costs t x).mpr h⟩
    · intro w hw
      have hg := (c.circuit.satisfies_accepting c.output w |>.mp hw.1).1
      have he := c.circuit.satisfies_iff_eval w |>.mp hg
      rwa [hw.2] at he

/-- Linear 3-CNF size and exact assignment count for bounded-arity validity
and cost predicates. k is fixed; no runtime conclusion is asserted. -/
theorem constrained_cnf {α : Type} [Fintype α] (valid costs : List (Predicate α))
    (t k : ℕ) (hv : ∀ p ∈ valid, p.inputs.length ≤ k)
    (hc : ∀ p ∈ costs, p.inputs.length ≤ k) :
    Fintype.card (constrained valid costs t).circuit.Wires ≤
      Fintype.card α + (4*2^k+23)*(valid.length+costs.length)+11 ∧
    ((constrained valid costs t).circuit.indexed (constrained valid costs t).output).length ≤
      4*((4*2^k+23)*(valid.length+costs.length)+11)+1 ∧
    (∀ cl ∈ (constrained valid costs t).circuit.indexed (constrained valid costs t).output,
      cl.length ≤ 3) ∧
    Nat.card {w : Fin (Fintype.card (constrained valid costs t).circuit.Wires) → Bool //
      Satisfies ((constrained valid costs t).circuit.indexed (constrained valid costs t).output) w} =
      Nat.card {x : α → Bool // (∀ p ∈ valid, p.value x = true) ∧
        (costs.map fun p => (p.value x).toNat).sum ≤ t} := by
  have hg := constrained_gates valid costs t k hv hc
  refine ⟨?_, ?_, (constrained valid costs t).circuit.indexed_width _, ?_⟩
  · rw [CountingCircuitCNF.Circuit.wires_card]; omega
  · rw [CountingCircuitCNF.Circuit.indexed_length]; omega
  · rw [CountingCircuitCNF.Circuit.count_indexed]
    congr 1
    apply congrArg
    funext x
    exact propext (constrained_correct valid costs t x)

/-- Exclude every code not in an explicitly listed fixed-width domain.
Repeated code-list entries do not create additional assignments. -/
def domain {α : Type} {b : ℕ} (block : Fin b → α)
    (allowed : List (Fin b → Bool)) : Predicate α :=
  ⟨List.ofFn block, fun bs => (allowed.map List.ofFn).contains bs⟩

@[simp] theorem domain_arity {α : Type} {b : ℕ} (block : Fin b → α)
    (allowed : List (Fin b → Bool)) : (domain block allowed).inputs.length = b := by
  simp [domain]

theorem domain_correct {α : Type} {b : ℕ} (block : Fin b → α)
    (allowed : List (Fin b → Bool)) (x : α → Bool) :
    (domain block allowed).value x = true ↔ (fun i => x (block i)) ∈ allowed := by
  simp only [domain, Predicate.value, List.map_ofFn, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨c, hc, he⟩
    have he' : c = fun i => x (block i) := List.ofFn_injective he
    rwa [← he']
  · intro h
    exact ⟨_, h, rfl⟩

/-- One validity predicate per fixed-width domain block. -/
def domains {n b : ℕ} (allowed : Fin n → List (Fin b → Bool)) :
    List (Predicate (Fin n × Fin b)) :=
  List.ofFn fun i => domain (fun j => (i,j)) (allowed i)

@[simp] theorem domains_length {n b : ℕ} (allowed : Fin n → List (Fin b → Bool)) :
    (domains allowed).length = n := by simp [domains]

theorem domains_arity {n b : ℕ} (allowed : Fin n → List (Fin b → Bool)) :
    ∀ p ∈ domains allowed, p.inputs.length = b := by
  simp [domains]

theorem domains_correct {n b : ℕ} (allowed : Fin n → List (Fin b → Bool))
    (x : (Fin n × Fin b) → Bool) :
    (∀ p ∈ domains allowed, p.value x = true) ↔
      ∀ i, (fun j => x (i,j)) ∈ allowed i := by
  simp [domains, domain_correct]

/-- Domain values are codes, rather than positions in the supplied list. -/
abbrev Assignment {n b : ℕ} (allowed : Fin n → List (Fin b → Bool)) :=
  (i : Fin n) → {v : Fin b → Bool // v ∈ allowed i}

def flatten {n b : ℕ} {allowed : Fin n → List (Fin b → Bool)}
    (a : Assignment allowed) : (Fin n × Fin b) → Bool := fun ij => (a ij.1).val ij.2

/-- A bijection, including the threshold restriction, between valid bit
assignments and domain assignments. Empty/repeated code lists are covered. -/
def assignmentEquiv {n b : ℕ} (allowed : Fin n → List (Fin b → Bool))
    (costs : List (Predicate (Fin n × Fin b))) (t : ℕ) :
    {x : (Fin n × Fin b) → Bool // (∀ p ∈ domains allowed, p.value x = true) ∧
      (costs.map fun p => (p.value x).toNat).sum ≤ t} ≃
    {a : Assignment allowed // (costs.map fun p => (p.value (flatten a)).toNat).sum ≤ t} where
  toFun x := ⟨fun i => ⟨fun j => x.val (i,j), (domains_correct allowed x.val).mp x.property.1 i⟩,
    by exact x.property.2⟩
  invFun a := ⟨flatten a.val, ⟨(domains_correct allowed _).mpr (fun i => (a.val i).property),
    a.property⟩⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv a := by apply Subtype.ext; funext i; apply Subtype.ext; rfl

/-- Exact count and O(n+m) size for fixed-width finite code domains.
Here K=max(b,k) bounds both domain and cost-predicate Boolean arity. -/
theorem domains_cnf {n b : ℕ} (allowed : Fin n → List (Fin b → Bool))
    (costs : List (Predicate (Fin n × Fin b))) (t k : ℕ)
    (hc : ∀ p ∈ costs, p.inputs.length ≤ k) :
    Fintype.card (constrained (domains allowed) costs t).circuit.Wires ≤
      n*b + (4*2^(max b k)+23)*(n+costs.length)+11 ∧
    ((constrained (domains allowed) costs t).circuit.indexed
      (constrained (domains allowed) costs t).output).length ≤
      4*((4*2^(max b k)+23)*(n+costs.length)+11)+1 ∧
    (∀ cl ∈ (constrained (domains allowed) costs t).circuit.indexed
      (constrained (domains allowed) costs t).output, cl.length ≤ 3) ∧
    Nat.card {w : Fin (Fintype.card (constrained (domains allowed) costs t).circuit.Wires) → Bool //
      Satisfies ((constrained (domains allowed) costs t).circuit.indexed
        (constrained (domains allowed) costs t).output) w} =
      Nat.card {a : Assignment allowed //
        (costs.map fun p => (p.value (flatten a)).toNat).sum ≤ t} := by
  have h := constrained_cnf (domains allowed) costs t (max b k)
    (by intro p hp; rw [domains_arity allowed p hp]; exact le_max_left _ _)
    (by intro p hp; exact (hc p hp).trans (le_max_right _ _))
  simp only [Fintype.card_prod, Fintype.card_fin, domains_length] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans ?_⟩
  exact Nat.card_congr (assignmentEquiv allowed costs t)

end PhdThesisLean.LocalPredicateCircuit
