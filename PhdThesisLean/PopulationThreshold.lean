import PhdThesisLean.BalancedPopulationCount

/-!
An actual linear-size threshold circuit for a list of cost wires, followed by
its counting-preserving 3-CNF encoding. This is circuit size and semantics;
finite-domain predicate compilation and binary machine time remain separate.
-/
namespace PhdThesisLean.PopulationThreshold
open CountingCircuitCNF BalancedPopulationCount
set_option backward.isDefEq.respectTransparency false

/-- A Boolean-output circuit. -/
structure Test (α : Type) where
  circuit : CountingCircuitCNF.Circuit α
  output : circuit.Wires

def Test.result {α : Type} (c : Test α) (x : α → Bool) : Bool :=
  c.circuit.eval x c.output

/-- The low-bit comparison is carried towards the most significant bit.
The operation is AND for an even threshold and OR for an odd threshold. -/
def step (t : ℕ) (bit carry : Bool) : Bool :=
  if t % 2 = 0 then !bit && carry else !bit || carry

/-- A false carry asks for strict comparison of the remaining high bits. -/
theorem step_correct (t v : ℕ) (bit carry : Bool) :
    bit.toNat + 2*v + (if carry then 0 else 1) ≤ t ↔
      v + (if step t bit carry then 0 else 1) ≤ t/2 := by
  have hm := Nat.mod_lt t (by decide : 0 < 2)
  have hd := Nat.mod_add_div t 2
  by_cases h : t % 2 = 0 <;> cases bit <;> cases carry <;> simp [step, h] <;> omega

/-- Scan little-endian wires, adding one binary gate per bit. If the threshold
has high bits beyond the supplied width, a constrained true gate handles them. -/
def compare {α : Type} (xs : List α) (t : ℕ) (carry : α) : Test α :=
  match xs with
  | [] => if t = 0 then ⟨.nil, carry⟩ else ⟨.cons (.constant true) .nil, none⟩
  | a :: as =>
    let tail := compare (as.map some) (t/2) (none : Option α)
    ⟨.cons (.binary a carry (step t)) tail.circuit, tail.output⟩
termination_by xs.length

theorem compare_gates {α : Type} (xs : List α) (t : ℕ) (carry : α) :
    (compare xs t carry).circuit.gates ≤ xs.length + 1 := by
  cases xs with
  | nil => rw [compare.eq_1]; split <;> simp [CountingCircuitCNF.Circuit.gates]
  | cons a as =>
    rw [compare.eq_2]
    have ih := compare_gates (as.map some) (t/2) (none : Option α)
    simpa only [List.length_map, List.length_cons, CountingCircuitCNF.Circuit.gates,
      Nat.add_le_add_iff_right] using Nat.add_le_add_right ih 1
termination_by xs.length

theorem compare_correct {α : Type} (xs : List α) (t : ℕ) (carry : α)
    (x : α → Bool) :
    (compare xs t carry).result x = true ↔
      value (xs.map x) + (if x carry then 0 else 1) ≤ t := by
  cases xs with
  | nil =>
    rw [compare.eq_1]
    split <;> simp_all [Test.result, CountingCircuitCNF.Circuit.eval, Gate.value, value]
    all_goals cases x carry <;> simp_all; omega
  | cons a as =>
    rw [compare.eq_2]
    let y : Option α → Bool := fun v => v.elim (step t (x a) (x carry)) x
    have ih := compare_correct (as.map some) (t/2) (none : Option α) y
    change (compare (as.map some) (t/2) none).result y = true ↔ _
    rw [ih]
    simp only [List.map_map, Function.comp_def, y, Option.elim_some, Option.elim_none,
      List.map_cons, value]
    exact (step_correct t _ (x a) (x carry)).symm
termination_by xs.length

/-- Compare an arbitrary binary word to a natural threshold, starting with
non-strict comparison of the empty low prefix. -/
def atMost {α : Type} (xs : List α) (t : ℕ) : Test α :=
  let c := compare (xs.map some) t (none : Option α)
  ⟨.cons (.constant true) c.circuit, c.output⟩

theorem atMost_gates {α : Type} (xs : List α) (t : ℕ) :
    (atMost xs t).circuit.gates ≤ xs.length + 2 := by
  have h := compare_gates (xs.map some) t (none : Option α)
  simp only [List.length_map] at h
  simpa only [atMost, CountingCircuitCNF.Circuit.gates, Nat.add_assoc] using
    Nat.add_le_add_right h 1

theorem atMost_correct {α : Type} (xs : List α) (t : ℕ) (x : α → Bool) :
    (atMost xs t).result x = true ↔ value (xs.map x) ≤ t := by
  have h := compare_correct (xs.map some) t (none : Option α)
    (fun v => v.elim true x)
  simpa [atMost, Test.result, CountingCircuitCNF.Circuit.eval, Gate.value,
    List.map_map, Function.comp_def] using h

/-- The already constructed population counter has logarithmic output width. -/
theorem population_length {α : Type} (xs : List α) :
    (population xs).output.length =
      (if xs.isEmpty then 0 else Nat.log 2 xs.length + 1) + 1 := by
  dsimp only [population]
  rw [count_length]

theorem population_length_le {α : Type} (xs : List α) :
    (population xs).output.length ≤ xs.length + 2 := by
  rw [population_length]
  have := Nat.log_le_self 2 xs.length
  split <;> omega

/-- Sum all listed cost bits with the balanced adder, then test the threshold. -/
def threshold {α : Type} (xs : List α) (t : ℕ) : Test α :=
  let p := population xs
  let c := atMost p.output t
  ⟨BalancedPopulationCount.Circuit.append p.circuit c.circuit,
    (BalancedPopulationCount.Circuit.appendEquiv _ _).symm c.output⟩

theorem threshold_correct {α : Type} (xs : List α) (t : ℕ) (x : α → Bool) :
    (threshold xs t).result x = true ↔
      (xs.map fun a => (x a).toNat).sum ≤ t := by
  simp only [threshold, Test.result, BalancedPopulationCount.Circuit.append_eval]
  rw [← Test.result, atMost_correct]
  exact (congrArg (fun v => v ≤ t) (population_correct xs x)).to_iff

/-- The bound is uniform in the numeric threshold, even above the full sum.
It counts actual circuit gates, not arithmetic operations or machine steps. -/
theorem threshold_gates {α : Type} (xs : List α) (t : ℕ) :
    (threshold xs t).circuit.gates ≤ 23*xs.length + 5 := by
  have hp := population_gates xs
  have hc := atMost_gates (population xs).output t
  have hl := population_length_le xs
  simp only [threshold, BalancedPopulationCount.Circuit.append_gates]
  omega

/-- Gate equivalence and the output unit clause enforce precisely the cost test. -/
theorem threshold_satisfies {α : Type} (xs : List α) (t : ℕ)
    (w : (threshold xs t).circuit.Wires → Bool) :
    Satisfies ((threshold xs t).circuit.accepting (threshold xs t).output) w ↔
      w = (threshold xs t).circuit.eval (w ∘ (threshold xs t).circuit.input) ∧
      (xs.map fun a => ((w ∘ (threshold xs t).circuit.input) a).toNat).sum ≤ t := by
  rw [CountingCircuitCNF.Circuit.satisfies_accepting,
    CountingCircuitCNF.Circuit.satisfies_iff_eval]
  constructor
  · rintro ⟨he, ho⟩
    exact ⟨he, (threshold_correct xs t _).mp (by
      change (threshold xs t).circuit.eval _ _ = true
      rw [← he]; exact ho)⟩
  · rintro ⟨he, ht⟩
    refine ⟨he, ?_⟩
    rw [he]
    exact (threshold_correct xs t _).mpr ht

/-- Exactly one extension for an accepted input, and none for a rejected one. -/
theorem threshold_unique_extension {α : Type} (xs : List α) (t : ℕ) (x : α → Bool) :
    (∃! w, Satisfies ((threshold xs t).circuit.accepting (threshold xs t).output) w ∧
      w ∘ (threshold xs t).circuit.input = x) ↔
      (xs.map fun a => (x a).toNat).sum ≤ t := by
  constructor
  · rintro ⟨w, ⟨hw, hx⟩, _⟩
    have h := ((threshold_satisfies xs t w).mp hw).2
    rwa [hx] at h
  · intro hx
    refine ⟨(threshold xs t).circuit.eval x, ⟨?_,
      (threshold xs t).circuit.eval_input x⟩, ?_⟩
    · rw [CountingCircuitCNF.Circuit.satisfies_accepting]
      exact ⟨(threshold xs t).circuit.eval_satisfies x,
        (threshold_correct xs t x).mpr hx⟩
    · intro w hw
      have he := ((threshold_satisfies xs t w).mp hw.1).1
      rwa [hw.2] at he

/-- Exact number of cost-bounded assignments, including unused inputs and
repeated cost wires. The existing finite renumbering is noncomputable. -/
theorem threshold_count {α : Type} [Fintype α] (xs : List α) (t : ℕ) :
    Nat.card {w : Fin (Fintype.card (threshold xs t).circuit.Wires) → Bool //
      Satisfies ((threshold xs t).circuit.indexed (threshold xs t).output) w} =
      Nat.card {x : α → Bool // (xs.map fun a => (x a).toNat).sum ≤ t} := by
  rw [CountingCircuitCNF.Circuit.count_indexed]
  congr 1
  apply congrArg
  funext x
  exact propext (threshold_correct xs t x)

/-- Full parsimonious threshold 3-CNF on n input wires and m cost occurrences:
at most n+23m+5 variables and 92m+21 clauses, of width at most three. -/
theorem threshold_cnf {α : Type} [Fintype α] (xs : List α) (t : ℕ) :
    Fintype.card (threshold xs t).circuit.Wires ≤ Fintype.card α + 23*xs.length+5 ∧
    ((threshold xs t).circuit.indexed (threshold xs t).output).length ≤ 92*xs.length+21 ∧
    (∀ cl ∈ (threshold xs t).circuit.indexed (threshold xs t).output, cl.length ≤ 3) ∧
    Nat.card {w : Fin (Fintype.card (threshold xs t).circuit.Wires) → Bool //
      Satisfies ((threshold xs t).circuit.indexed (threshold xs t).output) w} =
      Nat.card {x : α → Bool // (xs.map fun a => (x a).toNat).sum ≤ t} := by
  have hg := threshold_gates xs t
  refine ⟨?_, ?_, (threshold xs t).circuit.indexed_width _, threshold_count xs t⟩
  · rw [CountingCircuitCNF.Circuit.wires_card]; omega
  · rw [CountingCircuitCNF.Circuit.indexed_length]; omega

end PhdThesisLean.PopulationThreshold
