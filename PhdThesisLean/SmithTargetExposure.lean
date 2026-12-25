import PhdThesisLean.SmithOutsideMinor

/-! # Repeated exposure of one target in the first two-row isolation -/

namespace PhdThesisLean.SmithTargetExposure

open SmithTrace SmithReduction SmithColumn SmithSweep SmithIsolationCount SmithOutsideMinor
  SmithEncoding SmithTraceCount SmithMultiplierBudget

/-- A column with d earlier targets has width allowance W times choose(t+d,t)
after t pairs following the seed. The split uses the controller's target order. -/
private def TailAllowance {n : ℕ} (Q : State 2 (n+1)) (W t : ℕ) : Prop :=
  ∀ xs i ys, activeRows (n+1) 0 = xs ++ i :: ys →
    scaledTail Q i < 2^(W * (t + xs.length).choose t)

private theorem prefix_product {n : ℕ} (Q : State 2 (n+1)) (W t : ℕ)
    (width : TailAllowance Q W t) (xs rest : List (Fin (n+1)))
    (order : activeRows (n+1) 0 = xs ++ rest) :
    (xs.map fun i => max 1 (scaledTail Q i)).prod ≤
      2^(W * (t + xs.length).choose (t+1)) := by
  induction xs using List.reverseRecOn generalizing rest with
  | nil => simp
  | append_singleton xs i ih =>
    have split : activeRows (n+1) 0 = xs ++ i :: rest := by simpa using order
    have tail := width xs i rest split
    have prev := ih (i :: rest) split
    have factor : max 1 (scaledTail Q i) ≤ 2^(W * (t + xs.length).choose t) :=
      max_le Nat.one_le_two_pow tail.le
    simpa only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, Nat.mul_one, Nat.one_mul, List.length_append, List.length_singleton,
      ← Nat.add_assoc, Nat.choose_succ_succ', Nat.mul_add, pow_add, Nat.mul_comm] using
      (Nat.mul_le_mul prev factor)

private theorem next_allowance {n : ℕ} (Q : State 2 (n+1)) (W t : ℕ)
    (hp : Q.S 0 0 ≠ 0) (clear : ∀ i ≠ 0, Q.S 0 i = 0)
    (width : TailAllowance Q W t) : TailAllowance (cross Q 0) W (t+1) := by
  intro xs i ys order
  have old := width xs i ys order
  have prod := prefix_product Q W t width xs (i :: ys) order
  apply (cross_scaledTail Q i xs ys order hp clear).trans_lt
  rw [show t+1+xs.length = (t+xs.length)+1 by omega,
    Nat.choose_succ_succ', Nat.mul_add, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le old prod (by positivity)

private theorem crosses_succ_last {m n : ℕ} (Q : State m n) (k t : ℕ) :
    crosses Q k (t+1) = cross (crosses Q k t) k := by
  induction t generalizing Q with
  | zero => rfl
  | succ t ih => exact ih (cross Q k)

/-- A cleared two-row input with all scaled trailing entries below 2^W.
At the t-th subsequent midpoint, the width of a target with d predecessors
is at most W times choose(t+d,d), independently of all later columns. -/
theorem midpoint_target_width {n : ℕ} (Q : State 2 (n+1)) (W t : ℕ)
    (hp : Q.S 0 0 ≠ 0) (clear : ∀ i ≠ 0, Q.S 0 i = 0)
    (seed : ∀ i ≠ 0, (scaledTail Q i).size ≤ W)
    (xs : List (Fin (n+1))) (i : Fin (n+1)) (ys : List (Fin (n+1)))
    (order : activeRows (n+1) 0 = xs ++ i :: ys) :
    ((clearActiveColumn (crosses Q 0 t) 0).S 0 i).natAbs.size ≤
      W * (t + xs.length).choose xs.length := by
  have nonzero (as bs : List (Fin (n+1))) (j : Fin (n+1))
      (h : activeRows (n+1) 0 = as ++ j :: bs) : j ≠ 0 := by
    have hj : j ∈ activeRows (n+1) 0 := h ▸ (by simp)
    intro e
    simp [e, mem_activeRows] at hj
  have inv (u : ℕ) :
      let T := crosses Q 0 u
      T.S 0 0 ≠ 0 ∧ (∀ j ≠ 0, T.S 0 j = 0) ∧ TailAllowance T W u := by
    induction u with
    | zero =>
      refine ⟨hp, clear, ?_⟩
      intro as j bs h
      simpa [crosses] using Nat.size_le.mp (seed j (nonzero as bs j h))
    | succ u ih =>
      rw [crosses_succ_last]
      obtain ⟨live, cleared, widths⟩ := ih
      exact ⟨(cross_nonzero_le _ 0 (by decide) (by omega) live).1,
        cross_top_clear _, next_allowance _ W u live cleared widths⟩
  obtain ⟨live, cleared, widths⟩ := inv t
  have bound := midpoint_top_le (crosses Q 0 t) i live (cleared i (nonzero xs ys i order))
  exact (Nat.size_le_size bound).trans (by
    simpa only [← Nat.choose_symm_add (a := t) (b := xs.length)] using
      Nat.size_le.mpr (widths xs i ys order))

/-- Sum the actual perpendicular sweep charges for the same target through
the first isolation, including the opening pair and any visits to zero.
Here t is the computed number of pairs after the opening pair. -/
theorem dense_isolate_target_charge {n : ℕ} (entries : List ℤ)
    (count : entries.length = 2*(n+1))
    (xs : List (Fin (n+1))) (i : Fin (n+1)) (ys : List (Fin (n+1)))
    (order : activeRows (n+1) 0 = xs ++ i :: ys) :
    let A : Dense := ⟨2, n+1, entries, count⟩
    let Q := initial A.toMatrix
    let s := (encode A).length
    let passes := isolationPasses Q 0
    let t := passes - 1
    (∑ j ∈ Finset.range passes,
      (17 * ((clearActiveColumn (crosses Q 0 j) 0).S 0 i).natAbs.size + 1)) ≤
        17 * (19*s + 1 + seedWidth s * (t + xs.length).choose (xs.length+1)) + passes := by
  intro A Q s passes t
  let B := cross Q 0
  let width := fun j => ((clearActiveColumn (crosses Q 0 j) 0).S 0 i).natAbs.size
  have opening : width 0 ≤ 19*s+1 := initial_turn_entry_width A 0 0 i
  have hr : 0 < A.rows := by change 0 < 2; decide
  have hc : 0 < A.cols := by change 0 < n+1; omega
  have total : (∑ j ∈ Finset.range passes, width j) ≤
      19*s + 1 + seedWidth s * (t+xs.length).choose (xs.length+1) := by
    by_cases hz : B.S 0 0 = 0
    · have h : passes = 1 := by
        simp only [passes, isolationPasses, dite_eq_left hr, dite_eq_left hc]
        exact dite_eq_left hz
      have ht : t = 0 := by simp [t, h]
      simpa [h, ht] using opening
    · have h : passes = 1 + nonzeroPasses B 0 hr hc hz := by
        simp only [passes, isolationPasses, dite_eq_left hr, dite_eq_left hc]
        exact dite_eq_right hz
      have ht : t+1 = passes := by dsimp [t]; omega
      have later : (∑ j ∈ Finset.range t, width (j+1)) ≤
          ∑ j ∈ Finset.range t, seedWidth s * (j+xs.length).choose xs.length := by
        apply Finset.sum_le_sum
        intro j _
        exact midpoint_target_width B _ j hz (cross_top_clear Q)
          (dense_seed_scaledTail entries count) xs i ys order
      have sumChoose : (∑ j ∈ Finset.range t, (j+xs.length).choose xs.length) =
          (t+xs.length).choose (xs.length+1) := by
        cases t with
        | zero => simp
        | succ u => simpa [Nat.succ_add] using Nat.sum_range_add_choose u xs.length
      rw [← Finset.mul_sum, sumChoose] at later
      rw [← ht, Finset.sum_range_succ']
      omega
  change (∑ j ∈ Finset.range passes, (17 * width j + 1)) ≤ _
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using Nat.add_le_add_right (Nat.mul_le_mul_left 17 total) passes

/-- In original input bits, the cumulative charge for each fixed target
position has a polynomial bound independent of the number of later columns. -/
theorem dense_isolate_target_charge_wire {n : ℕ} (entries : List ℤ)
    (count : entries.length = 2*(n+1))
    (xs : List (Fin (n+1))) (i : Fin (n+1)) (ys : List (Fin (n+1)))
    (order : activeRows (n+1) 0 = xs ++ i :: ys) :
    let A : Dense := ⟨2, n+1, entries, count⟩
    let Q := initial A.toMatrix
    let s := (encode A).length
    let d := xs.length
    (∑ j ∈ Finset.range (isolationPasses Q 0),
      (17 * ((clearActiveColumn (crosses Q 0 j) 0).S 0 i).natAbs.size + 1)) ≤
        17 * (19*s + 1 + seedWidth s * (s+d)^(d+1)) + (s+1) := by
  intro A Q s d
  have passes : isolationPasses Q 0 ≤ s+1 := isolationPasses_le_input_length A 0
  have t : isolationPasses Q 0 - 1 ≤ s := by omega
  have coefficient := (Nat.choose_le_choose (d+1) (Nat.add_le_add_right t d)).trans
    (Nat.choose_le_pow (s+d) (d+1))
  exact (dense_isolate_target_charge entries count xs i ys order).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 17
      (Nat.add_le_add_left (Nat.mul_le_mul_left (seedWidth s) coefficient) _)) passes)

#print axioms midpoint_target_width
#print axioms dense_isolate_target_charge
#print axioms dense_isolate_target_charge_wire

end PhdThesisLean.SmithTargetExposure
