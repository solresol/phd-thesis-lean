import PhdThesisLean.SmithMinorFamily

/-! Multiplier charges through every sweep of the two-by-two diagonalizer. -/

namespace PhdThesisLean.SmithTwoByTwoBudget

open SmithTrace SmithPivot SmithReduction SmithSweep SmithSweepBounds SmithIsolation SmithIsolationCount
  SmithMultiplierBudget SmithMinorFamily SmithTraceCount SmithEncoding

/-- Track a second column through the actual truncating Euclidean quotients.
The outgoing pivot coordinate, scaled by the gcd, fits the unsigned sum of
the two cross products of the incoming columns. -/
theorem gcdTrace_pivot_scaled {m n : ℕ} (Q : State m n) (r s : Fin m) (h : r ≠ s)
    (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (l : Fin n) :
    Int.gcd a b * ((run Q (gcdTrace r s h a b)).S r l).natAbs ≤
      b.natAbs * (Q.S r l).natAbs + a.natAbs * (Q.S s l).natAbs := by
  let R := run Q (pairStep r s h (a.tdiv b))
  have hr := (pairStep_rows Q r s h (a.tdiv b)).1 l
  have hs := (pairStep_rows Q r s h (a.tdiv b)).2.1 l
  change R.S r l = _ at hr
  change R.S s l = _ at hs
  rw [gcdTrace, dite_eq_right hb, SmithPivot.run_append]
  by_cases hz : -(a.tmod b) = 0
  · rw [hz, gcdTrace, dite_eq_left rfl]
    change Int.gcd a b * (R.S r l).natAbs ≤ _
    rw [hr]
    exact (Nat.mul_le_mul_right _ (Int.gcd_le_natAbs_left _ ha)).trans (Nat.le_add_left _ _)
  · have tail := gcdTrace_pivot_scaled R r s h b (-(a.tmod b)) hb hz l
    have hg : Int.gcd b (-(a.tmod b)) = Int.gcd a b := by
      rw [Int.gcd_neg, Int.gcd_comm b, Int.tmod_def, Int.gcd_sub_mul_left_left]
    rw [hg, hr, hs, Int.natAbs_neg, Int.natAbs_neg] at tail
    have tri := Int.natAbs_sub_le (Q.S r l) (a.tdiv b * Q.S s l)
    rw [Int.natAbs_mul] at tri
    have split : (a.tmod b).natAbs + b.natAbs * (a.tdiv b).natAbs = a.natAbs := by
      rw [Int.natAbs_tmod, Int.natAbs_tdiv]
      exact Nat.mod_add_div _ _
    apply tail.trans
    calc
      _ ≤ (a.tmod b).natAbs * (Q.S s l).natAbs +
          b.natAbs * ((Q.S r l).natAbs + (a.tdiv b).natAbs * (Q.S s l).natAbs) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ tri) _
      _ = b.natAbs * (Q.S r l).natAbs +
          ((a.tmod b).natAbs + b.natAbs * (a.tdiv b).natAbs) * (Q.S s l).natAbs := by ring
      _ = _ := by rw [split]
termination_by b.natAbs
decreasing_by exact remainder_descent a b hb

/-- Sum of the magnitudes of the two products in the determinant. -/
def crossProducts (Q : State 2 2) : ℕ :=
  (Q.S 0 0).natAbs * (Q.S 1 1).natAbs + (Q.S 1 0).natAbs * (Q.S 0 1).natAbs

/-- The transpose lets the same argument cover the next perpendicular sweep. -/
private def turn (Q : State 2 2) := transposeState (clearActiveColumn Q 0)

private theorem turn_preserves_bound (Q : State 2 2) (H : ℕ)
    (he : ∀ i j, (Q.S i j).natAbs ≤ H) (hc : crossProducts Q ≤ H) :
    (∀ i j, ((turn Q).S i j).natAbs ≤ H) ∧ crossProducts (turn Q) ≤ H := by
  let R := reduceRows Q 0 1 (by decide) 0
  have clear : R.S 1 0 = 0 := (reduceRows_correct Q 0 1 (by decide) 0).1
  have gcd : (R.S 0 0).natAbs = Int.gcd (Q.S 0 0) (Q.S 1 0) :=
    (reduceRows_correct Q 0 1 (by decide) 0).2.1
  have det := square_run_det Q (columnTrace Q 0)
  rw [columnTrace_run] at det
  change R.S.det = Q.S.det at det
  rw [Matrix.det_fin_two, Matrix.det_fin_two, clear, mul_zero, sub_zero] at det
  have prod : (R.S 0 0).natAbs * (R.S 1 1).natAbs ≤ H := by
    rw [← Int.natAbs_mul, det]
    apply (Int.natAbs_sub_le _ _).trans
    simpa [crossProducts, Int.natAbs_mul, Nat.mul_comm] using hc
  constructor
  · by_cases hb : Q.S 1 0 = 0
    · have idle : R.S = Q.S := by
        funext i j
        simp [R, reduceRows, hb, step, SmithRowOperations.rowAdd]
      intro i j
      change (R.S j i).natAbs ≤ H
      rw [idle]
      exact he j i
    · have pos := Int.gcd_pos_of_ne_zero_right (Q.S 0 0) hb
      rw [← gcd] at pos
      have last : (R.S 1 1).natAbs ≤ H :=
        (Nat.le_mul_of_pos_left _ pos).trans prod
      have piv : (R.S 0 0).natAbs ≤ H :=
        gcd ▸ (Int.gcd_le_natAbs_right _ hb).trans (he 1 0)
      have arm : (R.S 0 1).natAbs ≤ H := by
        by_cases hd : Q.S 0 0 ∣ Q.S 1 0
        · rw [show R.S 0 1 = Q.S 0 1 from reduceRows_pivot_of_dvd Q _ _ _ _ hd _]
          exact he 0 1
        by_cases ha : Q.S 0 0 = 0
        · have swap : R.S 0 1 = Q.S 1 1 := by
            change (reduceRows Q 0 1 (by decide) 0).S 0 1 = _
            rw [reduceRows, ite_eq_right hd, pivot, ha]
            rw [gcdTrace, dite_eq_right hb, Int.zero_tmod, neg_zero, gcdTrace, dite_eq_left rfl,
              List.append_nil]
            exact (pairStep_rows _ _ _ _ _).1 _
          rw [swap]
          exact he 1 1
        · have hu := gcdTrace_pivot_scaled Q 0 1 (by decide) _ _ ha hb 1
          have eqn : R = pivot Q 0 1 (by decide) 0 := by simp [R, reduceRows, hd]
          change Int.gcd _ _ * ((pivot Q 0 1 (by decide) 0).S 0 1).natAbs ≤ _ at hu
          rw [← eqn, ← gcd] at hu
          exact ((Nat.le_mul_of_pos_left _ pos).trans hu).trans (by
            simpa [crossProducts, Nat.add_comm] using hc)
      intro i j
      change (R.S j i).natAbs ≤ H
      fin_cases i <;> fin_cases j
      · exact piv
      · simp [clear]
      · exact arm
      · exact last
  · change (R.S 0 0).natAbs * (R.S 1 1).natAbs + (R.S 0 1).natAbs * (R.S 1 0).natAbs ≤ H
    rw [clear]
    simpa using prod

private theorem column_budget (Q : State 2 2) (w : ℕ)
    (he : ∀ i j, (Q.S i j).natAbs < 2^w) :
    budget (columnTrace Q 0) ≤ 18*w + 1 := by
  have h := reduceRows_budget Q 0 1 (by decide) 0
  have hp := Nat.size_le.mpr (he 0 0)
  have ht := Nat.size_le.mpr (he 1 0)
  change budget (reduceRowsTrace Q 0 1 (by decide) 0 ++ []) ≤ _
  rw [List.append_nil]
  omega

/-- Both orientations use the same original allowance at every pass. -/
theorem crosses_budget (Q : State 2 2) (w t : ℕ)
    (he : ∀ i j, (Q.S i j).natAbs < 2^w) (hc : crossProducts Q < 2^w) :
    budget (crossesTrace Q 0 t) ≤ t * (36*w + 2) := by
  induction t generalizing Q with
  | zero => simp [crossesTrace, budget]
  | succ t ih =>
    have lift (T : State 2 2) (ht : ∀ i j, (T.S i j).natAbs < 2^w)
        (hp : crossProducts T < 2^w) :
        (∀ i j, ((turn T).S i j).natAbs < 2^w) ∧ crossProducts (turn T) < 2^w := by
      have pos : 0 < 2^w := by positivity
      have h := turn_preserves_bound T (2^w-1) (fun i j => by have := ht i j; omega) (by omega)
      exact ⟨fun i j => by have := h.1 i j; omega, by have := h.2; omega⟩
    have mid := lift Q he hc
    have next := lift (turn Q) mid.1 mid.2
    have tail := ih (cross Q 0) next.1 next.2
    have col := column_budget Q w he
    have row := column_budget (turn Q) w mid.1
    rw [crossesTrace, budget_append, crossTrace, budget_append, transpose_budget, Nat.succ_mul]
    change budget (columnTrace Q 0) + budget (columnTrace (turn Q) 0) + _ ≤ _
    omega

private theorem last_stage_empty (Q : State 2 2) (t : ℕ) :
    crossesTrace Q 1 t = [] := by
  induction t generalizing Q with
  | zero => rfl
  | succ t ih =>
    rw [crossesTrace, ih, List.append_nil]
    rfl

/-- The two orientations each pay for one reducer per pass. -/
def budgetBound (s : ℕ) := (s + 1) * (36 * (2*s + 1) + 2)

/-- The complete computed multiplier trace has quadratic charge in the
canonical dense input length for every signed two-by-two input, at any rank. -/
theorem decompose_budget (A : Dense) (hr : A.rows = 2) (hc : A.cols = 2) :
    budget (decomposeTrace A) ≤ budgetBound (encode A).length := by
  obtain ⟨m, n, entries, count⟩ := A
  change m = 2 at hr
  change n = 2 at hc
  subst m
  subst n
  let A : Dense := ⟨2, 2, entries, count⟩
  let Q : State 2 2 := initial A.toMatrix
  let s := (encode A).length
  change budget (finishTrace Q 0) ≤ (s+1) * (36*(2*s+1) + 2)
  have field (i j : Fin 2) : (Q.S i j).natAbs < 2^s :=
    Nat.size_le.mp (entry_size_le_input_length A i j)
  have large : 2^s ≤ (2:ℕ)^(2*s+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have prod (i j k l : Fin 2) :
      (Q.S i j).natAbs * (Q.S k l).natAbs < 2^s * 2^s :=
    Nat.mul_lt_mul_of_lt_of_lt (field i j) (field k l)
  have bound : crossProducts Q < 2^(2*s+1) := by
    rw [show 2*s+1 = (s+s)+1 by omega, pow_succ, pow_add]
    unfold crossProducts
    have := prod 0 0 1 1
    have := prod 1 0 0 1
    omega
  have h := crosses_budget Q (2*s+1) (isolationPasses Q 0)
    (fun i j => (field i j).trans_le large) bound
  have passes := isolationPasses_le_input_length A 0
  have finish : finishTrace Q 0 = isolateTrace Q 0 := by
    have idle : isolateTrace (isolate Q 0) 1 = [] := last_stage_empty _ _
    rw [finishTrace, dite_eq_left (by decide), finishTrace, dite_eq_left (by decide),
      finishTrace_of_done _ _ (by decide), idle, List.append_nil, List.append_nil]
  rw [finish]
  exact h.trans (Nat.mul_le_mul_right _ passes)

/-- Bound the diagonalized matrix and both pairs of integer basis maps even
inside a Euclidean step, for every prefix of the computed additions. -/
theorem decompose_prefix_bound (A : Dense) (hr : A.rows = 2) (hc : A.cols = 2) (t : ℕ) :
    let s := (encode A).length
    SmithPivotBounds.Bounded (run (initial A.toMatrix) ((decomposeTrace A).take t))
      (2 ^ (s + budgetBound s)) := by
  intro s
  have start := SmithPivotBounds.initial_pow_bound A.toMatrix s (fun i j =>
    (Nat.size_le.mp (entry_size_le_input_length A i j)).le)
  have parts := budget_append ((decomposeTrace A).take t) ((decomposeTrace A).drop t)
  rw [List.take_append_drop] at parts
  have total := decompose_budget A hr hc
  apply (run_budget_bound _ _ s start).mono
  apply Nat.pow_le_pow_right (by decide)
  dsimp only [s] at *
  omega

/-- Length of the actual five framed output matrices, including the inverses. -/
theorem decompose_output_length (A : Dense) (hr : A.rows = 2) (hc : A.cols = 2) :
    let s := (encode A).length
    (SmithDecomposition.encode (SmithDiagonalization.decompose A)).length ≤
      80 * (s + budgetBound s + 1) + 145 := by
  intro s
  have h := decompose_prefix_bound A hr hc (decomposeTrace A).length
  rw [List.take_length] at h
  have size := SmithDecomposition.encode_length_le_of_entry_bits _ _ h.result_entry_bits
  rw [decomposeTrace_result] at size
  apply size.trans
  rw [hr, hc]
  dsimp only [s]
  omega

#print axioms decompose_prefix_bound
#print axioms decompose_output_length
#print axioms gcdTrace_pivot_scaled
#print axioms crosses_budget
#print axioms decompose_budget

end PhdThesisLean.SmithTwoByTwoBudget
