import PhdThesisLean.SmithPivotMinorTransport
import PhdThesisLean.SmithExactStages
import PhdThesisLean.SmithMultiplierBudget

/-!
# A closed family of minors through a complete computed sweep

All minors of a fixed order form a family closed under changing the selected
rows. A reducer charges its selected-entry width once, independently of minor
order. The selected-column invariant then gives an additive width charge over
every target of a complete column sweep. Transposition covers row sweeps.

This local closure does not bound alternating sweeps or later diagonal stages
in the original input, and supplies no encoded-machine runtime theorem.
-/

namespace PhdThesisLean.SmithMinorFamily

open Matrix SmithTrace SmithPivot SmithReduction SmithRowOperations
  SmithPivotMinors SmithPivotMinorTransport SmithSweepBounds SmithColumn
  SmithEncoding

variable {m n q : ℕ}

/-- A common magnitude bound for every minor of order `q`. Repeated row or
column selections are allowed and have zero determinant. Order zero costs one. -/
def MinorBound (A : Matrix (Fin m) (Fin n) ℤ) (q H : ℕ) : Prop :=
  ∀ (f : Fin q → Fin m) (g : Fin q → Fin n), (A.submatrix f g).det.natAbs ≤ H

theorem MinorBound.mono {A : Matrix (Fin m) (Fin n) ℤ} {H K : ℕ}
    (h : MinorBound A q H) (hHK : H ≤ K) : MinorBound A q K :=
  fun f g => (h f g).trans hHK

private theorem det_zero_of_not_injective (A : Matrix (Fin m) (Fin n) ℤ)
    (f : Fin q → Fin m) (g : Fin q → Fin n) (hf : ¬ Function.Injective f) :
    (A.submatrix f g).det = 0 := by
  classical
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hf
  exact Matrix.det_zero_of_row_eq hne (by ext j; exact congrArg (fun i => A i (g j)) hab)

/-- Replacing one row selects another member of the same minor family.
In particular the replacement is allowed to repeat an existing row. -/
theorem MinorBound.rowMinor {A : Matrix (Fin m) (Fin n) ℤ} {H : ℕ}
    (h : MinorBound A q H) (f : Fin q → Fin m) (g : Fin q → Fin n)
    (a : Fin q) (i : Fin m) : (rowMinor A f g a i).natAbs ≤ H := by
  have he : (A.submatrix f g).updateRow a (fun j => A i (g j)) =
      A.submatrix (Function.update f a i) g := by
    ext b j
    by_cases hb : b = a <;> simp [Matrix.updateRow, Function.update, hb]
  change ((A.submatrix f g).updateRow a (fun j => A i (g j))).det.natAbs ≤ H
  rw [he]
  exact h (Function.update f a i) g

private theorem run_minor_closed (Q : State m n) (r s : Fin m) (hrs : r ≠ s)
    (ops : List (Op m n)) (hops : ∀ op ∈ ops, RowPair r s op)
    (f : Fin q → Fin m) (g : Fin q → Fin n) (hf : Function.Injective f)
    (hclosed : (∃ a, f a = r) ↔ ∃ a, f a = s) :
    ((run Q ops).S.submatrix f g).det = (Q.S.submatrix f g).det := by
  induction ops generalizing Q with
  | nil => rfl
  | cons op ops ih =>
      rw [run, ih (step Q op) (fun x hx => hops x (by simp [hx]))]
      have hop := hops op (by simp)
      cases op with
      | col u v huv c => exact False.elim hop
      | row u v huv c =>
          have hsame : (∃ a, f a = u) ↔ ∃ a, f a = v := by
            rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hclosed
            · exact hclosed.symm
          by_cases hv : ∃ a, f a = v
          · obtain ⟨a, ha⟩ := hv
            exact SmithExactStages.rowAdd_minor Q.S f g hf v u huv.symm c a ha
          · have hu : ¬ ∃ a, f a = u := fun h => hv (hsame.mp h)
            congr 1
            ext a j
            simp [step, rowAdd, show f a ≠ u from fun he => hu ⟨a, he⟩]

private theorem reducer_rowPair (Q : State m n) (r s : Fin m) (h : r ≠ s)
    (j : Fin n) : ∀ op ∈ reduceRowsTrace Q r s h j, RowPair r s op := by
  unfold reduceRowsTrace
  split_ifs
  · intro op hop
    simp only [List.mem_singleton] at hop
    subst op
    exact Or.inr ⟨rfl, rfl⟩
  · exact gcdTrace_rowPair r s h _ _

/-- One actual reducer transports the entire minor family, including minors
containing neither or both mixed rows, at every unfinished addition prefix. -/
theorem reduceRowsTrace_prefix_minorBound (Q : State m n)
    (r s : Fin m) (hrs : r ≠ s) (j : Fin n) (d c t : ℕ) (hc : 0 < c)
    (hx : (Q.S r j).natAbs < 2 ^ c) (hy : (Q.S s j).natAbs < 2 ^ c)
    (hM : MinorBound Q.S q (2 ^ d)) :
    MinorBound (run Q ((reduceRowsTrace Q r s hrs j).take t)).S q (2 ^ (d + 9 * c)) := by
  classical
  intro f g
  by_cases hf : Function.Injective f
  · by_cases hclosed : (∃ a, f a = r) ↔ ∃ a, f a = s
    · rw [run_minor_closed Q r s hrs _ (fun op hop =>
        reducer_rowPair Q r s hrs j op (List.mem_of_mem_take hop)) f g hf hclosed]
      exact (hM f g).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · have hone : (∃ a, f a = r) ∧ (¬ ∃ a, f a = s) ∨
          (∃ a, f a = s) ∧ (¬ ∃ a, f a = r) := by tauto
      rcases hone with ⟨⟨a, ha⟩, hs⟩ | ⟨⟨a, ha⟩, hr⟩
      · rw [← rowMinor_self _ f g a]
        exact reduceRowsTrace_prefix_minor_pow_bound Q r s hrs j d c t hc hx hy
          f g a (fun b hb => ⟨fun he => hb (hf (he.trans ha.symm)),
            fun he => hs ⟨b, he⟩⟩) (hM.rowMinor f g a) (f a)
      · rw [← rowMinor_self _ f g a]
        exact reduceRowsTrace_prefix_minor_pow_bound Q r s hrs j d c t hc hx hy
          f g a (fun b hb => ⟨fun he => hr ⟨b, he⟩,
            fun he => hb (hf (he.trans ha.symm))⟩) (hM.rowMinor f g a) (f a)
  · rw [det_zero_of_not_injective _ f g hf]
    exact Nat.zero_le _

/-- A complete sweep charges `9c` per target, with the same selected-column
width `c` at every boundary. The minor family is reselected after each reducer. -/
theorem sweepRowsTrace_prefix_minorBound (Q : State m n) (r : Fin m) (j : Fin n)
    (rows : List (Fin m)) (d c t : ℕ) (hc : 0 < c)
    (hS : ∀ i, (Q.S i j).natAbs < 2 ^ c) (hM : MinorBound Q.S q (2 ^ d)) :
    MinorBound (run Q ((sweepRowsTrace Q r j rows).take t)).S q
      (2 ^ (d + rows.length * (9 * c))) := by
  induction rows generalizing Q d t with
  | nil => simpa only [sweepRowsTrace, List.take_nil, run, List.length_nil,
      Nat.zero_mul, Nat.add_zero] using hM
  | cons s rows ih =>
      simp only [sweepRowsTrace]
      split_ifs with hrs
      · exact (ih Q d t hS hM).mono (Nat.pow_le_pow_right (by decide)
          (by simp only [List.length_cons]; nlinarith))
      · have hfirst := reduceRowsTrace_prefix_minorBound Q r s hrs j d c t hc
          (hS r) (hS s) hM
        by_cases ht : t ≤ (reduceRowsTrace Q r s hrs j).length
        · simpa only [List.take_append, Nat.sub_eq_zero_of_le ht, List.take_zero,
            List.append_nil] using hfirst.mono (Nat.pow_le_pow_right (by decide)
              (by simp only [List.length_cons]; nlinarith))
        · have hnext : MinorBound (reduceRows Q r s hrs j).S q (2 ^ (d + 9 * c)) := by
            simpa only [List.take_length, reduceRowsTrace_run] using
              reduceRowsTrace_prefix_minorBound Q r s hrs j d c
                (reduceRowsTrace Q r s hrs j).length hc (hS r) (hS s) hM
          have htail := ih (reduceRows Q r s hrs j) (d + 9 * c)
            (t - (reduceRowsTrace Q r s hrs j).length)
            (reduceRows_column_lt Q r s hrs j c hS) hnext
          simpa only [List.take_append, List.take_of_length_le (by omega :
              (reduceRowsTrace Q r s hrs j).length ≤ t), SmithSweepBounds.run_append,
            reduceRowsTrace_run] using (show
              MinorBound (run (reduceRows Q r s hrs j)
                ((sweepRowsTrace (reduceRows Q r s hrs j) r j rows).take
                  (t - (reduceRowsTrace Q r s hrs j).length))).S q
                (2 ^ (d + (s :: rows).length * (9 * c))) from by
              convert htail using 1
              congr 1
              simp only [List.length_cons]
              ring)

/-- Total active-column wrapper. Missing positions and empty rectangles are
idle, and no rank, nonzero-pivot or divisibility hypothesis is imposed. -/
theorem columnTrace_prefix_minorBound (Q : State m n) (k d c t : ℕ) (hc : 0 < c)
    (hS : ∀ i j, (Q.S i j).natAbs < 2 ^ c) (hM : MinorBound Q.S q (2 ^ d)) :
    MinorBound (run Q ((columnTrace Q k).take t)).S q (2 ^ (d + m * (9 * c))) := by
  unfold columnTrace
  split_ifs
  · exact (sweepRowsTrace_prefix_minorBound _ _ _ _ d c t hc (fun i => hS i _) hM).mono
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (activeRows_length_le m k)) d))
  all_goals
    simpa only [List.take_nil, run] using
      (hM.mono (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))

/-- Transposition exchanges the two selections without changing magnitude. -/
theorem MinorBound.transpose {A : Matrix (Fin m) (Fin n) ℤ} {H : ℕ}
    (h : MinorBound A q H) : MinorBound A.transpose q H := by
  intro f g
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
  exact h g f

/-- The same entire-family bound at each actual column-addition prefix of a
row sweep. This is the trace used in the second half of `crossTrace`. -/
theorem rowTrace_prefix_minorBound (Q : State m n) (k d c t : ℕ) (hc : 0 < c)
    (hS : ∀ i j, (Q.S i j).natAbs < 2 ^ c) (hM : MinorBound Q.S q (2 ^ d)) :
    MinorBound (run Q (((columnTrace (transposeState Q) k).map transposeOp).take t)).S q
      (2 ^ (d + n * (9 * c))) := by
  have hb := (columnTrace_prefix_minorBound (transposeState Q) k d c t hc
    (fun i j => hS j i) hM.transpose).transpose
  have he := run_transpose (transposeState Q) ((columnTrace (transposeState Q) k).take t)
  rw [transposeState_twice] at he
  rw [← List.map_take, he]
  exact hb

/-- Reuse the existing determinant estimate for the incoming family, paying
for its order. This estimate is not reapplied at every row reducer. -/
theorem minorBound_of_entries (A : Matrix (Fin m) (Fin n) ℤ) (w : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ w) : MinorBound A q (2 ^ (q * (w + q))) := by
  intro f g
  exact (RationalWitnessBounds.det_natAbs_le_pow (A.submatrix f g)
    (fun i j => hA (f i) (g j))).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left q (Nat.add_le_add_left
        (Nat.size_le.mpr Nat.lt_two_pow_self) w)))

private theorem dense_sweep_budget (A : Dense) (q : ℕ) (hq : q ≤ A.rows) :
    q * ((SmithEncoding.encode A).length + q) +
      A.rows * (9 * (SmithEncoding.encode A).length) ≤
        11 * (SmithEncoding.encode A).length ^ 2 := by
  have hd := SmithEncoding.dimensions_le_length A
  have hr : A.rows ≤ (SmithEncoding.encode A).length := by omega
  have horder := hq.trans hr
  have hfirst := Nat.mul_le_mul horder
    (Nat.add_le_add_left horder (SmithEncoding.encode A).length)
  have hnext := Nat.mul_le_mul_right (9 * (SmithEncoding.encode A).length) hr
  nlinarith

/-- In the actual binary input length `s`, all minors at all prefixes of one
total active-column sweep have at most `11s²+1` magnitude bits. Injectivity
pays the order from the dimension header; repeated selections give zero. -/
theorem dense_columnTrace_prefix_minor_bits (A : Dense) (k t : ℕ)
    (f : Fin q → Fin A.rows) (g : Fin q → Fin A.cols) :
    (((run (initial A.toMatrix)
      ((columnTrace (initial A.toMatrix) k).take t)).S.submatrix f g).det).natAbs.size ≤
        11 * (SmithEncoding.encode A).length ^ 2 + 1 := by
  classical
  by_cases hf : Function.Injective f
  · let L := (SmithEncoding.encode A).length
    have hA : ∀ i j, (A.toMatrix i j).natAbs < 2 ^ L :=
      fun i j => Nat.size_le.mp (SmithIsolationCount.entry_size_le_input_length A i j)
    have hL : 0 < L := by have := SmithEncoding.dimensions_le_length A; omega
    have hb := columnTrace_prefix_minorBound (initial A.toMatrix) k (q * (L + q)) L t hL
      hA (minorBound_of_entries A.toMatrix L (fun i j => (hA i j).le)) f g
    have horder : q ≤ A.rows := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    have hbudget := dense_sweep_budget A q horder
    have hs := Nat.size_le_size (hb.trans (Nat.pow_le_pow_right (by decide) hbudget))
    simpa only [Nat.size_pow] using hs
  · rw [det_zero_of_not_injective _ f g hf]
    simp

/-- The transposed dense-input result pays for column orders from the original
column header and covers the actual mapped row-sweep trace. -/
theorem dense_rowTrace_prefix_minor_bits (A : Dense) (k t : ℕ)
    (f : Fin q → Fin A.rows) (g : Fin q → Fin A.cols) :
    (((run (initial A.toMatrix)
      (((columnTrace (transposeState (initial A.toMatrix)) k).map transposeOp).take t)).S.submatrix
        f g).det).natAbs.size ≤ 11 * (SmithEncoding.encode A).length ^ 2 + 1 := by
  classical
  by_cases hg : Function.Injective g
  · let L := (SmithEncoding.encode A).length
    have hA : ∀ i j, (A.toMatrix i j).natAbs < 2 ^ L :=
      fun i j => Nat.size_le.mp (SmithIsolationCount.entry_size_le_input_length A i j)
    have hd := SmithEncoding.dimensions_le_length A
    have hL : 0 < L := by omega
    have hb := rowTrace_prefix_minorBound (initial A.toMatrix) k (q * (L + q)) L t hL
      hA (minorBound_of_entries A.toMatrix L (fun i j => (hA i j).le)) f g
    have horder : q ≤ A.cols := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg
    have hcol : A.cols ≤ L := by omega
    have hq := horder.trans hcol
    have hfirst := Nat.mul_le_mul hq (Nat.add_le_add_left hq L)
    have hnext := Nat.mul_le_mul_right (9 * L) hcol
    have hbudget : q * (L + q) + A.cols * (9 * L) ≤ 11 * L ^ 2 := by nlinarith
    have hs := Nat.size_le_size (hb.trans (Nat.pow_le_pow_right (by decide) hbudget))
    simpa only [Nat.size_pow] using hs
  · rw [← Matrix.det_transpose, Matrix.transpose_submatrix,
      det_zero_of_not_injective _ g f hg]
    simp

/-- A two-row column sweep preserves the signed minor of every column pair. -/
theorem twoRow_column_minor {n : ℕ} (Q : State 2 (n+1)) (j l : Fin (n+1)) :
    let M := SmithSweep.clearActiveColumn Q 0
    M.S 0 j * M.S 1 l - M.S 0 l * M.S 1 j = Q.S 0 j * Q.S 1 l - Q.S 0 l * Q.S 1 j := by
  let g : Fin 2 → Fin (n+1) := ![j,l]
  have h := run_minor_closed Q 0 1 (by decide) _
    (reducer_rowPair Q 0 1 (by decide) 0) id g Function.injective_id
    (by simp)
  have hmid : SmithSweep.clearActiveColumn Q 0 = reduceRows Q 0 1 (by decide) 0 := by
    simp [SmithSweep.clearActiveColumn, activeRows, List.finRange_succ, List.finRange_zero,
      SmithSweep.sweepRows]
  rw [reduceRowsTrace_run, ← hmid] at h
  simpa [Matrix.det_fin_two, g] using h

/-- In two rows even a nonexact first reducer preserves the signed numerator
of every bottom entry at the column midpoint. -/
theorem twoRow_column_numerator {n : ℕ} (Q : State 2 (n+1)) (l : Fin (n+1)) :
    (SmithSweep.clearActiveColumn Q 0).S 0 0 * (SmithSweep.clearActiveColumn Q 0).S 1 l =
      Q.S 0 0 * Q.S 1 l - Q.S 0 l * Q.S 1 0 := by
  have h := twoRow_column_minor Q 0 l
  have hz := SmithSweep.clearActiveColumn_clears Q 0 (by decide) (by omega) 1 (by decide)
  change (SmithSweep.clearActiveColumn Q 0).S 1 0 = 0 at hz
  simpa only [hz, mul_zero, sub_zero] using h

/-- Exact divisibility is needed only on the midpoint row. The perpendicular
sweep then leaves the bottom entries unchanged, preserving their numerators. -/
theorem twoRow_cross_numerator {n : ℕ} (Q : State 2 (n+1)) (l : Fin (n+1))
    (hd : ∀ j, (SmithSweep.clearActiveColumn Q 0).S 0 0 ∣
      (SmithSweep.clearActiveColumn Q 0).S 0 j) :
    (SmithSweep.clearActiveColumn Q 0).S 0 0 * (SmithSweep.cross Q 0).S 1 l =
      Q.S 0 0 * Q.S 1 l - Q.S 0 l * Q.S 1 0 := by
  rw [← twoRow_column_numerator Q l]
  congr 1
  have hz := SmithSweep.clearActiveColumn_clears Q 0 (by decide) (by omega) 1 (by decide)
  change (SmithSweep.clearActiveColumn Q 0).S 1 0 = 0 at hz
  change (SmithSweep.clearActiveColumn (transposeState (SmithSweep.clearActiveColumn Q 0)) 0).S l 1 = _
  rw [SmithSweep.clearActiveColumn, dite_eq_left (by omega), dite_eq_left (by decide)]
  rw [SmithExactDivision.sweepRows_entry_of_dvd _ _ _ _ hd]
  simp [transposeState, hz]

/-- Binary width of a product is at most the sum of operand widths. -/
private theorem abs_mul_lt_width (a b : ℤ) :
    (a*b).natAbs < 2 ^ (a.natAbs.size + b.natAbs.size) := by
  rw [Int.natAbs_mul, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

/-- Splitting the ordered target list replays the same two successive sweeps. -/
theorem sweepRows_append (Q : State m n) (r : Fin m) (j : Fin n)
    (xs ys : List (Fin m)) :
    SmithSweep.sweepRows Q r j (xs ++ ys) =
      SmithSweep.sweepRows (SmithSweep.sweepRows Q r j xs) r j ys := by
  induction xs generalizing Q with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.cons_append, SmithSweep.sweepRows]
    split_ifs <;> apply ih

/-- A target visited once is frozen after its reduction. Its final numerator
uses the pivot at exposure, but both target factors come from before the
whole sweep. The prefix and suffix may contain nondividing reductions. -/
theorem mixed_sweep_target_numerator (Q : State m n) (r i : Fin m) (j l : Fin n)
    (xs ys : List (Fin m)) (hr : r ≠ i) (hx : i ∉ xs) (hy : i ∉ ys) :
    let P := SmithSweep.sweepRows Q r j xs
    let R := reduceRows P r i hr j
    R.S r j * (SmithSweep.sweepRows Q r j (xs ++ i :: ys)).S i l =
      P.S r j * Q.S i l - Q.S i j * P.S r l := by
  dsimp only
  rw [sweepRows_append, SmithSweep.sweepRows, dite_eq_right hr,
    SmithSweep.sweepRows_outside _ _ _ ys i hr.symm hy]
  have h := (reduceRows_target_numerators (SmithSweep.sweepRows Q r j xs) r i hr j l r).1
  simpa only [SmithSweep.sweepRows_outside Q r j xs i hr.symm hx] using h

/-- Each final target width pays for the mixed pivot fields at its own visit.
In particular, later changes to the pivot add no further charge to that target. -/
theorem mixed_sweep_target_width (Q : State m n) (r i : Fin m) (j l : Fin n)
    (xs ys : List (Fin m)) (hr : r ≠ i) (hx : i ∉ xs) (hy : i ∉ ys) :
    let P := SmithSweep.sweepRows Q r j xs
    ((SmithSweep.sweepRows Q r j (xs ++ i :: ys)).S i l).natAbs.size ≤
      1 + max ((P.S r j).natAbs.size + (Q.S i l).natAbs.size)
        ((Q.S i j).natAbs.size + (P.S r l).natAbs.size) := by
  let P := SmithSweep.sweepRows Q r j xs
  let R := reduceRows P r i hr j
  let z := (SmithSweep.sweepRows Q r j (xs ++ i :: ys)).S i l
  let w := max ((P.S r j).natAbs.size + (Q.S i l).natAbs.size)
        ((Q.S i j).natAbs.size + (P.S r l).natAbs.size)
  change z.natAbs.size ≤ 1 + w
  have hi := SmithSweep.sweepRows_outside Q r j xs i hr.symm hx
  by_cases hg : R.S r j = 0
  · have hc := (reduceRows_correct P r i hr j).2.1
    change (R.S r j).natAbs = _ at hc
    rw [hg] at hc
    have hz : P.S r j = 0 ∧ P.S i j = 0 := Int.gcd_eq_zero_iff.mp hc.symm
    have he : z = Q.S i l := by
      dsimp [z]
      rw [sweepRows_append, SmithSweep.sweepRows, dite_eq_right hr,
        SmithSweep.sweepRows_outside _ _ _ ys i hr.symm hy]
      change (reduceRows P r i hr j).S i l = _
      simp [reduceRows, hz.1, hz.2, step, rowAdd, P, hi]
    rw [he]
    exact (Nat.le_add_left _ _).trans ((le_max_left _ _).trans (Nat.le_add_left w 1))
  · have he := mixed_sweep_target_numerator Q r i j l xs ys hr hx hy
    change R.S r j * z = P.S r j * Q.S i l - Q.S i j * P.S r l at he
    have hb := Int.natAbs_sub_le (P.S r j * Q.S i l) (Q.S i j * P.S r l)
    rw [← he, Int.natAbs_mul] at hb
    have hm := Nat.le_mul_of_pos_left z.natAbs (Int.natAbs_pos.mpr hg)
    have h₁ : (P.S r j * Q.S i l).natAbs < 2 ^ w :=
      (abs_mul_lt_width _ _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have h₂ : (Q.S i j * P.S r l).natAbs < 2 ^ w :=
      (abs_mul_lt_width _ _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    apply Nat.size_le.mpr
    rw [Nat.add_comm 1 w, pow_succ]
    omega

/-- For the actual perpendicular sweep, each original midpoint target is
charged once, paired with the two pivot coordinates at the instant it is
visited. No divisibility or nonzero condition is imposed on the midpoint. -/
theorem twoRow_mixed_cross_trailing_width {n : ℕ} (Q : State 2 (n+1)) :
    let M := SmithSweep.clearActiveColumn Q 0
    let rows := activeRows (n+1) 0
    let P := fun i : Fin (n+1) =>
      SmithSweep.sweepRows (transposeState M) 0 0 (rows.take (rows.idxOf i))
    (∑ t : Fin n, ((SmithSweep.cross Q 0).S 1 t.succ).natAbs.size) ≤
      ∑ t : Fin n, (1 + max (((P t.succ).S 0 0).natAbs.size + (M.S 1 t.succ).natAbs.size)
        ((M.S 0 t.succ).natAbs.size + ((P t.succ).S 0 1).natAbs.size)) := by
  intro M rows P
  apply Finset.sum_le_sum
  intro t _
  have hi : t.succ ∈ rows := (mem_activeRows _ _).mpr (by simp)
  obtain ⟨xs, ys, hsplit⟩ := List.mem_iff_append.mp hi
  have hnd : rows.Nodup := (List.nodup_finRange _).filter _
  rw [hsplit] at hnd
  have hx : t.succ ∉ xs := fun hm => (List.disjoint_of_nodup_append hnd) hm (by simp)
  have hy := (List.nodup_cons.mp (List.nodup_append'.mp hnd).2.1).1
  have ht : rows.take (rows.idxOf t.succ) = xs := by
    rw [hsplit, List.idxOf_append_of_notMem hx]
    simp
  have h := mixed_sweep_target_width (transposeState M) 0 t.succ 0 1 xs ys
    (Fin.succ_ne_zero _).symm hx hy
  dsimp only [P]
  rw [ht]
  change ((SmithSweep.clearActiveColumn (transposeState M) 0).S t.succ 1).natAbs.size ≤ _
  rw [SmithSweep.clearActiveColumn, dite_eq_left (by omega), dite_eq_left (by decide)]
  change ((SmithSweep.sweepRows (transposeState M) 0 0 rows).S t.succ 1).natAbs.size ≤ _
  rw [hsplit]
  exact h

#print axioms twoRow_mixed_cross_trailing_width
#print axioms mixed_sweep_target_numerator
#print axioms mixed_sweep_target_width

/-- With a nonzero midpoint pivot dividing its row, the first-column widths
are paid once per trailing column, and each other entry width only once. -/
theorem twoRow_cross_trailing_width {n : ℕ} (Q : State 2 (n+1))
    (hp : (SmithSweep.clearActiveColumn Q 0).S 0 0 ≠ 0)
    (hd : ∀ j, (SmithSweep.clearActiveColumn Q 0).S 0 0 ∣
      (SmithSweep.clearActiveColumn Q 0).S 0 j) :
    (∑ j : Fin n, ((SmithSweep.cross Q 0).S 1 j.succ).natAbs.size) ≤
      n * (1 + (Q.S 0 0).natAbs.size + (Q.S 1 0).natAbs.size) +
      ∑ j : Fin n, ((Q.S 0 j.succ).natAbs.size + (Q.S 1 j.succ).natAbs.size) := by
  have hsum (c : ℕ) : n * c = ∑ _j : Fin n, c := by simp
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  let w := (Q.S 0 0).natAbs.size + (Q.S 1 0).natAbs.size +
    ((Q.S 0 j.succ).natAbs.size + (Q.S 1 j.succ).natAbs.size)
  have h₁ := (abs_mul_lt_width (Q.S 0 0) (Q.S 1 j.succ)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show _ ≤ w by dsimp [w]; omega))
  have h₂ := (abs_mul_lt_width (Q.S 0 j.succ) (Q.S 1 0)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show _ ≤ w by dsimp [w]; omega))
  have hb := Int.natAbs_sub_le (Q.S 0 0 * Q.S 1 j.succ) (Q.S 0 j.succ * Q.S 1 0)
  rw [← twoRow_cross_numerator Q j.succ hd, Int.natAbs_mul] at hb
  have hmin := Nat.mul_le_mul_right ((SmithSweep.cross Q 0).S 1 j.succ).natAbs
    (show 1 ≤ ((SmithSweep.clearActiveColumn Q 0).S 0 0).natAbs from Int.natAbs_pos.mpr hp)
  rw [one_mul] at hmin
  apply Nat.size_le.mpr
  have hex : 1 + (Q.S 0 0).natAbs.size + (Q.S 1 0).natAbs.size +
      ((Q.S 0 j.succ).natAbs.size + (Q.S 1 j.succ).natAbs.size) = w+1 := by dsimp [w]; omega
  rw [hex, pow_succ]
  omega

open SmithSweep SmithIsolation SmithIsolationCount SmithMultiplierBudget SmithTraceCount

private theorem lastColumn_idle {n : ℕ} (T : State 2 (n+2)) :
    clearActiveColumn T 1 = T := by
  simp [clearActiveColumn, activeRows, List.finRange_succ, List.finRange_zero, sweepRows]

private theorem lastCross_isolated {n : ℕ} (T : State 2 (n+2)) :
    Isolated (cross T 1) 1 (by decide) (by omega) := by
  constructor
  · intro i hi
    omega
  · exact clearActiveRow_clears _ 1 (by decide) (by omega)

/-- At the last row the controller takes its seeding pass and, for a
nonzero seed, one additional pass over the newly cleared targets. -/
theorem twoRow_last_isolate_budget {n : ℕ} (T : State 2 (n+2)) :
    budget (isolateTrace T 1) ≤ (T.S 1 1).natAbs.size +
      columnCharge (transposeState T) 1 1 + (activeRows (n+2) 1).length := by
  have charge (X : State 2 (n+2)) (j : Fin (n+2)) : columnCharge X 1 j = 0 := by
    rw [columnCharge, show activeRows 2 1 = [] from by decide]
    rfl
  have second : columnCharge (transposeState (cross T 1)) 1 1 =
      (activeRows (n+2) 1).length := by
    unfold columnCharge
    have he : ((activeRows (n+2) 1).map fun i =>
        17 * ((transposeState (cross T 1)).S i 1).natAbs.size + 1) =
        (activeRows (n+2) 1).map (fun _ => 1) := by
      apply List.map_congr_left
      intro i hi
      have hz := (lastCross_isolated T).2 i ((mem_activeRows i 1).mp hi)
      change (cross T 1).S 1 i = 0 at hz
      simp [transposeState, hz]
    rw [he]
    simp
  have h := isolate_budget_credit T 1 (by decide) (by omega)
  have hp : isolationPasses T 1 = 1 ∨ isolationPasses T 1 = 2 := by
    unfold isolationPasses
    simp only [dite_eq_left (by decide : 1 < 2), dite_eq_left (by omega : 1 < n+2)]
    split
    · exact Or.inl rfl
    · right
      rw [nonzeroPasses, dite_eq_left (lastCross_isolated (cross T 1))]
  rcases hp with hp | hp <;>
    simp only [hp, exposedCharge, charge, lastColumn_idle, Nat.zero_add, Nat.add_zero] at h
  · change _ + _ ≤ (T.S 1 1).natAbs.size + columnCharge (transposeState T) 1 1 at h
    omega
  · change _ + _ ≤ (T.S 1 1).natAbs.size + (columnCharge (transposeState T) 1 1 +
        columnCharge (transposeState (cross T 1)) 1 1) at h
    rw [second] at h
    omega

private theorem sweep_idle (T : State m n) (r : Fin m) (j : Fin n) (rows : List (Fin m))
    (hz : ∀ i ∈ rows, T.S i j = 0) : sweepRows T r j rows = T := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    have ht := ih (fun a ha => hz a (List.mem_cons_of_mem _ ha))
    rw [sweepRows]
    split_ifs with he
    · exact ht
    · have hrow (A : Matrix (Fin m) (Fin n) ℤ) : rowAdd A i r 0 = A := by
        funext a b; simp [rowAdd]
      have hu : rowAdd T.U i r 0 = T.U := by funext a b; simp [rowAdd]
      have hv : colAdd T.Uinv r i 0 = T.Uinv := by funext a b; simp [colAdd]
      simpa [reduceRows, hz i (by simp), step, hrow, hu, hv] using ht

private theorem cross_idle_of_isolated (T : State m n) (k : ℕ) (hr : k<m) (hc : k<n)
    (hi : Isolated T k hr hc) : cross T k = T := by
  have hcol : clearActiveColumn T k = T := by
    simp only [clearActiveColumn, dite_eq_left hr, dite_eq_left hc]
    exact sweep_idle _ _ _ _ (fun i hi' => hi.1 i ((mem_activeRows i k).mp hi'))
  rw [cross, hcol, clearActiveRow, clearActiveColumn, dite_eq_left hc, dite_eq_left hr,
    sweep_idle, transposeState_twice]
  exact fun i hi' => hi.2 i ((mem_activeRows i k).mp hi')

private theorem isolate_eq_cross_of_midpoint_exact {n : ℕ} (Q : State 2 (n+2))
    (hp : (clearActiveColumn Q 0).S 0 0 ≠ 0)
    (hd : ∀ j, (clearActiveColumn Q 0).S 0 0 ∣ (clearActiveColumn Q 0).S 0 j) :
    isolate Q 0 = cross Q 0 := by
  let T := cross Q 0
  have hz : T.S 1 0 = 0 := by
    have e := twoRow_cross_numerator Q 0 hd
    rw [sub_self, mul_eq_zero] at e
    exact e.resolve_left hp
  have hi : Isolated T 0 (by decide) (by omega) := by
    constructor
    · intro i h
      have : i = 1 := Fin.ext (by change i.val = 1; omega)
      simpa [this] using hz
    · exact clearActiveRow_clears _ 0 (by decide) (by omega)
  show isolate Q 0 = T
  simp only [isolate, dite_eq_left (by decide : 0 < 2), dite_eq_left (by omega : 0 < n+2)]
  split
  · rfl
  · change isolateNonzero T 0 _ _ _ = T
    have hf := cross_idle_of_isolated T 0 (by decide) (by omega) hi
    have hi' : Isolated (cross T 0) 0 (by decide) (by omega) := by rw [hf]; exact hi
    rw [isolateNonzero, dite_eq_left hi', hf]

/-- When the first midpoint pivot and the next signed minor are one, the
first sweep of the second isolation pays exactly the binary widths of its
original two-column minors, plus one per visited column. -/
theorem twoRow_unit_second_cross_budget {n : ℕ} (Q : State 2 (n+2))
    (hp : (clearActiveColumn Q 0).S 0 0 = 1)
    (hminor : Q.S 0 0 * Q.S 1 1 - Q.S 0 1 * Q.S 1 0 = 1) :
    budget (crossTrace (isolate Q 0) 1) =
      ((activeRows (n+2) 1).map fun j =>
        (Q.S 0 0 * Q.S 1 j - Q.S 0 j * Q.S 1 0).natAbs.size + 1).sum := by
  have hd (j) : (clearActiveColumn Q 0).S 0 0 ∣ (clearActiveColumn Q 0).S 0 j := by simp [hp]
  rw [isolate_eq_cross_of_midpoint_exact Q (by simp [hp]) hd]
  let T := cross Q 0
  have entry (j : Fin (n+2)) : T.S 1 j = Q.S 0 0 * Q.S 1 j - Q.S 0 j * Q.S 1 0 := by
    simpa [T, hp] using twoRow_cross_numerator Q j hd
  have pivot : T.S 1 1 = 1 := (entry 1).trans hminor
  change budget (crossTrace T 1) = _
  rw [crossTrace, budget_append, transpose_budget, lastColumn_idle]
  have idle : columnTrace T 1 = [] := by rfl
  rw [idle, show budget ([] : List (Op 2 (n+2))) = 0 from rfl, Nat.zero_add]
  simp only [columnTrace, dite_eq_left (by omega : 1 < n+2), dite_eq_left (by decide : 1 < 2)]
  change budget (sweepRowsTrace (transposeState T) 1 1 (activeRows (n+2) 1)) = _
  rw [divisible_sweep_budget]
  · simp [transposeState, pivot, entry]
  · exact (List.nodup_finRange _).filter _
  · simp [mem_activeRows]
  · intro j _
    change T.S 1 1 ∣ T.S 1 j
    simp [pivot]

/-- The columns are (1, 2^b), (0, 1), followed by n copies of (1, 0). -/
def secondPivotFamily (b n : ℕ) : Matrix (Fin 2) (Fin (n+2)) ℤ :=
  fun i j => if i = 0 then (if j = 1 then 0 else 1)
    else if j = 0 then (2 : ℤ)^b else if j = 1 then 1 else 0

theorem secondPivotFamily_budget (b n : ℕ) :
    budget (crossTrace (isolate (initial (secondPivotFamily b n)) 0) 1) = n * (b+2) := by
  have tail_ne (j : Fin n) : j.succ.succ ≠ (1 : Fin (n+2)) := by
    intro h
    have e := congrArg Fin.val h
    change j.val + 1 + 1 = 1 at e
    omega
  let Q := initial (secondPivotFamily b n)
  have hp : (clearActiveColumn Q 0).S 0 0 = 1 := by
    change (reduceRows Q 0 1 (by decide) 0).S 0 0 = _
    simp [reduceRows, Q, initial, secondPivotFamily, step, rowAdd]
  have active : activeRows (n+2) 1 = (List.finRange n).map (fun j => j.succ.succ) := by
    simp [activeRows, List.finRange_succ, List.filter_map, List.map_map, Function.comp_def]
  rw [twoRow_unit_second_cross_budget Q hp (by simp [Q, initial, secondPivotFamily]), active]
  simp [Q, initial, secondPivotFamily, List.map_map, Function.comp_def, Int.natAbs_pow,
    Nat.size_pow, List.map_const', tail_ne]

theorem secondPivotFamily_input_length (b n : ℕ) :
    (encode (pack (secondPivotFamily b n)).val).length = 7*n + 2*b + 20 := by
  have tail_ne (j : Fin n) : j.succ.succ ≠ (1 : Fin (n+2)) := by
    intro h
    have e := congrArg Fin.val h
    change j.val + 1 + 1 = 1 at e
    omega
  let cost (z : ℤ) := 2 * z.natAbs.size + 2
  rw [encode_length]
  simp only [pack, List.map_ofFn, Function.comp_def,
    LeanNPHardness.BinaryNatLists.encodeNat_length_eq_size, List.sum_ofFn]
  change 2 + (n+2) + 2 + (∑ k, cost (secondPivotFamily b n (finProdFinEquiv.symm k).1
    (finProdFinEquiv.symm k).2)) = _
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Fin.sum_univ_two]
  simp [Fin.sum_univ_succ, secondPivotFamily, cost, Int.natAbs_pow, Nat.size_pow, tail_ne]
  omega

#print axioms secondPivotFamily_input_length
#print axioms secondPivotFamily_budget
#print axioms twoRow_unit_second_cross_budget

/-- Original-input magnitude widths bound the entire second isolator trace,
including its possible final sweep over zeros. -/
theorem twoRow_second_isolate_budget {n : ℕ} (Q : State 2 (n+2))
    (hp : (clearActiveColumn Q 0).S 0 0 ≠ 0)
    (hd : ∀ j, (clearActiveColumn Q 0).S 0 0 ∣ (clearActiveColumn Q 0).S 0 j) :
    budget (isolateTrace (isolate Q 0) 1) ≤
      18 * ((n+1) * (1 + (Q.S 0 0).natAbs.size + (Q.S 1 0).natAbs.size) +
        ∑ j : Fin (n+1), ((Q.S 0 j.succ).natAbs.size + (Q.S 1 j.succ).natAbs.size)) +
      2 * (n+2) := by
  let T := cross Q 0
  have hz : T.S 1 0 = 0 := by
    have e := twoRow_cross_numerator Q 0 hd
    rw [sub_self, mul_eq_zero] at e
    exact e.resolve_left hp
  have he : isolate Q 0 = T := isolate_eq_cross_of_midpoint_exact Q hp hd
  rw [he]
  let w (j : Fin (n+2)) := (T.S 1 j).natAbs.size
  let S := ∑ j : Fin (n+1), w j.succ
  have hsum : ∑ j, w j = S := by rw [Fin.sum_univ_succ]; simp [w, S, hz]
  have hfirst : w 1 ≤ S := by
    rw [← hsum]
    exact Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
  have hcharge : columnCharge (transposeState T) 1 1 ≤ 17*S + (n+2) := by
    let c (i : Fin (n+2)) := 17 * w i + 1
    have hsub := ((List.filter_sublist (l := List.finRange (n+2))
      (p := fun i => decide (1 < i.val))).map c).sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [← Fin.sum_univ_def] at hsub
    change _ ≤ ∑ i, (17 * w i + 1) at hsub
    apply le_trans hsub
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  have h := twoRow_last_isolate_budget T
  change _ ≤ w 1 + _ + _ at h
  have hl := activeRows_length_le (n+2) 1
  have hw : S ≤ _ := twoRow_cross_trailing_width Q hp hd
  omega

/-- Integer row and column additions preserve the signed full determinant
through every square trace, including an empty trace or empty matrix. -/
theorem square_run_det (Q : State n n) (ops : List (Op n n)) :
    (run Q ops).S.det = Q.S.det := by
  induction ops generalizing Q with
  | nil => rfl
  | cons op ops ih =>
    rw [run, ih]
    cases op with
    | row r s h c =>
      simp [step, rowAdd_eq_transvection_mul, Matrix.det_mul, h]
    | col r s h c =>
      simp [step, colAdd_eq_mul_transvection, Matrix.det_mul, h.symm]

/-- The whole first isolation, with any number of nonexact Euclidean passes,
transfers the original signed determinant to the pivot times the trailing
determinant. The identity includes singular inputs and a zero final pivot. -/
theorem square_isolate_det_transfer (Q : State (n+1) (n+1)) :
    (isolate Q 0).S 0 0 * ((isolate Q 0).S.submatrix Fin.succ Fin.succ).det =
      Q.S.det := by
  let T := isolate Q 0
  have hdet := square_run_det Q (isolateTrace Q 0)
  rw [isolateTrace_run] at hdet
  have hz (j : Fin n) : T.S 0 j.succ = 0 :=
    (isolate_isolated Q 0 (by omega) (by omega)).2 j.succ (by simp)
  change T.S 0 0 * (T.S.submatrix Fin.succ Fin.succ).det = _
  rw [← hdet]
  change _ = T.S.det
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [hz]

/-- For two rows and two columns, the remaining entry after the full first isolation
fits the larger sum of factor widths in the determinant plus one subtraction bit. -/
theorem twoByTwo_isolate_trailing_width (Q : State 2 2)
    (hp : (isolate Q 0).S 0 0 ≠ 0) :
    ((isolate Q 0).S 1 1).natAbs.size ≤
      1 + max ((Q.S 0 0).natAbs.size + (Q.S 1 1).natAbs.size)
        ((Q.S 0 1).natAbs.size + (Q.S 1 0).natAbs.size) := by
  let w := max ((Q.S 0 0).natAbs.size + (Q.S 1 1).natAbs.size)
    ((Q.S 0 1).natAbs.size + (Q.S 1 0).natAbs.size)
  have he := square_isolate_det_transfer (n := 1) Q
  simp only [Matrix.det_fin_one, Matrix.submatrix_apply, Fin.succ_zero_eq_one] at he
  rw [Matrix.det_fin_two Q.S] at he
  have hab := Int.natAbs_sub_le (Q.S 0 0 * Q.S 1 1) (Q.S 0 1 * Q.S 1 0)
  rw [← he, Int.natAbs_mul] at hab
  have hmin := Nat.mul_le_mul_right ((isolate Q 0).S 1 1).natAbs
    (show 1 ≤ ((isolate Q 0).S 0 0).natAbs from Int.natAbs_pos.mpr hp)
  rw [one_mul] at hmin
  have h₁ : (Q.S 0 0 * Q.S 1 1).natAbs < 2 ^ w :=
    (abs_mul_lt_width _ _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have h₂ : (Q.S 0 1 * Q.S 1 0).natAbs < 2 ^ w :=
    (abs_mul_lt_width _ _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  apply Nat.size_le.mpr
  change _ < 2 ^ (1 + w)
  rw [Nat.add_comm 1 w, pow_succ]
  omega

private def mixedExample : Matrix (Fin 2) (Fin 6) ℤ :=
  !![2, 1, 1, 1, 1, 1; 0, 1024, 0, 0, 0, 0]

/-- Dropping midpoint divisibility can violate the original tail-width
allowance even at the end of the full isolator. All widths and entries below
are evaluated by the kernel on the executable controller. -/
theorem mixed_tail_exceeds_exact_allowance :
    ∃ Q : State 2 6,
      (clearActiveColumn Q 0).S 0 0 ≠ 0 ∧
      ¬ (clearActiveColumn Q 0).S 0 0 ∣ (clearActiveColumn Q 0).S 0 1 ∧
      (∑ j : Fin 5, ((cross Q 0).S 1 j.succ).natAbs.size) = 56 ∧
      (∑ j : Fin 5, ((isolate Q 0).S 1 j.succ).natAbs.size) = 56 ∧
      5 * (1 + (Q.S 0 0).natAbs.size + (Q.S 1 0).natAbs.size) +
        (∑ j : Fin 5, ((Q.S 0 j.succ).natAbs.size + (Q.S 1 j.succ).natAbs.size)) = 31 := by
  refine ⟨initial mixedExample, ?_⟩
  decide +kernel

#print axioms square_run_det
#print axioms square_isolate_det_transfer
#print axioms twoByTwo_isolate_trailing_width
#print axioms mixed_tail_exceeds_exact_allowance

#print axioms twoRow_second_isolate_budget
#print axioms twoRow_last_isolate_budget
#print axioms twoRow_cross_trailing_width
#print axioms twoRow_column_numerator
#print axioms twoRow_cross_numerator
#print axioms MinorBound
#print axioms MinorBound.mono
#print axioms MinorBound.rowMinor
#print axioms reduceRowsTrace_prefix_minorBound
#print axioms sweepRowsTrace_prefix_minorBound
#print axioms columnTrace_prefix_minorBound
#print axioms MinorBound.transpose
#print axioms rowTrace_prefix_minorBound
#print axioms minorBound_of_entries
#print axioms dense_columnTrace_prefix_minor_bits
#print axioms dense_rowTrace_prefix_minor_bits

open SmithSweep SmithIsolationCount

/-- Count targets whose magnitude is not divisible by the pivot magnitude at
the actual visit, following the reducer even when the visit costs zero here. -/
def mixedVisits (Q : State m n) (r : Fin m) (j : Fin n) : List (Fin m) → ℕ
  | [] => 0
  | s :: rows => if h : r = s then mixedVisits Q r j rows else
      (if (Q.S r j).natAbs ∣ (Q.S s j).natAbs then 0 else 1) +
        mixedVisits (reduceRows Q r s h j) r j rows

theorem mixedVisits_credit (Q : State m n) (r : Fin m) (j : Fin n)
    (rows : List (Fin m)) (hp : Q.S r j ≠ 0) :
    mixedVisits Q r j rows + ((sweepRows Q r j rows).S r j).natAbs.size ≤
      (Q.S r j).natAbs.size := by
  induction rows generalizing Q with
  | nil => simp [mixedVisits, sweepRows]
  | cons s rows ih =>
    by_cases he : r = s
    · simpa [mixedVisits, sweepRows, he] using ih Q hp
    simp only [mixedVisits, sweepRows, dite_eq_right he]
    let R := reduceRows Q r s he j
    have hg : (R.S r j).natAbs = Int.gcd (Q.S r j) (Q.S s j) :=
      (reduceRows_correct Q r s he j).2.1
    have hpos : 0 < (R.S r j).natAbs := hg ▸ Int.gcd_pos_of_ne_zero_left _ hp
    have ht := ih R (Int.natAbs_pos.mp hpos)
    have hd := reduceRows_pivot_dvd Q r s he j
    have hle : (R.S r j).natAbs ≤ (Q.S r j).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hp) hd
    split_ifs with hx
    · simpa [R] using ht.trans (Nat.size_le_size hle)
    · have hne : (R.S r j).natAbs ≠ (Q.S r j).natAbs := by
        intro eq
        apply hx
        rw [← eq, hg]
        exact Nat.gcd_dvd_right _ _
      have hs := size_lt_of_halves hpos (two_mul_le_of_dvd_of_lt hd (lt_of_le_of_ne hle hne))
      change 1 + mixedVisits R r j rows + _ ≤ _
      lia

/-- Both sweep directions share one pivot-width allowance through successive
passes. The dimensions and the selected diagonal position are arbitrary. -/
def mixedCrossVisits (Q : State m n) (k : ℕ) (hr : k < m) (hc : k < n) : ℕ → ℕ
  | 0 => 0
  | t + 1 => mixedVisits Q ⟨k, hr⟩ ⟨k, hc⟩ (activeRows m k) +
      mixedVisits (transposeState (clearActiveColumn Q k)) ⟨k, hc⟩ ⟨k, hr⟩ (activeRows n k) +
      mixedCrossVisits (cross Q k) k hr hc t

theorem mixedCrossVisits_credit (Q : State m n) (k : ℕ) (hr : k < m) (hc : k < n)
    (t : ℕ) (hp : Q.S ⟨k, hr⟩ ⟨k, hc⟩ ≠ 0) :
    mixedCrossVisits Q k hr hc t + ((crosses Q k t).S ⟨k, hr⟩ ⟨k, hc⟩).natAbs.size ≤
      (Q.S ⟨k, hr⟩ ⟨k, hc⟩).natAbs.size := by
  induction t generalizing Q with
  | zero => simp [mixedCrossVisits, crosses]
  | succ t ih =>
    have col := mixedVisits_credit Q ⟨k, hr⟩ ⟨k, hc⟩ (activeRows m k) hp
    have hn := (clearActiveColumn_nonzero_le Q k hr hc hp).1
    have row := mixedVisits_credit (transposeState (clearActiveColumn Q k))
      ⟨k, hc⟩ ⟨k, hr⟩ (activeRows n k) hn
    have tail := ih (cross Q k) (cross_nonzero_le Q k hr hc hp).1
    simp only [mixedCrossVisits, crosses]
    let M := clearActiveColumn Q k
    have mid : M = sweepRows Q ⟨k, hr⟩ ⟨k, hc⟩ (activeRows m k) := by
      simp [M, clearActiveColumn, hr, hc]
    have fin : (cross Q k).S ⟨k, hr⟩ ⟨k, hc⟩ =
        (sweepRows (transposeState M) ⟨k, hc⟩ ⟨k, hr⟩ (activeRows n k)).S ⟨k, hc⟩ ⟨k, hr⟩ := by
      simp [cross, clearActiveRow, clearActiveColumn, hr, hc, M, transposeState]
    rw [← mid] at col
    rw [fin] at tail
    change _ + _ ≤ (M.S ⟨k, hr⟩ ⟨k, hc⟩).natAbs.size at row
    dsimp only [M] at *
    omega

/-- Start the controller on the original wire. A nonzero selected pivot pays
for all nondividing visits through its actual stopping time, with the final
pivot width still in credit. -/
theorem dense_mixed_isolate_visits (A : Dense) (k : ℕ) (hr : k < A.rows)
    (hc : k < A.cols) (hp : A.toMatrix ⟨k, hr⟩ ⟨k, hc⟩ ≠ 0) :
    let Q := initial A.toMatrix
    mixedCrossVisits Q k hr hc (isolationPasses Q k) +
      ((isolate Q k).S ⟨k, hr⟩ ⟨k, hc⟩).natAbs.size ≤ (encode A).length := by
  intro Q
  have h := mixedCrossVisits_credit Q k hr hc (isolationPasses Q k) hp
  rw [isolationPasses_replay] at h
  exact h.trans (entry_size_le_input_length A _ _)

#print axioms dense_mixed_isolate_visits
#print axioms mixedVisits_credit
#print axioms mixedCrossVisits_credit

/-- Multiplier bits spent on the nondividing visits of this sweep. Every visit,
including an exact one, advances the actual controller state. -/
def mixedBudget (Q : State m n) (r : Fin m) (j : Fin n) : List (Fin m) → ℕ
  | [] => 0
  | s :: rows => if h : r = s then mixedBudget Q r j rows else
      (if (Q.S r j).natAbs ∣ (Q.S s j).natAbs then 0 else
        budget (reduceRowsTrace Q r s h j)) + mixedBudget (reduceRows Q r s h j) r j rows

/-- Charge the pivot-width decrease once, and charge only genuinely
nondividing visits at the maximum incoming selected-column width. -/
theorem mixedBudget_credit (Q : State m n) (r : Fin m) (j : Fin n)
    (rows : List (Fin m)) (c : ℕ) (hc : ∀ i, (Q.S i j).natAbs < 2 ^ c) :
    mixedBudget Q r j rows + ((sweepRows Q r j rows).S r j).natAbs.size ≤
      (Q.S r j).natAbs.size + mixedVisits Q r j rows * (17 * c + 1) := by
  induction rows generalizing Q with
  | nil => simp [mixedBudget, mixedVisits, sweepRows]
  | cons s rows ih =>
    by_cases he : r = s
    · simpa [mixedBudget, mixedVisits, sweepRows, he] using ih Q hc
    simp only [mixedBudget, mixedVisits, sweepRows, dite_eq_right he]
    have ht := ih _ (reduceRows_column_lt Q r s he j c hc)
    by_cases hd : (Q.S r j).natAbs ∣ (Q.S s j).natAbs
    · simp only [ite_eq_left hd, zero_add]
      have hp := reduceRows_pivot_of_dvd Q r s he j (Int.natAbs_dvd_natAbs.mp hd) j
      rwa [hp] at ht
    · simp only [ite_eq_right hd, add_mul, one_mul]
      have hb := SmithMultiplierBudget.reduceRows_budget Q r s he j
      have hw := Nat.size_le.mpr (hc s)
      omega

/-- A nonzero pivot pays at most its original bit width times a linear
function of the incoming column width, independently of the row count. -/
theorem mixedBudget_le (Q : State m n) (r : Fin m) (j : Fin n)
    (rows : List (Fin m)) (c : ℕ) (hc : ∀ i, (Q.S i j).natAbs < 2 ^ c)
    (hp : Q.S r j ≠ 0) :
    mixedBudget Q r j rows ≤ (Q.S r j).natAbs.size * (17 * c + 2) := by
  have hb := mixedBudget_credit Q r j rows c hc
  have hv := mixedVisits_credit Q r j rows hp
  have hm := Nat.mul_le_mul_right (17 * c + 1)
    (show mixedVisits Q r j rows ≤ (Q.S r j).natAbs.size by omega)
  rw [show 17 * c + 2 = (17 * c + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

#print axioms mixedBudget_credit
#print axioms mixedBudget_le
#print axioms SmithMultiplierBudget.reduceRows_budget

end PhdThesisLean.SmithMinorFamily
