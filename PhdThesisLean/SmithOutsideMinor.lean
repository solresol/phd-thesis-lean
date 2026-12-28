import PhdThesisLean.SmithTwoByTwoBudget
import PhdThesisLean.SmithCrossMinorFamily

/-! # Transfer to a later target in a two-row Smith sweep -/

namespace PhdThesisLean.SmithOutsideMinor

open Matrix SmithTrace SmithReduction SmithPivot SmithPivotMinorTransport SmithSweep
  SmithSweepBounds SmithColumn SmithMinorFamily SmithTwoByTwoBudget

variable {m n : ℕ}

/-- Oriented minor of the two indicated rows and columns. -/
def pairMinor (Q : State m n) (r i : Fin m) (j l : Fin n) : ℤ :=
  Q.S r j * Q.S i l - Q.S i j * Q.S r l

private theorem as_rowMinor (Q : State m n) (r i : Fin m) (j l : Fin n) (t : Fin m) :
    rowMinor Q.S ![r,i] ![j,l] 0 t = pairMinor Q t i j l := by
  simp [rowMinor, pairMinor, Matrix.det_fin_two, Matrix.updateRow, Function.update,
    mul_comm]

/-- During a mixed visit the pivot minor against an untouched row obeys
the Euclidean coordinate estimate on the two incoming minors. -/
theorem mixed_pivot_minor (Q : State m n) (r s i : Fin m) (j l : Fin n)
    (hrs : r ≠ s) (hir : i ≠ r) (his : i ≠ s)
    (hp : Q.S r j ≠ 0) (hd : ¬ Q.S r j ∣ Q.S s j) :
    let R := reduceRows Q r s hrs j
    (R.S r j).natAbs * (pairMinor R r i j l).natAbs ≤
      (Q.S s j).natAbs * (pairMinor Q r i j l).natAbs +
      (Q.S r j).natAbs * (pairMinor Q s i j l).natAbs := by
  intro R
  have hb : Q.S s j ≠ 0 := fun h => hd (h ▸ dvd_zero _)
  let ops := gcdTrace (n := n) r s hrs (Q.S r j) (Q.S s j)
  have fixed (b : Fin 2) (h : b ≠ 0) : ![r,i] b ≠ r ∧ ![r,i] b ≠ s := by
    fin_cases b
    · exact (h rfl).elim
    · exact ⟨hir, his⟩
  have replay := gcdTrace_prefix_rowMinor Q r s hrs (Q.S r j) (Q.S s j) ops.length
    ![r,i] ![j,l] 0 fixed r
  change rowMinor (run Q (ops.take ops.length)).S _ _ _ _ =
    (run _ (ops.take ops.length)).S r _ at replay
  rw [List.take_length, as_rowMinor] at replay
  have bound := gcdTrace_pivot_scaled
    (initial (fun t (_ : Fin n) => rowMinor Q.S ![r,i] ![j,l] 0 t))
    r s hrs (Q.S r j) (Q.S s j) hp hb (![j,l] (0 : Fin 2))
  change Int.gcd _ _ * ((run _ ops).S r _).natAbs ≤ _ at bound
  rw [← replay] at bound
  simp only [initial, as_rowMinor] at bound
  rw [(reduceRows_correct Q r s hrs j).2.1]
  simpa only [R, reduceRows, ite_eq_right hd, pivot, ops] using bound

private theorem minor_unchanged (Q R : State m n) (s i : Fin m) (j l : Fin n)
    (hs : ∀ k, R.S s k = Q.S s k) (hi : ∀ k, R.S i k = Q.S i k) :
    pairMinor R s i j l = pairMinor Q s i j l := by simp [pairMinor, hs, hi]

/-- A prefix with parallel target rows accepts any positive multiplicative
weight covering the magnitudes of entries not divisible by its opening pivot.
In particular every opening-divisible target can receive weight one. -/
theorem sweep_parallel_minor_weighted (Q : State m n) (r i : Fin m) (j l : Fin n)
    (xs : List (Fin m)) (hnd : xs.Nodup) (hr : r ∉ xs) (hi : i ∉ xs) (hir : i ≠ r)
    (weight : Fin m → ℕ) (positive : ∀ s ∈ xs, 1 ≤ weight s)
    (covers : ∀ s ∈ xs, ¬ Q.S r j ∣ Q.S s j → (Q.S s j).natAbs ≤ weight s)
    (hp : Q.S r j ≠ 0) (hz : ∀ s ∈ xs, pairMinor Q s i j l = 0) :
    (pairMinor (sweepRows Q r j xs) r i j l).natAbs ≤
      (pairMinor Q r i j l).natAbs * (xs.map weight).prod := by
  induction xs generalizing Q with
  | nil => simp [sweepRows]
  | cons s xs ih =>
    have hrs : r ≠ s := fun e => hr (List.mem_cons.mpr (Or.inl e))
    have his : i ≠ s := fun e => hi (List.mem_cons.mpr (Or.inl e))
    obtain ⟨hs, hxs⟩ := List.nodup_cons.mp hnd
    let R := reduceRows Q r s hrs j
    have outside := (reduceRows_correct Q r s hrs j).2.2
    have fixed (t) (ht : t ∈ xs) (k) : R.S t k = Q.S t k :=
      outside t k (fun e => hr (List.mem_cons_of_mem s (e ▸ ht)))
        (fun e => hs (e ▸ ht))
    have nz : R.S r j ≠ 0 := by
      apply Int.natAbs_pos.mp
      rw [(reduceRows_correct Q r s hrs j).2.1]
      exact Int.gcd_pos_of_ne_zero_left _ hp
    have zero (t) (ht : t ∈ xs) : pairMinor R t i j l = 0 := by
      rw [minor_unchanged Q R t i j l (fixed t ht) (fun k => outside i k hir his)]
      exact hz t (List.mem_cons_of_mem s ht)
    have divides : R.S r j ∣ Q.S r j :=
      Int.natAbs_dvd_natAbs.mp (SmithIsolationCount.reduceRows_pivot_dvd Q r s hrs j)
    have tail := ih R hxs (fun h => hr (List.mem_cons_of_mem s h))
      (fun h => hi (List.mem_cons_of_mem s h))
      (fun t ht => positive t (List.mem_cons_of_mem s ht))
      (fun t ht hn => by
        rw [fixed t ht j] at hn ⊢
        exact covers t (List.mem_cons_of_mem s ht) (fun h => hn (dvd_trans divides h)))
      nz zero
    have visit : (pairMinor R r i j l).natAbs ≤
        (pairMinor Q r i j l).natAbs * weight s := by
      by_cases hd : Q.S r j ∣ Q.S s j
      · rw [minor_unchanged Q R r i j l (reduceRows_pivot_of_dvd Q r s hrs j hd)
            (fun k => outside i k hir his)]
        exact Nat.le_mul_of_pos_right _ (positive s List.mem_cons_self)
      · have h := mixed_pivot_minor Q r s i j l hrs hir his hp hd
        rw [hz s List.mem_cons_self, Int.natAbs_zero, mul_zero, add_zero] at h
        have le := (Nat.le_mul_of_pos_left (pairMinor R r i j l).natAbs
          (Int.natAbs_pos.mpr nz)).trans h
        exact le.trans ((Nat.mul_comm _ _).le.trans
          (Nat.mul_le_mul_left _ (covers s List.mem_cons_self hd)))
    rw [sweepRows, dite_eq_right hrs]
    simp only [List.map_cons, List.prod_cons, ← Nat.mul_assoc]
    exact tail.trans (Nat.mul_le_mul_right _ visit)

/-- Parallel targets amplify the outside minor only at visits where the
current pivot fails to divide the target. The exponent counts these visits
on the actual sweep, including when earlier reductions change the pivot. -/
theorem sweep_parallel_minor_mixedVisits (Q : State m n) (r i : Fin m) (j l : Fin n)
    (xs : List (Fin m)) (hnd : xs.Nodup) (hr : r ∉ xs) (hi : i ∉ xs) (hir : i ≠ r)
    (c : ℕ) (covers : ∀ s ∈ xs, ¬ Q.S r j ∣ Q.S s j → (Q.S s j).natAbs ≤ c)
    (hp : Q.S r j ≠ 0) (hz : ∀ s ∈ xs, pairMinor Q s i j l = 0) :
    (pairMinor (sweepRows Q r j xs) r i j l).natAbs ≤
      (pairMinor Q r i j l).natAbs * c ^ mixedVisits Q r j xs := by
  induction xs generalizing Q with
  | nil => simp [sweepRows, mixedVisits]
  | cons s xs ih =>
    have hrs : r ≠ s := fun e => hr (List.mem_cons.mpr (Or.inl e))
    have his : i ≠ s := fun e => hi (List.mem_cons.mpr (Or.inl e))
    obtain ⟨hs, hxs⟩ := List.nodup_cons.mp hnd
    let R := reduceRows Q r s hrs j
    have outside := (reduceRows_correct Q r s hrs j).2.2
    have fixed (t) (ht : t ∈ xs) (k) : R.S t k = Q.S t k :=
      outside t k (fun e => hr (List.mem_cons_of_mem s (e ▸ ht)))
        (fun e => hs (e ▸ ht))
    have nz : R.S r j ≠ 0 := by
      apply Int.natAbs_pos.mp
      rw [(reduceRows_correct Q r s hrs j).2.1]
      exact Int.gcd_pos_of_ne_zero_left _ hp
    have zero (t) (ht : t ∈ xs) : pairMinor R t i j l = 0 := by
      rw [minor_unchanged Q R t i j l (fixed t ht) (fun k => outside i k hir his)]
      exact hz t (List.mem_cons_of_mem s ht)
    have divides : R.S r j ∣ Q.S r j :=
      Int.natAbs_dvd_natAbs.mp (SmithIsolationCount.reduceRows_pivot_dvd Q r s hrs j)
    have tail := ih R hxs (fun h => hr (List.mem_cons_of_mem s h))
      (fun h => hi (List.mem_cons_of_mem s h))
      (fun t ht hn => by
        rw [fixed t ht j] at hn ⊢
        exact covers t (List.mem_cons_of_mem s ht) (fun h => hn (dvd_trans divides h)))
      nz zero
    rw [sweepRows, mixedVisits, dite_eq_right hrs, dite_eq_right hrs]
    by_cases hd : Q.S r j ∣ Q.S s j
    · have hd' := Int.natAbs_dvd_natAbs.mpr hd
      simp only [ite_eq_left hd', zero_add]
      rw [minor_unchanged Q R r i j l (reduceRows_pivot_of_dvd Q r s hrs j hd)
        (fun k => outside i k hir his)] at tail
      exact tail
    · have hd' : ¬ (Q.S r j).natAbs ∣ (Q.S s j).natAbs := fun h =>
        hd (Int.natAbs_dvd_natAbs.mp h)
      simp only [ite_eq_right hd', pow_add, pow_one, ← Nat.mul_assoc]
      have h := mixed_pivot_minor Q r s i j l hrs hir his hp hd
      rw [hz s List.mem_cons_self, Int.natAbs_zero, mul_zero, add_zero] at h
      have le := (Nat.le_mul_of_pos_left (pairMinor R r i j l).natAbs
        (Int.natAbs_pos.mpr nz)).trans h
      have visit := le.trans ((Nat.mul_comm _ _).le.trans
        (Nat.mul_le_mul_left _ (covers s List.mem_cons_self hd)))
      exact tail.trans (Nat.mul_le_mul_right _ visit)

#print axioms sweep_parallel_minor_mixedVisits

/-- Product of the individual incoming target magnitudes divided by the new
pivot magnitude, over the actual nondivisible visits of this sweep. -/
def mixedGain (Q : State m n) (r : Fin m) (j : Fin n) : List (Fin m) → ℕ
  | [] => 1
  | s :: xs => if h : r = s then mixedGain Q r j xs else
      let R := reduceRows Q r s h j
      (if Q.S r j ∣ Q.S s j then 1 else (Q.S s j).natAbs / (R.S r j).natAbs) *
        mixedGain R r j xs

/-- The new pivot divides the visited entry, so its magnitude can be
cancelled at each mixed visit before the bounds are multiplied. -/
theorem sweep_parallel_minor_gain (Q : State m n) (r i : Fin m) (j l : Fin n)
    (xs : List (Fin m)) (hnd : xs.Nodup) (hr : r ∉ xs) (hi : i ∉ xs) (hir : i ≠ r)
    (hp : Q.S r j ≠ 0) (hz : ∀ s ∈ xs, pairMinor Q s i j l = 0) :
    (pairMinor (sweepRows Q r j xs) r i j l).natAbs ≤
      (pairMinor Q r i j l).natAbs * mixedGain Q r j xs := by
  induction xs generalizing Q with
  | nil => simp [sweepRows, mixedGain]
  | cons s xs ih =>
    have hrs : r ≠ s := fun e => hr (List.mem_cons.mpr (Or.inl e))
    have his : i ≠ s := fun e => hi (List.mem_cons.mpr (Or.inl e))
    obtain ⟨hs, hxs⟩ := List.nodup_cons.mp hnd
    let R := reduceRows Q r s hrs j
    have outside := (reduceRows_correct Q r s hrs j).2.2
    have fixed (t) (ht : t ∈ xs) (k) : R.S t k = Q.S t k :=
      outside t k (fun e => hr (List.mem_cons_of_mem s (e ▸ ht)))
        (fun e => hs (e ▸ ht))
    have nz : R.S r j ≠ 0 := by
      apply Int.natAbs_pos.mp
      rw [(reduceRows_correct Q r s hrs j).2.1]
      exact Int.gcd_pos_of_ne_zero_left _ hp
    have zero (t) (ht : t ∈ xs) : pairMinor R t i j l = 0 := by
      rw [minor_unchanged Q R t i j l (fixed t ht) (fun k => outside i k hir his)]
      exact hz t (List.mem_cons_of_mem s ht)
    have tail := ih R hxs (fun h => hr (List.mem_cons_of_mem s h))
      (fun h => hi (List.mem_cons_of_mem s h))
      nz zero
    rw [sweepRows, mixedGain, dite_eq_right hrs, dite_eq_right hrs]
    by_cases hd : Q.S r j ∣ Q.S s j
    · simp only [if_pos hd, one_mul]
      rw [minor_unchanged Q R r i j l (reduceRows_pivot_of_dvd Q r s hrs j hd)
        (fun k => outside i k hir his)] at tail
      exact tail
    · simp only [if_neg hd, ← Nat.mul_assoc]
      let g := (R.S r j).natAbs
      have hg : g = Int.gcd (Q.S r j) (Q.S s j) := (reduceRows_correct Q r s hrs j).2.1
      have gd : g ∣ (Q.S s j).natAbs := hg ▸ Nat.gcd_dvd_right _ _
      have h := mixed_pivot_minor Q r s i j l hrs hir his hp hd
      rw [hz s List.mem_cons_self, Int.natAbs_zero, mul_zero, add_zero] at h
      have hgpos : 0 < g := Int.natAbs_pos.mpr nz
      have visit : (pairMinor R r i j l).natAbs ≤
          (pairMinor Q r i j l).natAbs * ((Q.S s j).natAbs / g) := by
        apply Nat.le_of_mul_le_mul_left (c := g) _ hgpos
        calc
          _ ≤ (Q.S s j).natAbs * (pairMinor Q r i j l).natAbs := h
          _ = _ := by rw [mul_left_comm, Nat.mul_div_cancel' gd, mul_comm]
      exact tail.trans (Nat.mul_le_mul_right _ visit)

#print axioms sweep_parallel_minor_gain


/-- With parallel target rows in the two selected coordinates, only the
old pivot's minor can contribute to the new pivot's minor. Each earlier
target contributes a factor bounded by its incoming selected magnitude (or one). -/
theorem sweep_parallel_minor (Q : State m n) (r i : Fin m) (j l : Fin n)
    (xs : List (Fin m)) (hnd : xs.Nodup) (hr : r ∉ xs) (hi : i ∉ xs) (hir : i ≠ r)
    (hp : Q.S r j ≠ 0) (hz : ∀ s ∈ xs, pairMinor Q s i j l = 0) :
    (pairMinor (sweepRows Q r j xs) r i j l).natAbs ≤
      (pairMinor Q r i j l).natAbs * (xs.map fun s => max 1 (Q.S s j).natAbs).prod := by
  apply sweep_parallel_minor_weighted Q r i j l xs hnd hr hi hir
    (fun s => max 1 (Q.S s j).natAbs)
  · exact fun _ _ => le_max_left _ _
  · exact fun _ _ _ => le_max_right _ _
  · exact hp
  · exact hz

/-- For a trailing column i of a cleared top row, this is the magnitude of the minor of columns 0 and i. -/
def scaledTail {n : ℕ} (Q : State 2 (n+1)) (i : Fin (n+1)) : ℕ :=
  (Q.S 0 0).natAbs * (Q.S 1 i).natAbs

/-- At a cleared trailing column the incoming scaled entry bounds the midpoint top magnitude. -/
theorem midpoint_top_le {n : ℕ} (Q : State 2 (n+1)) (t : Fin (n+1))
    (hp : Q.S 0 0 ≠ 0) (hz : Q.S 0 t = 0) :
    ((clearActiveColumn Q 0).S 0 t).natAbs ≤ scaledTail Q t := by
  let h : (0 : Fin 2) ≠ 1 := by decide
  change ((reduceRows Q 0 1 h 0).S 0 t).natAbs ≤ _
  by_cases hd : Q.S 0 0 ∣ Q.S 1 0
  · rw [reduceRows_pivot_of_dvd Q 0 1 h 0 hd t, hz]
    exact Nat.zero_le _
  · have hb : Q.S 1 0 ≠ 0 := fun e => hd (e ▸ dvd_zero _)
    have bound := gcdTrace_pivot_scaled Q 0 1 h _ _ hp hb t
    rw [hz, Int.natAbs_zero, Nat.mul_zero, Nat.zero_add] at bound
    exact (Nat.le_mul_of_pos_left _ (Int.gcd_pos_of_ne_zero_left _ hp)).trans
      (by simpa [reduceRows, hd, pivot, scaledTail] using bound)

/-- At a trailing target, the final pivot magnitude is at most the incoming
one. The final scaled entry is at most the minor immediately before this
visit, even when subsequent column visits change the pivot. -/
theorem cross_target_le_prefix {n : ℕ} (Q : State 2 (n+1)) (i : Fin (n+1))
    (xs ys : List (Fin (n+1))) (order : activeRows (n+1) 0 = xs ++ i :: ys)
    (hp : Q.S 0 0 ≠ 0) :
    let M := transposeState (clearActiveColumn Q 0)
    let P := sweepRows M 0 0 xs
    ((cross Q 0).S 0 0).natAbs ≤ (P.S 0 0).natAbs ∧
      scaledTail (cross Q 0) i ≤ (pairMinor P 0 i 0 1).natAbs := by
  intro M P
  have inActive : i ∈ activeRows (n+1) 0 := order ▸ (by simp)
  have hi : i ≠ 0 := by
    have h := (mem_activeRows i 0).mp inActive
    exact fun e => by simp [e] at h
  have nd : (xs ++ i :: ys).Nodup := order ▸ (List.nodup_finRange _).filter _
  have hiy := (List.nodup_cons.mp (List.nodup_append'.mp nd).2.1).1
  have alive : M.S 0 0 ≠ 0 := (clearActiveColumn_nonzero_le Q 0 (by decide) (by omega) hp).1
  let R := reduceRows P 0 i hi.symm 0
  have numerator := (SmithPivotMinors.reduceRows_target_numerators P 0 i hi.symm 0 1 0).1
  change R.S 0 0 * R.S i 1 = pairMinor P 0 i 0 1 at numerator
  have pn := (sweepRows_nonzero_le M 0 0 xs alive).1
  have rn : R.S 0 0 ≠ 0 := by
    apply Int.natAbs_pos.mp
    rw [(reduceRows_correct P 0 i hi.symm 0).2.1]
    exact Int.gcd_pos_of_ne_zero_left _ pn
  have tail := sweepRows_nonzero_le R 0 0 ys rn
  have finalState : cross Q 0 = transposeState (sweepRows R 0 0 ys) := by
    change transposeState (clearActiveColumn M 0) = _
    rw [clearActiveColumn, dite_eq_left (by omega), dite_eq_left (by decide)]
    change transposeState (sweepRows M 0 0 (activeRows (n+1) 0)) = _
    rw [order, sweepRows_append, sweepRows, dite_eq_right hi.symm]
  refine ⟨?_, ?_⟩
  · rw [finalState]
    exact tail.2.trans ((reduceRows_correct P 0 i hi.symm 0).2.1 ▸ Int.gcd_le_natAbs_left _ pn)
  rw [finalState]
  change ((sweepRows R 0 0 ys).S 0 0).natAbs * ((sweepRows R 0 0 ys).S i 1).natAbs ≤ _
  rw [sweepRows_outside R 0 0 ys i hi hiy 1]
  apply (Nat.mul_le_mul_right _ tail.2).trans
  rw [← Int.natAbs_mul, numerator]

/-- Opening-divisible midpoint entries contribute a factor of one to the
transfer into a later column, even if the pivot changes before their visit. -/
theorem cross_scaledTail_midpoint {n : ℕ} (Q : State 2 (n+1)) (i : Fin (n+1))
    (xs ys : List (Fin (n+1))) (order : activeRows (n+1) 0 = xs ++ i :: ys)
    (hp : Q.S 0 0 ≠ 0) (clear : ∀ t ≠ 0, Q.S 0 t = 0) :
    let M := clearActiveColumn Q 0
    scaledTail (cross Q 0) i ≤ scaledTail Q i *
      (xs.map fun t => if M.S 0 0 ∣ M.S 0 t then 1 else (M.S 0 t).natAbs).prod := by
  dsimp only
  let M := transposeState (clearActiveColumn Q 0)
  have hactive (t : Fin (n+1)) (ht : t ∈ xs ++ i :: ys) : t ≠ 0 := by
    rw [← order, mem_activeRows] at ht
    exact fun e => by simp [e] at ht
  have hi := hactive i (by simp)
  have alive := (clearActiveColumn_nonzero_le Q 0 (by decide) (by omega) hp).1
  change M.S 0 0 ≠ 0 at alive
  have nd : (xs ++ i :: ys).Nodup := order ▸ (List.nodup_finRange _).filter _
  obtain ⟨nx, _, disj⟩ := List.nodup_append'.mp nd
  have hix : i ∉ xs := fun h => disj h (by simp)
  have allfixed (t : Fin (n+1)) (ht : t ∈ xs) := hactive t (by simp [ht])
  have minor (u v : Fin (n+1)) : pairMinor M u v 0 1 =
      Q.S 0 u * Q.S 1 v - Q.S 0 v * Q.S 1 u := twoRow_column_minor Q u v
  have bound := sweep_parallel_minor_weighted M 0 i 0 1 xs nx
    (fun h => allfixed 0 h rfl) hix hi
    (fun t => if M.S 0 0 ∣ M.S t 0 then 1 else (M.S t 0).natAbs)
    (fun t _ => by
      split_ifs with h
      · exact le_rfl
      · exact Int.natAbs_pos.mpr (fun e => h (e ▸ dvd_zero _)))
    (fun t _ h => by simp [h]) alive (fun t ht => by
      rw [minor, clear t (allfixed t ht), clear i hi, zero_mul, zero_mul, sub_zero])
  rw [minor, clear i hi, zero_mul, sub_zero, Int.natAbs_mul] at bound
  exact (cross_target_le_prefix Q i xs ys order hp).2.trans bound

/-- A completed cleared pass charges a common magnitude cap only at prefix
visits that are nondivisible when reached. The visit count is the one in
`mixedVisits_credit`, so its exponent also spends pivot width. -/
theorem cross_scaledTail_mixedVisits {n : ℕ} (Q : State 2 (n+1)) (i : Fin (n+1))
    (xs ys : List (Fin (n+1))) (order : activeRows (n+1) 0 = xs ++ i :: ys)
    (hp : Q.S 0 0 ≠ 0) (clear : ∀ t ≠ 0, Q.S 0 t = 0)
    (c : ℕ) (covers : ∀ t ∈ xs, ¬ (clearActiveColumn Q 0).S 0 0 ∣
      (clearActiveColumn Q 0).S 0 t → ((clearActiveColumn Q 0).S 0 t).natAbs ≤ c) :
    scaledTail (cross Q 0) i ≤ scaledTail Q i *
      c ^ mixedVisits (transposeState (clearActiveColumn Q 0)) 0 0 xs := by
  let M := transposeState (clearActiveColumn Q 0)
  have hactive (t : Fin (n+1)) (ht : t ∈ xs ++ i :: ys) : t ≠ 0 := by
    rw [← order, mem_activeRows] at ht
    exact fun e => by simp [e] at ht
  have hi := hactive i (by simp)
  have alive := (clearActiveColumn_nonzero_le Q 0 (by decide) (by omega) hp).1
  change M.S 0 0 ≠ 0 at alive
  have nd : (xs ++ i :: ys).Nodup := order ▸ (List.nodup_finRange _).filter _
  obtain ⟨nx, _, disj⟩ := List.nodup_append'.mp nd
  have hix : i ∉ xs := fun h => disj h (by simp)
  have allfixed (t : Fin (n+1)) (ht : t ∈ xs) := hactive t (by simp [ht])
  have minor (u v : Fin (n+1)) : pairMinor M u v 0 1 =
      Q.S 0 u * Q.S 1 v - Q.S 0 v * Q.S 1 u := twoRow_column_minor Q u v
  have bound := sweep_parallel_minor_mixedVisits M 0 i 0 1 xs nx
    (fun h => allfixed 0 h rfl) hix hi
    c covers alive (fun t ht => by
      rw [minor, clear t (allfixed t ht), clear i hi, zero_mul, zero_mul, sub_zero])
  rw [minor, clear i hi, zero_mul, sub_zero, Int.natAbs_mul] at bound
  exact (cross_target_le_prefix Q i xs ys order hp).2.trans bound

#print axioms cross_scaledTail_mixedVisits

theorem cross_scaledTail_gain {n : ℕ} (Q : State 2 (n+1)) (i : Fin (n+1))
    (xs ys : List (Fin (n+1))) (order : activeRows (n+1) 0 = xs ++ i :: ys)
    (hp : Q.S 0 0 ≠ 0) (clear : ∀ t ≠ 0, Q.S 0 t = 0)
    :
    scaledTail (cross Q 0) i ≤ scaledTail Q i *
      mixedGain (transposeState (clearActiveColumn Q 0)) 0 0 xs := by
  let M := transposeState (clearActiveColumn Q 0)
  have hactive (t : Fin (n+1)) (ht : t ∈ xs ++ i :: ys) : t ≠ 0 := by
    rw [← order, mem_activeRows] at ht
    exact fun e => by simp [e] at ht
  have hi := hactive i (by simp)
  have alive := (clearActiveColumn_nonzero_le Q 0 (by decide) (by omega) hp).1
  change M.S 0 0 ≠ 0 at alive
  have nd : (xs ++ i :: ys).Nodup := order ▸ (List.nodup_finRange _).filter _
  obtain ⟨nx, _, disj⟩ := List.nodup_append'.mp nd
  have hix : i ∉ xs := fun h => disj h (by simp)
  have allfixed (t : Fin (n+1)) (ht : t ∈ xs) := hactive t (by simp [ht])
  have minor (u v : Fin (n+1)) : pairMinor M u v 0 1 =
      Q.S 0 u * Q.S 1 v - Q.S 0 v * Q.S 1 u := twoRow_column_minor Q u v
  have bound := sweep_parallel_minor_gain M 0 i 0 1 xs nx
    (fun h => allfixed 0 h rfl) hix hi
    alive (fun t ht => by
      rw [minor, clear t (allfixed t ht), clear i hi, zero_mul, zero_mul, sub_zero])
  rw [minor, clear i hi, zero_mul, sub_zero, Int.natAbs_mul] at bound
  exact (cross_target_le_prefix Q i xs ys order hp).2.trans bound

#print axioms cross_scaledTail_gain

/-- At a nonzero two-row pass starting with the top row clear, the scaled
bottom entry at the target grows by at most the product of the earlier
scaled bottom entries, replacing zero factors by one. All fields on the right precede
both sweeps. Later columns, the lower pivot coordinate and temporary
Euclidean coefficients do not enter the bound. -/
theorem cross_scaledTail {n : ℕ} (Q : State 2 (n+1)) (i : Fin (n+1))
    (xs ys : List (Fin (n+1))) (order : activeRows (n+1) 0 = xs ++ i :: ys)
    (hp : Q.S 0 0 ≠ 0) (clear : ∀ t ≠ 0, Q.S 0 t = 0) :
    scaledTail (cross Q 0) i ≤ scaledTail Q i * (xs.map fun t => max 1 (scaledTail Q t)).prod := by
  apply (cross_scaledTail_midpoint Q i xs ys order hp clear).trans
  apply Nat.mul_le_mul_left
  apply List.prod_le_prod
  intro t ht
  have active : t ∈ activeRows (n+1) 0 := order ▸ (by simp [ht])
  have hn : t ≠ 0 := fun e => by simp [e, mem_activeRows] at active
  split_ifs
  · exact le_max_left _ _
  · exact (midpoint_top_le Q t hp (clear t hn)).trans (le_max_right _ _)

open SmithIsolation SmithIsolationCount SmithEncoding SmithCrossMinorFamily
  SmithTraceCount SmithMultiplierBudget

/-- Every completed pair clears the top trailing entries. -/
theorem cross_top_clear {n : ℕ} (Q : State 2 (n+1)) (i : Fin (n+1)) (hi : i ≠ 0) :
    (cross Q 0).S 0 i = 0 :=
  clearActiveRow_clears (clearActiveColumn Q 0) 0 (by decide) (by omega) i
    (Nat.pos_of_ne_zero (fun h => hi (Fin.ext h)))

/-- Through arbitrarily many complete pairs, the first trailing minor keeps
its initial allowance. Its width is charged at most once per pair to the
second trailing minor, irrespective of how many more columns are visited. -/
theorem crosses_two_tail {n : ℕ} (Q : State 2 (n+1)) (a b : Fin (n+1))
    (rest : List (Fin (n+1))) (order : activeRows (n+1) 0 = a :: b :: rest)
    (t w d : ℕ) (hp : Q.S 0 0 ≠ 0) (clear : ∀ i ≠ 0, Q.S 0 i = 0)
    (ha : scaledTail Q a < 2^w) (hb : scaledTail Q b < 2^d) :
    let T := crosses Q 0 t
    T.S 0 0 ≠ 0 ∧ scaledTail T a < 2^w ∧ scaledTail T b < 2^(d+t*w) := by
  induction t generalizing Q d with
  | zero => simpa [crosses] using And.intro hp (And.intro ha hb)
  | succ t ih =>
    have first := cross_scaledTail Q a [] (b :: rest) order hp clear
    have second := cross_scaledTail Q b [a] rest order hp clear
    simp only [List.map_nil, List.prod_nil, Nat.mul_one] at first
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one] at second
    have hb' : scaledTail (cross Q 0) b < 2^(d+w) := by
      rw [pow_add]
      exact second.trans_lt (Nat.mul_lt_mul_of_lt_of_le hb
        (max_le (Nat.one_le_two_pow) ha.le) (by positivity))
    have step := ih (cross Q 0) (d+w) (cross_nonzero_le Q 0 (by decide) (by omega) hp).1
      (cross_top_clear Q) (first.trans_lt ha) hb'
    simpa only [crosses, Nat.succ_mul, Nat.add_assoc, Nat.add_comm w (t*w)] using step

/-- The third trailing minor has a quadratic width allowance in the number
of complete passes, independent of all later columns. -/
theorem crosses_three_tail {n : ℕ} (Q : State 2 (n+1)) (a b c : Fin (n+1))
    (rest : List (Fin (n+1))) (order : activeRows (n+1) 0 = a :: b :: c :: rest)
    (t w d e : ℕ) (hp : Q.S 0 0 ≠ 0) (clear : ∀ i ≠ 0, Q.S 0 i = 0)
    (ha : scaledTail Q a < 2^w) (hb : scaledTail Q b < 2^d)
    (hc : scaledTail Q c < 2^e) :
    scaledTail (crosses Q 0 t) c < 2^(e + t*(w+d) + t*t*w) := by
  induction t generalizing Q d e with
  | zero => simpa [crosses] using hc
  | succ t ih =>
    have first := cross_scaledTail Q a [] (b :: c :: rest) order hp clear
    have second := cross_scaledTail Q b [a] (c :: rest) order hp clear
    have third := cross_scaledTail Q c [a,b] rest order hp clear
    simp only [List.map_nil, List.map_cons, List.prod_nil, List.prod_cons, Nat.mul_one]
      at first second third
    have aw : max 1 (scaledTail Q a) ≤ 2^w := max_le Nat.one_le_two_pow ha.le
    have bd : max 1 (scaledTail Q b) ≤ 2^d := max_le Nat.one_le_two_pow hb.le
    have h₂ : scaledTail (cross Q 0) b < 2^(d+w) := by
      rw [pow_add]
      exact second.trans_lt (Nat.mul_lt_mul_of_lt_of_le hb aw (by positivity))
    have h₃ : scaledTail (cross Q 0) c < 2^(e+(w+d)) := by
      rw [pow_add, pow_add]
      exact third.trans_lt (Nat.mul_lt_mul_of_lt_of_le hc (Nat.mul_le_mul aw bd)
        (by positivity))
    have step := ih (cross Q 0) (d+w) (e+(w+d))
      (cross_nonzero_le Q 0 (by decide) (by omega) hp).1
      (cross_top_clear Q) (first.trans_lt ha) h₂ h₃
    apply step.trans_le
    apply Nat.pow_le_pow_right (by decide)
    nlinarith

#print axioms crosses_three_tail

/-- The existing dense bit bound for all minors during the seeding pair. -/
def seedWidth (s : ℕ) := 81*s^3 + 20*s^2 + 9*s + 1

/-- After the first pair, each trailing minor of a two-row input satisfies
the cubic dense-input bound, including when the resulting pivot is zero. -/
theorem dense_seed_scaledTail {n : ℕ} (entries : List ℤ)
    (count : entries.length = 2*(n+1)) (i : Fin (n+1)) (hi : i ≠ 0) :
    let A : Dense := ⟨2, n+1, entries, count⟩
    let B := cross (initial A.toMatrix) 0
    (scaledTail B i).size ≤ seedWidth (encode A).length := by
  intro A B
  let Q := initial A.toMatrix
  have replay : run Q ((crossTrace Q 0).take (crossTrace Q 0).length) = B := by
    rw [List.take_length, crossTrace_run]
  have h := dense_crossTrace_prefix_minor_bits A 0 (crossTrace Q 0).length
    (id : Fin 2 → Fin 2) ![0,i]
  change (((run Q _).S.submatrix id ![0,i]).det).natAbs.size ≤ _ at h
  rw [replay, Matrix.det_fin_two] at h
  have zero : B.S 0 i = 0 := cross_top_clear Q i hi
  simpa [scaledTail, zero, Int.natAbs_mul, seedWidth] using h

/-- All passes of the first isolator, on a dense two-row input with at least
three columns. The first two trailing fields have cubic and quartic bounds
in the original wire length, including when the seeding pivot is zero. -/
theorem dense_isolate_two_tail {n : ℕ} (entries : List ℤ)
    (count : entries.length = 2*(n+3)) :
    let A : Dense := ⟨2, n+3, entries, count⟩
    let T := isolate (initial A.toMatrix) 0
    let s := (encode A).length
    (T.S 1 ⟨1, by dsimp [A]; omega⟩).natAbs.size ≤ seedWidth s ∧
      (T.S 1 ⟨2, by dsimp [A]; omega⟩).natAbs.size ≤ (s+1)*seedWidth s := by
  intro A T s
  let Q := initial A.toMatrix
  let B := cross Q 0
  let a : Fin (n+3) := ⟨1, by omega⟩
  let b : Fin (n+3) := ⟨2, by omega⟩
  let w := seedWidth s
  change (T.S 1 a).natAbs.size ≤ w ∧ (T.S 1 b).natAbs.size ≤ (s+1)*w
  have replay : run Q ((crossTrace Q 0).take (crossTrace Q 0).length) = B := by
    rw [List.take_length, crossTrace_run]
  have field (i : Fin (n+3)) : (B.S 1 i).natAbs.size ≤ w := by
    apply Nat.size_le.mpr
    rw [← replay]
    exact dense_crossTrace_prefixWidth A 0 _ 1 i
  have seed (i : Fin (n+3)) (hi : i ≠ 0) : scaledTail B i < 2^w :=
    Nat.size_le.mp (dense_seed_scaledTail entries count i hi)
  have wle : w ≤ (s+1)*w := Nat.le_mul_of_pos_left _ (by omega)
  by_cases hz : B.S 0 0 = 0
  · have eqn : T = B := by
      change isolate Q 0 = B
      rw [isolate, dite_eq_left (by decide : 0 < 2), dite_eq_left (by omega : 0 < n+3)]
      exact dite_eq_left hz
    rw [eqn]
    exact ⟨field a, (field b).trans wle⟩
  · let t := nonzeroPasses B 0 (by decide : 0 < 2) (by omega : 0 < n+3) hz
    have ht : t ≤ s := (nonzeroPasses_le_size B 0 _ _ hz).trans
      (crossDense_pivot_size_le_input_length A 0 (by decide : 0 < 2) (by omega : 0 < n+3))
    have eqn : crosses B 0 t = T := by
      change _ = isolate Q 0
      rw [isolate, dite_eq_left (by decide : 0 < 2), dite_eq_left (by omega : 0 < n+3)]
      exact (nonzeroPasses_replay B 0 _ _ hz).trans (dite_eq_right hz).symm
    let rest := (List.finRange n).map fun u => u.succ.succ.succ
    have order : activeRows (n+3) 0 = a :: b :: rest := by
      have enum (k : ℕ) : activeRows (k+1) 0 = (List.finRange k).map Fin.succ := by
        simp [activeRows, List.finRange_succ, List.filter_map, Function.comp_def]
      rw [enum]
      simp [List.finRange_succ, List.map_map, Function.comp_def, a, b, rest]
      exact Fin.ext (Nat.mod_eq_of_lt (by omega : 2 < n+3))
    have h := crosses_two_tail B a b rest order t w w hz (cross_top_clear Q)
      (seed a (fun e => by have := congrArg Fin.val e; simp [a] at this))
      (seed b (fun e => by have := congrArg Fin.val e; simp [b] at this))
    dsimp only at h
    rw [eqn] at h
    obtain ⟨pos, first, second⟩ := h
    have le (i : Fin (n+3)) : (T.S 1 i).natAbs ≤ scaledTail T i :=
      Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr pos)
    have exponent : w + t*w ≤ (s+1)*w := by
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.mul_le_mul_right w ht
      omega
    exact ⟨Nat.size_le.mpr ((le a).trans_lt first),
      (Nat.size_le.mpr ((le b).trans_lt second)).trans exponent⟩

/-- The complete second-stage multiplier charge for every signed 2×3 dense
input, including both passes when the second pivot seeds nonzero. -/
theorem twoByThree_second_isolate_budget (A : Dense) (hr : A.rows = 2) (hc : A.cols = 3) :
    let s := (encode A).length
    budget (isolateTrace (isolate (initial A.toMatrix) 0) 1) ≤
      seedWidth s + 17*((s+1)*seedWidth s) + 2 := by
  obtain ⟨m,n,entries,count⟩ := A
  change m = 2 at hr
  change n = 3 at hc
  subst m
  subst n
  let A : Dense := ⟨2, 3, entries, count⟩
  let T := isolate (initial A.toMatrix) 0
  let s := (encode A).length
  have fields := dense_isolate_two_tail (n := 0) entries count
  change (T.S 1 1).natAbs.size ≤ seedWidth s ∧
    (T.S 1 2).natAbs.size ≤ (s+1)*seedWidth s at fields
  have charge := twoRow_last_isolate_budget (n := 1) T
  change budget (isolateTrace T 1) ≤ (T.S 1 1).natAbs.size +
    (17*(T.S 1 2).natAbs.size+1+0) + 1 at charge
  change budget (isolateTrace T 1) ≤ seedWidth s + 17*((s+1)*seedWidth s) + 2
  omega

/-- Original-wire multiplier charge for the second isolator on signed 2×4
inputs, including its pass over cleared zeros. -/
theorem twoByFour_second_isolate_budget (entries : List ℤ) (count : entries.length = 8) :
    let A : Dense := ⟨2, 4, entries, count⟩
    let T := isolate (initial A.toMatrix) 0
    let s := (encode A).length
    let w := seedWidth s
    budget (isolateTrace T 1) ≤ w + 17*((s+1)*w) + 17*((s+1)^2*w) + 4 := by
  intro A T s w
  let Q := initial A.toMatrix
  let B := cross Q 0
  have fields := dense_isolate_two_tail (n := 1) entries count
  change (T.S 1 1).natAbs.size ≤ w ∧ (T.S 1 2).natAbs.size ≤ (s+1)*w at fields
  have third : (T.S 1 3).natAbs.size ≤ (s+1)^2*w := by
    by_cases hz : B.S 0 0 = 0
    · have eqn : T = B := by
        change isolate Q 0 = B
        rw [isolate, dite_eq_left (by decide : 0 < 2), dite_eq_left (by decide : 0 < 4)]
        exact dite_eq_left hz
      rw [eqn]
      have width := dense_crossTrace_prefixWidth A 0 (crossTrace Q 0).length 1 3
      change ((run Q ((crossTrace Q 0).take (crossTrace Q 0).length)).S 1 3).natAbs < 2^w at width
      rw [List.take_length, crossTrace_run] at width
      exact (Nat.size_le.mpr width).trans (Nat.le_mul_of_pos_left _ (by positivity))
    · let t := nonzeroPasses B 0 (by decide : 0 < 2) (by decide : 0 < 4) hz
      have ht : t ≤ s := (nonzeroPasses_le_size B 0 _ _ hz).trans
        (crossDense_pivot_size_le_input_length A 0 (by decide : 0 < 2) (by decide : 0 < 4))
      have eqn : crosses B 0 t = T := by
        change _ = isolate Q 0
        rw [isolate, dite_eq_left (by decide : 0 < 2), dite_eq_left (by decide : 0 < 4)]
        exact (nonzeroPasses_replay B 0 _ _ hz).trans (dite_eq_right hz).symm
      have seed (i : Fin 4) (hi : i ≠ 0) : scaledTail B i < 2^w :=
        Nat.size_le.mp (dense_seed_scaledTail (n := 3) entries count i hi)
      have cap := crosses_three_tail B 1 2 3 [] (by decide) t w w w hz (cross_top_clear Q)
        (seed 1 (by decide)) (seed 2 (by decide)) (seed 3 (by decide))
      have pos := (crosses_two_tail B 1 2 [3] (by decide) t w w hz (cross_top_clear Q)
        (seed 1 (by decide)) (seed 2 (by decide))).1
      rw [eqn] at cap pos
      have le : (T.S 1 3).natAbs ≤ scaledTail T 3 :=
        Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr pos)
      apply (Nat.size_le.mpr (le.trans_lt cap)).trans
      calc
        w + t*(w+w) + t*t*w = (t+1)^2*w := by ring
        _ ≤ _ := by gcongr
  have charge := twoRow_last_isolate_budget (n := 2) T
  change budget (isolateTrace T 1) ≤ (T.S 1 1).natAbs.size +
    ((17*(T.S 1 2).natAbs.size+1) + ((17*(T.S 1 3).natAbs.size+1) + 0)) + 2 at charge
  omega

#print axioms twoByFour_second_isolate_budget

/-- One column visit with a live pivot. Exact division retains the pivot
coordinate, including when the target is zero. -/
private theorem visit_lower (Q : State m n) (r i : Fin m) (h : r ≠ i)
    (j l : Fin n) (hp : Q.S r j ≠ 0) :
    ((reduceRows Q r i h j).S r l).natAbs ≤
      max 1 (Q.S i j).natAbs * (Q.S r l).natAbs + (Q.S r j).natAbs * (Q.S i l).natAbs := by
  by_cases hd : Q.S r j ∣ Q.S i j
  · rw [reduceRows_pivot_of_dvd Q r i h j hd l]
    exact (Nat.le_mul_of_pos_left _ (show 0 < max 1 (Q.S i j).natAbs by omega)).trans (Nat.le_add_right _ _)
  · have hb : Q.S i j ≠ 0 := fun e => hd (e ▸ dvd_zero _)
    have hu := gcdTrace_pivot_scaled Q r i h _ _ hp hb l
    have raw := (Nat.le_mul_of_pos_left _ (Int.gcd_pos_of_ne_zero_left (Q.S i j) hp)).trans hu
    simpa [reduceRows, hd, pivot] using raw.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_max_right 1 _)) _)

/-- Lower pivot coordinate after the two column visits of a mixed 2×3 pass.
Both determinant magnitudes are taken before the pass. -/
theorem twoByThree_cross_lower (Q : State 2 3) (hp : Q.S 0 0 ≠ 0)
    (clear : ∀ t ≠ 0, Q.S 0 t = 0) :
    ((cross Q 0).S 1 0).natAbs ≤
      max 1 (scaledTail Q 2) * scaledTail Q 1 + scaledTail Q 2 := by
  let M := transposeState (clearActiveColumn Q 0)
  let R := reduceRows M 0 1 (by decide) 0
  have alive : M.S 0 0 ≠ 0 := (clearActiveColumn_nonzero_le Q 0 (by decide) (by decide) hp).1
  have zero : M.S 0 1 = 0 := clearActiveColumn_clears Q 0 (by decide) (by decide) 1 (by decide)
  have prod (i : Fin 3) (hi : i ≠ 0) :
      (M.S 0 0).natAbs * (M.S i 1).natAbs = scaledTail Q i := by
    have eqn := twoRow_column_numerator Q i
    rw [clear i hi, zero_mul, sub_zero] at eqn
    exact (Int.natAbs_mul _ _).symm.trans ((congrArg Int.natAbs eqn).trans (Int.natAbs_mul _ _))
  have first := visit_lower M 0 1 (by decide) 0 1 alive
  rw [zero, Int.natAbs_zero, Nat.mul_zero, Nat.zero_add, prod 1 (by decide)] at first
  have gcd := (reduceRows_correct M 0 1 (by decide) 0).2.1
  change (R.S 0 0).natAbs = _ at gcd
  have live : R.S 0 0 ≠ 0 := Int.natAbs_pos.mp (gcd ▸ Int.gcd_pos_of_ne_zero_left _ alive)
  have small : (R.S 0 0).natAbs ≤ (M.S 0 0).natAbs := gcd ▸ Int.gcd_le_natAbs_left _ alive
  have fixed := (reduceRows_correct M 0 1 (by decide) 0).2.2
  have second := visit_lower R 0 2 (by decide) 0 1 live
  change ((reduceRows R 0 2 (by decide) 0).S 0 1).natAbs ≤ _
  rw [show R.S 2 0 = M.S 2 0 from fixed 2 0 (by decide) (by decide),
      show R.S 2 1 = M.S 2 1 from fixed 2 1 (by decide) (by decide)] at second
  apply second.trans
  apply Nat.add_le_add
  · exact Nat.mul_le_mul (max_le_max_left 1 (midpoint_top_le Q 2 hp (clear 2 (by decide)))) first
  · exact (Nat.mul_le_mul_right _ small).trans_eq (prod 2 (by decide))

/-- Lower pivot coordinate after the three column visits of a 2×4 pass.
All determinant magnitudes are taken before the pass. -/
theorem twoByFour_cross_lower (Q : State 2 4) (hp : Q.S 0 0 ≠ 0)
    (clear : ∀ t ≠ 0, Q.S 0 t = 0) :
    ((cross Q 0).S 1 0).natAbs ≤
      max 1 (scaledTail Q 3) * (max 1 (scaledTail Q 2) * scaledTail Q 1 + scaledTail Q 2) +
        scaledTail Q 3 := by
  let M := transposeState (clearActiveColumn Q 0)
  let R := reduceRows M 0 1 (by decide) 0
  have alive : M.S 0 0 ≠ 0 := (clearActiveColumn_nonzero_le Q 0 (by decide) (by decide) hp).1
  have zero : M.S 0 1 = 0 := clearActiveColumn_clears Q 0 (by decide) (by decide) 1 (by decide)
  have prod (i : Fin 4) (hi : i ≠ 0) :
      (M.S 0 0).natAbs * (M.S i 1).natAbs = scaledTail Q i := by
    have eqn := twoRow_column_numerator Q i
    rw [clear i hi, zero_mul, sub_zero] at eqn
    exact (Int.natAbs_mul _ _).symm.trans ((congrArg Int.natAbs eqn).trans (Int.natAbs_mul _ _))
  have first := visit_lower M 0 1 (by decide) 0 1 alive
  rw [zero, Int.natAbs_zero, Nat.mul_zero, Nat.zero_add, prod 1 (by decide)] at first
  have gcd := (reduceRows_correct M 0 1 (by decide) 0).2.1
  change (R.S 0 0).natAbs = _ at gcd
  have live : R.S 0 0 ≠ 0 := Int.natAbs_pos.mp (gcd ▸ Int.gcd_pos_of_ne_zero_left _ alive)
  have small : (R.S 0 0).natAbs ≤ (M.S 0 0).natAbs := gcd ▸ Int.gcd_le_natAbs_left _ alive
  have fixed := (reduceRows_correct M 0 1 (by decide) 0).2.2
  have second := visit_lower R 0 2 (by decide) 0 1 live
  let T := reduceRows R 0 2 (by decide) 0
  rw [show R.S 2 0 = M.S 2 0 from fixed 2 0 (by decide) (by decide),
      show R.S 2 1 = M.S 2 1 from fixed 2 1 (by decide) (by decide)] at second
  have mid : (T.S 0 1).natAbs ≤ max 1 (scaledTail Q 2) * scaledTail Q 1 + scaledTail Q 2 :=
    second.trans (Nat.add_le_add
      (Nat.mul_le_mul (max_le_max_left 1 (midpoint_top_le Q 2 hp (clear 2 (by decide)))) first)
      ((Nat.mul_le_mul_right _ small).trans_eq (prod 2 (by decide))))
  have step := reduceRows_correct R 0 2 (by decide) 0
  have gcdT : (T.S 0 0).natAbs = _ := step.2.1
  have liveT : T.S 0 0 ≠ 0 := Int.natAbs_pos.mp (gcdT ▸ Int.gcd_pos_of_ne_zero_left _ live)
  have smallT : (T.S 0 0).natAbs ≤ (M.S 0 0).natAbs :=
    (gcdT ▸ Int.gcd_le_natAbs_left _ live).trans small
  have untouched (j : Fin 2) : T.S 3 j = M.S 3 j :=
    (step.2.2 3 j (by decide) (by decide)).trans (fixed 3 j (by decide) (by decide))
  have third := visit_lower T 0 3 (by decide) 0 1 liveT
  rw [untouched 0, untouched 1] at third
  change ((reduceRows T 0 3 (by decide) 0).S 0 1).natAbs ≤ _
  exact third.trans (Nat.add_le_add
    (Nat.mul_le_mul (max_le_max_left 1 (midpoint_top_le Q 3 hp (clear 3 (by decide)))) mid)
    ((Nat.mul_le_mul_right _ smallT).trans_eq (prod 3 (by decide))))

#print axioms twoByFour_cross_lower

/-- Total signed multiplier charge along a cleared 2×4 pass horizon.
The common width allowance pays for the lower pivot and three midpoint visits. -/
theorem twoByFour_cleared_passes_budget (Q : State 2 4) (t w d e K : ℕ)
    (hp : Q.S 0 0 ≠ 0) (clear : ∀ i ≠ 0, Q.S 0 i = 0)
    (ha : scaledTail Q 1 < 2^w) (hb : scaledTail Q 2 < 2^d)
    (hc : scaledTail Q 3 < 2^e) (lower : (Q.S 1 0).natAbs.size ≤ K)
    (room : e+(t+1)*(w+d)+(t+1)^2*w+2 ≤ K) :
    budget (crossesTrace Q 0 t) + ((crosses Q 0 t).S 0 0).natAbs.size ≤
      (Q.S 0 0).natAbs.size + t*(68*K+4) := by
  apply (crosses_budget_credit Q 0 (by decide) (by decide) t).trans
  apply Nat.add_le_add_left
  induction t generalizing Q d e with
  | zero => simp [exposedCharge]
  | succ t ih =>
    have order : activeRows 4 0 = [1,2,3] := by decide
    have a := cross_scaledTail Q 1 [] [2,3] order hp clear
    have b := cross_scaledTail Q 2 [1] [3] order hp clear
    have c := cross_scaledTail Q 3 [1,2] [] order hp clear
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one] at a b c
    have aw : max 1 (scaledTail Q 1) ≤ 2^w := max_le Nat.one_le_two_pow ha.le
    have bd : max 1 (scaledTail Q 2) ≤ 2^d := max_le Nat.one_le_two_pow hb.le
    have ce : max 1 (scaledTail Q 3) ≤ 2^e := max_le Nat.one_le_two_pow hc.le
    have b' : scaledTail (cross Q 0) 2 < 2^(d+w) := by
      rw [pow_add]
      exact b.trans_lt (Nat.mul_lt_mul_of_lt_of_le hb aw (by positivity))
    have c' : scaledTail (cross Q 0) 3 < 2^(e+(w+d)) := by
      rw [pow_add, pow_add]
      exact c.trans_lt (Nat.mul_lt_mul_of_lt_of_le hc (Nat.mul_le_mul aw bd) (by positivity))
    have prod : max 1 (scaledTail Q 2) * scaledTail Q 1 < 2^(d+w) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_le_of_lt bd ha (by positivity)
    have hb' : scaledTail Q 2 < 2^(d+w) :=
      hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have mid : max 1 (scaledTail Q 2) * scaledTail Q 1 + scaledTail Q 2 < 2^(d+w+1) := by
      rw [pow_succ]
      omega
    have total : max 1 (scaledTail Q 3) *
        (max 1 (scaledTail Q 2) * scaledTail Q 1 + scaledTail Q 2) < 2^(e+(d+w+1)) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_le_of_lt ce mid (by positivity)
    have hc' : scaledTail Q 3 < 2^(e+(d+w+1)) :=
      hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have bottom := twoByFour_cross_lower Q hp clear
    have width : ((cross Q 0).S 1 0).natAbs.size ≤ e+(d+w+1)+1 := by
      apply Nat.size_le.mpr
      rw [pow_succ]
      omega
    have fits : e+w+d+2 ≤ K := by nlinarith [room]
    have tail := ih (cross Q 0) (d+w) (e+(w+d))
      (cross_nonzero_le Q 0 (by decide) (by decide) hp).1 (cross_top_clear Q)
      (a.trans_lt ha) b' c' (width.trans (by omega)) (by nlinarith [room])
    let M := clearActiveColumn Q 0
    have top (i : Fin 4) (hi : i ≠ 0) (u : ℕ) (h : scaledTail Q i < 2^u) :
        (M.S 0 i).natAbs.size ≤ u :=
      Nat.size_le.mpr ((midpoint_top_le Q i hp (clear i hi)).trans_lt h)
    have m1 := top 1 (by decide) w ha
    have m2 := top 2 (by decide) d hb
    have m3 := top 3 (by decide) e hc
    rw [exposedCharge, Nat.succ_mul]
    change (17*(Q.S 1 0).natAbs.size+1+0) +
      (17*(M.S 0 1).natAbs.size+1+(17*(M.S 0 2).natAbs.size+1+
        (17*(M.S 0 3).natAbs.size+1+0))) + _ ≤ _
    omega

#print axioms twoByFour_cleared_passes_budget

/-- The actual charge of all requested pairs starting with a cleared top
row. The allowance covers the incoming lower pivot and both minor widths
over the whole remaining horizon. -/
theorem twoByThree_cleared_passes_budget (Q : State 2 3) (t w d K : ℕ)
    (hp : Q.S 0 0 ≠ 0) (clear : ∀ i ≠ 0, Q.S 0 i = 0)
    (first : scaledTail Q 1 < 2^w) (second : scaledTail Q 2 < 2^d)
    (lower : (Q.S 1 0).natAbs.size ≤ K) (room : d+t*w+w+1 ≤ K) :
    budget (crossesTrace Q 0 t) + ((crosses Q 0 t).S 0 0).natAbs.size ≤
      (Q.S 0 0).natAbs.size + t*(51*K+3) := by
  apply (crosses_budget_credit Q 0 (by decide) (by decide) t).trans
  apply Nat.add_le_add_left
  induction t generalizing Q d with
  | zero => simp [exposedCharge]
  | succ t ih =>
    have order : activeRows 3 0 = [1,2] := by decide
    have a := cross_scaledTail Q 1 [] [2] order hp clear
    have b := cross_scaledTail Q 2 [1] [] order hp clear
    simp only [List.map_nil, List.prod_nil, Nat.mul_one] at a
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one] at b
    have b' : scaledTail (cross Q 0) 2 < 2^(d+w) := by
      rw [pow_add]
      exact b.trans_lt (Nat.mul_lt_mul_of_lt_of_le second
        (max_le Nat.one_le_two_pow first.le) (by positivity))
    have product : max 1 (scaledTail Q 2) * scaledTail Q 1 < 2^(d+w) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_le_of_lt (max_le Nat.one_le_two_pow second.le) first (by positivity)
    have small : scaledTail Q 2 < 2^(d+w) :=
      second.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have bottom := twoByThree_cross_lower Q hp clear
    have nextLower : ((cross Q 0).S 1 0).natAbs.size ≤ d+w+1 := by
      apply Nat.size_le.mpr
      rw [pow_succ]
      omega
    rw [Nat.succ_mul] at room
    have tail := ih (cross Q 0) (d+w)
      (cross_nonzero_le Q 0 (by decide) (by decide) hp).1 (cross_top_clear Q)
      (a.trans_lt first) b' (nextLower.trans (by omega)) (by omega)
    let M := clearActiveColumn Q 0
    have m1 : (M.S 0 1).natAbs.size ≤ w :=
      Nat.size_le.mpr ((midpoint_top_le Q 1 hp (clear 1 (by decide))).trans_lt first)
    have m2 : (M.S 0 2).natAbs.size ≤ d :=
      Nat.size_le.mpr ((midpoint_top_le Q 2 hp (clear 2 (by decide))).trans_lt second)
    rw [exposedCharge, Nat.succ_mul]
    change (17*(Q.S 1 0).natAbs.size+1+0) +
      (17*(M.S 0 1).natAbs.size+1+(17*(M.S 0 2).natAbs.size+1+0)) + _ ≤ _
    omega

/-- The first isolator of every dense signed 2×4 input pays for an
unrestricted seed, then for at most the input length in cleared passes. -/
theorem twoByFour_first_isolate_budget (A : Dense) (hr : A.rows = 2) (hc : A.cols = 4) :
    let s := (encode A).length
    let K := (s+2)^2*seedWidth s + 2
    budget (isolateTrace (initial A.toMatrix) 0) ≤ 987*s+54+s*(68*K+4) := by
  obtain ⟨m,n,entries,count⟩ := A
  change m = 2 at hr
  change n = 4 at hc
  subst m
  subst n
  let A : Dense := ⟨2,4,entries,count⟩
  let Q := initial A.toMatrix
  let B := cross Q 0
  let s := (encode A).length
  let w := seedWidth s
  let K := (s+2)^2*w+2
  change budget (isolateTrace Q 0) ≤ 987*s+54+s*(68*K+4)
  have seed := initial_cross_budget_credit A 0 (by decide : 0 < 2) (by decide : 0 < 4)
  change budget (crossTrace Q 0) + (B.S 0 0).natAbs.size ≤ 18*s + 3*(17*(19*s+1)+1) at seed
  rw [isolateTrace, isolationPasses, dite_eq_left (by decide : 0 < 2),
    dite_eq_left (by decide : 0 < 4)]
  change budget (crossesTrace Q 0 (if hz : B.S 0 0 = 0 then 1 else
    1 + nonzeroPasses B 0 (by decide : 0 < 2) (by decide : 0 < 4) hz)) ≤ _
  split_ifs with hz
  · change budget (crossTrace Q 0 ++ []) ≤ _
    rw [List.append_nil]
    omega
  · rw [Nat.add_comm 1, crossesTrace, budget_append]
    let t := nonzeroPasses B 0 (by decide : 0 < 2) (by decide : 0 < 4) hz
    have ht : t ≤ s := (nonzeroPasses_le_size B 0 _ _ hz).trans
      (crossDense_pivot_size_le_input_length A 0 (by decide : 0 < 2) (by decide : 0 < 4))
    have replay : run Q ((crossTrace Q 0).take (crossTrace Q 0).length) = B := by
      rw [List.take_length, crossTrace_run]
    have low : (B.S 1 0).natAbs.size ≤ w := by
      apply Nat.size_le.mpr
      rw [← replay]
      exact dense_crossTrace_prefixWidth A 0 _ 1 0
    have minor (i : Fin 4) (hi : i ≠ 0) : scaledTail B i < 2^w :=
      Nat.size_le.mp (dense_seed_scaledTail (n := 3) entries count i hi)
    have room : w+(t+1)*(w+w)+(t+1)^2*w+2 ≤ K := by
      dsimp only [K]
      calc
        _ ≤ w+(s+1)*(w+w)+(s+1)^2*w+2 := by gcongr
        _ = _ := by ring
    have rest := twoByFour_cleared_passes_budget B t w w w K hz (cross_top_clear Q)
      (minor 1 (by decide)) (minor 2 (by decide)) (minor 3 (by decide))
      (low.trans (by omega)) room
    have := Nat.mul_le_mul_right (68*K+4) ht
    change budget (crossTrace Q 0) + budget (crossesTrace B 0 t) ≤ _
    omega

#print axioms twoByFour_first_isolate_budget

/-- The first isolator of every dense signed 2×3 input pays for an
unrestricted seed, then for at most the input length in cleared passes. -/
theorem twoByThree_first_isolate_budget (A : Dense) (hr : A.rows = 2) (hc : A.cols = 3) :
    let s := (encode A).length
    let K := (s+2)*seedWidth s + 1
    budget (isolateTrace (initial A.toMatrix) 0) ≤ 664*s+37+s*(51*K+3) := by
  obtain ⟨m,n,entries,count⟩ := A
  change m = 2 at hr
  change n = 3 at hc
  subst m
  subst n
  let A : Dense := ⟨2,3,entries,count⟩
  let Q := initial A.toMatrix
  let B := cross Q 0
  let s := (encode A).length
  let w := seedWidth s
  let K := (s+2)*w+1
  change budget (isolateTrace Q 0) ≤ 664*s+37+s*(51*K+3)
  have pivotWidth := entry_size_le_input_length A 0 0
  have lowerWidth := entry_size_le_input_length A 1 0
  change (Q.S 0 0).natAbs.size ≤ s at pivotWidth
  change (Q.S 1 0).natAbs.size ≤ s at lowerWidth
  let M := clearActiveColumn Q 0
  have turn := initial_turn_width A 0 0
  change (M.S 0 1).natAbs.size + ((M.S 0 2).natAbs.size+0) ≤ 2*(19*s+1) at turn
  have credit := crosses_budget_credit Q 0 (by decide : 0 < 2) (by decide : 0 < 3) 1
  change budget (crossTrace Q 0 ++ []) + (B.S 0 0).natAbs.size ≤
    (Q.S 0 0).natAbs.size + ((17*(Q.S 1 0).natAbs.size+1+0) +
    (17*(M.S 0 1).natAbs.size+1+(17*(M.S 0 2).natAbs.size+1+0))+0) at credit
  rw [List.append_nil] at credit
  have seed : budget (crossTrace Q 0) + (B.S 0 0).natAbs.size ≤ 664*s+37 := by omega
  rw [isolateTrace, isolationPasses, dite_eq_left (by decide : 0 < 2),
    dite_eq_left (by decide : 0 < 3)]
  change budget (crossesTrace Q 0 (if hz : B.S 0 0 = 0 then 1 else
    1 + nonzeroPasses B 0 (by decide : 0 < 2) (by decide : 0 < 3) hz)) ≤ _
  split_ifs with hz
  · change budget (crossTrace Q 0 ++ []) ≤ _
    rw [List.append_nil]
    omega
  · rw [Nat.add_comm 1, crossesTrace, budget_append]
    let t := nonzeroPasses B 0 (by decide : 0 < 2) (by decide : 0 < 3) hz
    have ht : t ≤ s := (nonzeroPasses_le_size B 0 _ _ hz).trans
      (crossDense_pivot_size_le_input_length A 0 (by decide : 0 < 2) (by decide : 0 < 3))
    have replay : run Q ((crossTrace Q 0).take (crossTrace Q 0).length) = B := by
      rw [List.take_length, crossTrace_run]
    have low : (B.S 1 0).natAbs.size ≤ w := by
      apply Nat.size_le.mpr
      rw [← replay]
      exact dense_crossTrace_prefixWidth A 0 _ 1 0
    have minor (i : Fin 3) (hi : i ≠ 0) : scaledTail B i < 2^w := by
      have h := dense_crossTrace_prefix_minor_bits A 0 (crossTrace Q 0).length
        (id : Fin 2 → Fin 2) ![0,i]
      change (((run Q _).S.submatrix id ![0,i]).det).natAbs.size ≤ w at h
      rw [replay, Matrix.det_fin_two] at h
      apply Nat.size_le.mp
      simpa [scaledTail, cross_top_clear Q i hi, B, Int.natAbs_mul] using h
    have room : w+t*w+w+1 ≤ K := by
      dsimp only [K]
      rw [Nat.add_mul]
      have := Nat.mul_le_mul_right w ht
      omega
    have rest := twoByThree_cleared_passes_budget B t w w K hz (cross_top_clear Q)
      (minor 1 (by decide)) (minor 2 (by decide)) (low.trans (by omega)) room
    have := Nat.mul_le_mul_right (51*K+3) ht
    change budget (crossTrace Q 0) + budget (crossesTrace B 0 t) ≤ _
    omega

/-- Sum of the two stage allowances for dense signed 2×4 inputs. -/
def twoByFourBudgetBound (s : ℕ) : ℕ :=
  let w := seedWidth s
  let K := (s+2)^2*w + 2
  (987*s + 54 + s*(68*K+4)) + (w + 17*((s+1)*w) + 17*((s+1)^2*w) + 4)

/-- The two stages charge the original input length, including for singular inputs. -/
theorem twoByFour_decompose_budget (A : Dense) (hr : A.rows = 2) (hc : A.cols = 4) :
    budget (decomposeTrace A) ≤ twoByFourBudgetBound (encode A).length := by
  obtain ⟨m,n,entries,count⟩ := A
  change m = 2 at hr
  change n = 4 at hc
  subst m
  subst n
  let A : Dense := ⟨2,4,entries,count⟩
  change budget (decomposeTrace A) ≤ _
  rw [decomposeTrace, finishTrace, dite_eq_left (by decide : 0 < min 2 4), finishTrace, dite_eq_left (by decide : 1 < min 2 4),
    finishTrace_of_done _ _ (by decide : min 2 4 ≤ 2), List.append_nil, budget_append]
  exact Nat.add_le_add (twoByFour_first_isolate_budget A rfl rfl)
    (twoByFour_second_isolate_budget entries count)

/-- Wire length of the computed diagonal matrix and the four basis maps. -/
theorem twoByFour_decompose_output_length (A : Dense) (hr : A.rows = 2) (hc : A.cols = 4) :
    let s := (encode A).length
    (SmithDecomposition.encode (SmithDiagonalization.decompose A)).length ≤
      192 * (s + twoByFourBudgetBound s + 1) + 277 := by
  intro s
  have start := SmithPivotBounds.initial_pow_bound A.toMatrix s (fun i j =>
    (Nat.size_le.mp (entry_size_le_input_length A i j)).le)
  have h := run_budget_bound _ (decomposeTrace A) s start
  have charge := twoByFour_decompose_budget A hr hc
  have cap := h.mono (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_left charge s))
  have bits := SmithDecomposition.encode_length_le_of_entry_bits _ _ cap.result_entry_bits
  rw [decomposeTrace_result] at bits
  apply bits.trans
  rw [hr, hc]
  dsimp only [s]
  omega

#print axioms twoByFour_decompose_budget
#print axioms twoByFour_decompose_output_length

/-- Both diagonal stages of the computed 2×3 trace, in original wire bits. -/
theorem twoByThree_decompose_budget (A : Dense) (hr : A.rows = 2) (hc : A.cols = 3) :
    let s := (encode A).length
    let w := seedWidth s
    budget (decomposeTrace A) ≤
      664*s+37+s*(51*((s+2)*w+1)+3) + (w+17*((s+1)*w)+2) := by
  have first := twoByThree_first_isolate_budget A hr hc
  have second := twoByThree_second_isolate_budget A hr hc
  rw [decomposeTrace, finishTrace, dif_pos (by omega), finishTrace, dif_pos (by omega),
    finishTrace_of_done _ _ (by omega), List.append_nil, budget_append]
  exact Nat.add_le_add first second

#print axioms twoByThree_decompose_budget
#print axioms twoByThree_first_isolate_budget
#print axioms twoByThree_cleared_passes_budget
#print axioms twoByThree_cross_lower

#print axioms twoRow_column_minor
#print axioms mixed_pivot_minor
#print axioms sweep_parallel_minor_weighted
#print axioms cross_scaledTail_midpoint
#print axioms sweep_parallel_minor
#print axioms cross_scaledTail
#print axioms crosses_two_tail
#print axioms dense_isolate_two_tail
#print axioms twoByThree_second_isolate_budget

end PhdThesisLean.SmithOutsideMinor
