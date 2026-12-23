import PhdThesisLean.SmithOutsideMinor

/-! # Pivot-weighted widths of the trailing two-row minors -/

namespace PhdThesisLean.SmithTailCredit

open SmithTrace SmithPivot SmithReduction SmithSweep SmithColumn SmithMinorFamily
  SmithIsolation SmithIsolationCount SmithOutsideMinor SmithEncoding SmithTraceCount
  SmithSweepBounds SmithCrossMinorFamily SmithMultiplierBudget

/-- For unvisited parallel targets, a mixed visit can add the selected
target's width to the pivot minor's width. The simultaneous halving of the
pivot pays for that addition. An exact visit preserves the pivot minor. -/
private theorem sweep_minor_credit {m n : ℕ} (Q : State m n) (r i : Fin m)
    (j l : Fin n) (xs : List (Fin m)) (K : ℕ)
    (nd : xs.Nodup) (hr : r ∉ xs) (hi : i ∉ xs) (hir : i ≠ r) (hp : Q.S r j ≠ 0)
    (parallel : ∀ s ∈ xs, pairMinor Q s i j l = 0)
    (minor : (Q.S r j).natAbs * (pairMinor Q r i j l).natAbs.size ≤ K)
    (width : ∀ s ∈ xs, (Q.S r j).natAbs * (Q.S s j).natAbs.size ≤ K) :
    let P := sweepRows Q r j xs
    (P.S r j).natAbs * (pairMinor P r i j l).natAbs.size ≤ K := by
  induction xs generalizing Q with
  | nil => exact minor
  | cons s xs ih =>
    obtain ⟨hs, nd'⟩ := List.nodup_cons.mp nd
    have hrs : r ≠ s := fun e => hr (List.mem_cons.mpr (Or.inl e))
    have his : i ≠ s := fun e => hi (List.mem_cons.mpr (Or.inl e))
    let R := reduceRows Q r s hrs j
    have correct := reduceRows_correct Q r s hrs j
    have fix_i (k) : R.S i k = Q.S i k := correct.2.2 i k hir his
    have fix_s (t) (ht : t ∈ xs) (k) : R.S t k = Q.S t k :=
      correct.2.2 t k (fun e => hr (List.mem_cons_of_mem s (e ▸ ht)))
        (fun e => hs (e ▸ ht))
    have gcd : (R.S r j).natAbs = Int.gcd (Q.S r j) (Q.S s j) := correct.2.1
    have live : R.S r j ≠ 0 := Int.natAbs_pos.mp (gcd ▸ Int.gcd_pos_of_ne_zero_left _ hp)
    have smaller : (R.S r j).natAbs ≤ (Q.S r j).natAbs := gcd ▸ Int.gcd_le_natAbs_left _ hp
    simp only [sweepRows, dite_eq_right hrs]
    apply ih R nd' (fun h => hr (List.mem_cons_of_mem s h))
      (fun h => hi (List.mem_cons_of_mem s h)) live
    · intro t ht
      simpa only [pairMinor, fix_s t ht, fix_i] using parallel t (List.mem_cons_of_mem s ht)
    · by_cases hd : Q.S r j ∣ Q.S s j
      · have fixed := reduceRows_pivot_of_dvd Q r s hrs j hd
        simpa only [pairMinor, show ∀ k, R.S r k = Q.S r k from fixed, fix_i] using minor
      · have h := mixed_pivot_minor Q r s i j l hrs hir his hp hd
        rw [parallel s List.mem_cons_self, Int.natAbs_zero, Nat.mul_zero, Nat.add_zero] at h
        have bound := (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr live)).trans h
        let w := max (Q.S s j).natAbs.size (pairMinor Q r i j l).natAbs.size
        have target : (Q.S s j).natAbs < 2^w := Nat.size_le.mp (le_max_left _ _)
        have before : (pairMinor Q r i j l).natAbs < 2^w := Nat.size_le.mp (le_max_right _ _)
        have after : (pairMinor R r i j l).natAbs.size ≤ 2*w := by
          apply Nat.size_le.mpr
          rw [two_mul, pow_add]
          exact bound.trans_lt (Nat.mul_lt_mul_of_lt_of_le target before.le (by positivity))
        have half := two_mul_le_of_dvd_of_lt (reduceRows_pivot_dvd Q r s hrs j)
          (reduceRows_strict Q r s hrs j hp hd)
        calc
          _ ≤ (R.S r j).natAbs * (2*w) := Nat.mul_le_mul_left _ after
          _ = (2 * (R.S r j).natAbs) * w := by ring
          _ ≤ (Q.S r j).natAbs * w := Nat.mul_le_mul_right w half
          _ ≤ K := by
            dsimp only [w]
            rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
            exact max_le (width s List.mem_cons_self) minor
    · intro t ht
      rw [fix_s t ht]
      exact (Nat.mul_le_mul_right _ smaller).trans (width t (List.mem_cons_of_mem s ht))

/-- Across a full two-row pass with a cleared top row the same allowance
covers the pivot magnitude times every trailing minor's binary width. -/
theorem cross_tail_credit {n : ℕ} (Q : State 2 (n+1)) (K : ℕ)
    (hp : Q.S 0 0 ≠ 0) (clear : ∀ i ≠ 0, Q.S 0 i = 0)
    (tail : ∀ i ≠ 0, (Q.S 0 0).natAbs * (scaledTail Q i).size ≤ K)
    (i : Fin (n+1)) (hi : i ≠ 0) :
    ((cross Q 0).S 0 0).natAbs * (scaledTail (cross Q 0) i).size ≤ K := by
  let M := transposeState (clearActiveColumn Q 0)
  have mem : i ∈ activeRows (n+1) 0 := (mem_activeRows i 0).mpr
    (Nat.pos_of_ne_zero (fun h => hi (Fin.ext h)))
  obtain ⟨xs, ys, order⟩ := List.mem_iff_append.mp mem
  have outside (t : Fin (n+1)) (ht : t ∈ xs) : t ≠ 0 := by
    have ha : t ∈ activeRows (n+1) 0 := order ▸ List.mem_append_left _ ht
    have h := (mem_activeRows t 0).mp ha
    exact fun e => by simp [e] at h
  have nd : (xs ++ i :: ys).Nodup := order ▸ (List.nodup_finRange _).filter _
  obtain ⟨nx, _, disj⟩ := List.nodup_append'.mp nd
  have ⟨live, smaller⟩ := clearActiveColumn_nonzero_le Q 0 (by decide) (by omega) hp
  change M.S 0 0 ≠ 0 at live
  change (M.S 0 0).natAbs ≤ (Q.S 0 0).natAbs at smaller
  have det (u v : Fin (n+1)) : pairMinor M u v 0 1 =
      Q.S 0 u * Q.S 1 v - Q.S 0 v * Q.S 1 u := twoRow_column_minor Q u v
  have before := sweep_minor_credit M 0 i 0 1 xs K nx (fun h => outside 0 h rfl)
    (fun h => disj h (by simp)) hi live
    (fun t ht => by rw [det, clear t (outside t ht), clear i hi]; simp)
  have initialMinor : (pairMinor M 0 i 0 1).natAbs = scaledTail Q i := by
    rw [det, clear i hi, zero_mul, sub_zero, Int.natAbs_mul, scaledTail]
  have credit := before (initialMinor ▸ (Nat.mul_le_mul_right _ smaller).trans (tail i hi))
    (fun t ht => (Nat.mul_le_mul smaller
      (Nat.size_le_size (midpoint_top_le Q t hp (clear t (outside t ht))))).trans
      (tail t (outside t ht)))
  have atVisit := cross_target_le_prefix Q i xs ys order hp
  exact (Nat.mul_le_mul atVisit.1 (Nat.size_le_size atVisit.2)).trans credit

/-- The allowance survives arbitrarily many computed sweep pairs, uniformly
over the number and positions of the trailing columns. -/
theorem crosses_tail_credit {n : ℕ} (Q : State 2 (n+1)) (t K : ℕ)
    (hp : Q.S 0 0 ≠ 0) (clear : ∀ i ≠ 0, Q.S 0 i = 0)
    (tail : ∀ i ≠ 0, (Q.S 0 0).natAbs * (scaledTail Q i).size ≤ K)
    (i : Fin (n+1)) (hi : i ≠ 0) :
    let T := crosses Q 0 t
    T.S 0 0 ≠ 0 ∧ (T.S 0 0).natAbs * (scaledTail T i).size ≤ K := by
  induction t generalizing Q with
  | zero => exact ⟨hp, tail i hi⟩
  | succ t ih =>
    apply ih (cross Q 0) (cross_nonzero_le Q 0 (by decide) (by omega) hp).1
    · exact cross_top_clear Q
    · exact cross_tail_credit Q K hp clear tail

/-- Retain the final pivot credit at the actual stopping time, including a zero seed. -/
theorem dense_isolate_tail_credit {n : ℕ} (entries : List ℤ)
    (count : entries.length = 2*(n+1)) (i : Fin (n+1)) (hi : i ≠ 0) :
    let A : Dense := ⟨2, n+1, entries, count⟩
    let Q := initial A.toMatrix
    let p := (cross Q 0).S 0 0
    max 1 ((isolate Q 0).S 0 0).natAbs * ((isolate Q 0).S 1 i).natAbs.size ≤ max 1 p.natAbs * seedWidth (encode A).length := by
  intro A Q p
  let B := cross Q 0
  let w := seedWidth (encode A).length
  have hr : 0 < 2 := by decide
  have hc : 0 < n+1 := by omega
  by_cases hz : B.S 0 0 = 0
  · have eqn : isolate Q 0 = B := by
      rw [isolate, dite_eq_left hr, dite_eq_left hc]
      exact dite_eq_left hz
    rw [eqn]
    have replay : run Q ((crossTrace Q 0).take (crossTrace Q 0).length) = B := by
      rw [List.take_length, crossTrace_run]
    have field := dense_crossTrace_prefixWidth A 0 (crossTrace Q 0).length 1 i
    change ((run Q _).S 1 i).natAbs < _ at field
    rw [replay] at field
    change max 1 (B.S 0 0).natAbs * (B.S 1 i).natAbs.size ≤ max 1 (B.S 0 0).natAbs * w
    simpa [hz, w, seedWidth] using (Nat.size_le.mpr field)
  · have eqn : crosses B 0 (nonzeroPasses B 0 hr hc hz) = isolate Q 0 := by
      rw [isolate, dite_eq_left hr, dite_eq_left hc]
      exact (nonzeroPasses_replay B 0 hr hc hz).trans (dite_eq_right hz).symm
    rw [← eqn]
    let t := nonzeroPasses B 0 hr hc hz
    let T := crosses B 0 t
    have seed (u : Fin (n+1)) (hu : u ≠ 0) :
        (B.S 0 0).natAbs * (scaledTail B u).size ≤ (B.S 0 0).natAbs * w :=
      Nat.mul_le_mul_left _ (dense_seed_scaledTail entries count u hu)
    obtain ⟨live, bound⟩ := crosses_tail_credit B t _ hz (cross_top_clear Q) seed i hi
    have pos : 0 < (T.S 0 0).natAbs := Int.natAbs_pos.mpr live
    change max 1 (T.S 0 0).natAbs * (T.S 1 i).natAbs.size ≤ _
    rw [max_eq_right pos]
    exact (Nat.mul_le_mul_left _ (Nat.size_le_size (Nat.le_mul_of_pos_left _ pos))).trans
      (bound.trans (Nat.mul_le_mul_right w (le_max_right _ _)))

/-- The actual first isolation charges every trailing bottom field at most
the cubic seeding width times the magnitude of the first pair's pivot.
The factor is one for a zero seed, when the controller stops immediately. -/
theorem dense_isolate_tail_width {n : ℕ} (entries : List ℤ)
    (count : entries.length = 2*(n+1)) (i : Fin (n+1)) (hi : i ≠ 0) :
    let A : Dense := ⟨2, n+1, entries, count⟩
    let Q := initial A.toMatrix
    let p := (cross Q 0).S 0 0
    ((isolate Q 0).S 1 i).natAbs.size ≤ max 1 p.natAbs * seedWidth (encode A).length := by
  intro A Q p
  exact (Nat.le_mul_of_pos_left _ (Nat.zero_lt_one.trans_le (le_max_left 1 _))).trans
    (dense_isolate_tail_credit entries count i hi)

private theorem second_budget_of_width {n : ℕ} (T : State 2 (n+2)) (K : ℕ)
    (width : ∀ i : Fin (n+2), i ≠ 0 → (T.S 1 i).natAbs.size ≤ K) :
    budget (isolateTrace T 1) ≤ K + (n+2)*(17*K+2) := by
  have one : (1 : Fin (n+2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
  have rows := activeRows_length_le (n+2) 1
  have targets : columnCharge (transposeState T) 1 1 ≤ (n+2)*(17*K+1) := by
    unfold columnCharge
    apply (List.sum_le_length_nsmul _ (17*K+1) ?_).trans
    · simpa using Nat.mul_le_mul_right (17*K+1) rows
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hj' := (mem_activeRows j 1).mp hj
      have wj := width j (fun h => by simp [h] at hj')
      change 17*(T.S 1 j).natAbs.size + 1 ≤ _
      omega
  have charge := twoRow_last_isolate_budget T
  have cap := Nat.add_le_add (Nat.add_le_add (width 1 one) targets) rows
  exact charge.trans (cap.trans_eq (by ring))

/-- Charge of the actual second isolator for any two-row input with a second
position. The last term includes the controller's extra pass over cleared zeros. -/
theorem dense_second_isolate_budget {n : ℕ} (entries : List ℤ)
    (count : entries.length = 2*(n+2)) :
    let A : Dense := ⟨2, n+2, entries, count⟩
    let Q := initial A.toMatrix
    let p := (cross Q 0).S 0 0
    let K := max 1 p.natAbs * seedWidth (encode A).length
    budget (isolateTrace (isolate Q 0) 1) ≤ K + (n+2)*(17*K+2) := by
  intro A Q p K
  exact second_budget_of_width _ K (dense_isolate_tail_width entries count)

/-- If the opening pivot loses at most a factor of the wire length before
the first isolation stops, the entire second trace has degree-five charge.
The two pivot magnitudes themselves may exceed the wire length. -/
theorem second_isolate_budget_of_pivot_ratio {n : ℕ} (entries : List ℤ)
    (count : entries.length = 2*(n+2)) :
    let A : Dense := ⟨2, n+2, entries, count⟩
    let Q := initial A.toMatrix
    let T := isolate Q 0
    let s := (encode A).length
    max 1 ((cross Q 0).S 0 0).natAbs ≤ max 1 (T.S 0 0).natAbs * s →
      budget (isolateTrace T 1) ≤ s*seedWidth s + s*(17*(s*seedWidth s)+2) := by
  intro A Q T s ratio
  have width (i : Fin (n+2)) (hi : i ≠ 0) : (T.S 1 i).natAbs.size ≤ s * seedWidth s := by
    have credit := (dense_isolate_tail_credit entries count i hi).trans
      (Nat.mul_le_mul_right (seedWidth s) ratio)
    rw [Nat.mul_assoc] at credit
    exact Nat.le_of_mul_le_mul_left credit (Nat.zero_lt_one.trans_le (le_max_left 1 _))
  have dims := dimensions_le_length A
  change 2+(n+2)+2 ≤ s at dims
  exact (second_budget_of_width T _ width).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : n+2 ≤ s)) _)

#print axioms dense_isolate_tail_credit
#print axioms second_isolate_budget_of_pivot_ratio

/-- A degree-five bound in the original wire length when the positive gcd
of the two original first-column entries is at most that length. The first
perpendicular sweep can use nondividing visits. -/
theorem second_isolate_budget_of_small_gcd {n : ℕ} (entries : List ℤ)
    (count : entries.length = 2*(n+2)) :
    let A : Dense := ⟨2, n+2, entries, count⟩
    let Q := initial A.toMatrix
    let g := Int.gcd (Q.S 0 0) (Q.S 1 0)
    let s := (encode A).length
    0 < g → g ≤ s →
      budget (isolateTrace (isolate Q 0) 1) ≤ s*seedWidth s + s*(17*(s*seedWidth s)+2) := by
  intro A Q g s hg small
  let M := clearActiveColumn Q 0
  have mid : (M.S 0 0).natAbs = g := (reduceRows_correct Q 0 1 (by decide : (0 : Fin 2) ≠ 1) 0).2.1
  have live : M.S 0 0 ≠ 0 := Int.natAbs_pos.mp (mid ▸ hg)
  have seed : ((cross Q 0).S 0 0).natAbs ≤ g :=
    (clearActiveRow_nonzero_le M 0 (by decide : 0 < 2) (by omega : 0 < n+2) live).2.trans_eq mid
  have k := Nat.mul_le_mul_right (seedWidth s) (max_le (by omega : 1 ≤ s) (seed.trans small))
  have dims := dimensions_le_length A
  change 2+(n+2)+2 ≤ s at dims
  exact (dense_second_isolate_budget entries count).trans
    (Nat.add_le_add k (Nat.mul_le_mul (by omega : n+2 ≤ s)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 17 k) 2)))

#print axioms cross_tail_credit
#print axioms crosses_tail_credit
#print axioms dense_isolate_tail_width
#print axioms dense_second_isolate_budget
#print axioms second_isolate_budget_of_small_gcd

end PhdThesisLean.SmithTailCredit
