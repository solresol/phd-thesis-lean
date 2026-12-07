import PhdThesisLean.SmithMinorFamily

/-! A descending sequence of pivot halvings can reuse a large quotient at every visit. -/

namespace PhdThesisLean.SmithMixedLower

open SmithTrace SmithPivot SmithReduction SmithColumn SmithSweep SmithSweepBounds
  SmithMinorFamily SmithMultiplierBudget SmithEncoding

/-- With distinct targets of magnitudes (2k+1) times descending powers of two,
each reduction halves the pivot and incurs the same multiplier charge. -/
theorem halving_sweep_budget {m n : ℕ} (Q : State m n) (r : Fin m) (j : Fin n)
    (k t : ℕ) (hk : 0 < k) (f : Fin t → Fin m) (hf : Function.Injective f)
    (hr : ∀ i, f i ≠ r) (hp : (Q.S r j).natAbs = 2^t)
    (ht : ∀ i, (Q.S (f i) j).natAbs = (2*k+1) * 2^(t-1-i.val)) :
    mixedBudget Q r j ((List.finRange t).map f) = t * (k.size + 23) ∧
      budget (sweepRowsTrace Q r j ((List.finRange t).map f)) = t * (k.size + 23) := by
  induction t generalizing Q with
  | zero => simp [mixedBudget, sweepRowsTrace, budget]
  | succ t ih =>
    let s := f 0
    have hrs : r ≠ s := (hr 0).symm
    let R := reduceRows Q r s hrs j
    have ha : (Q.S r j).natAbs = 2 * 2^t := by simpa [pow_succ, Nat.mul_comm] using hp
    have hb : (Q.S s j).natAbs = (2*k+1) * 2^t := by simpa [s] using ht 0
    have hd : ¬ (Q.S r j).natAbs ∣ (Q.S s j).natAbs := by
      rw [ha, hb]
      intro h
      have := Nat.dvd_of_mul_dvd_mul_right (by positivity : 0 < 2^t) h
      omega
    have cost := halving_visit_budget Q r s hrs j (2^t) k (by positivity) hk ha hb
    have hnew : (R.S r j).natAbs = 2^t := by
      rw [(reduceRows_correct Q r s hrs j).2.1]
      change Nat.gcd (Q.S r j).natAbs (Q.S s j).natAbs = _
      rw [ha, hb, Nat.gcd_mul_right]
      simp
    have untouched (i : Fin t) : (R.S (f i.succ) j).natAbs =
        (2*k+1) * 2^(t-1-i.val) := by
      rw [(reduceRows_correct Q r s hrs j).2.2 _ _ (hr _) (fun he => Fin.succ_ne_zero i (hf he))]
      simpa [Fin.val_succ, Nat.sub_sub, Nat.add_comm] using ht i.succ
    have tail := ih R (f ∘ Fin.succ) (hf.comp (Fin.succ_injective t))
      (fun i => hr i.succ) hnew untouched
    rw [List.finRange_succ, List.map_cons, List.map_map]
    constructor
    · change (if h : r = s then _ else _) = _
      rw [dite_eq_right hrs, ite_eq_right hd, cost, tail.1, Nat.succ_mul, Nat.add_comm]
    · rw [sweepRowsTrace, dite_eq_right hrs, budget_append, cost, tail.2, Nat.succ_mul,
        Nat.add_comm]

/-- The first column produces the common odd factor for all perpendicular
targets. Every other column stores just one descending power of two. -/
def family (b n : ℕ) : Matrix (Fin 2) (Fin (n+1)) ℤ :=
  let K : ℕ := 2 * 2^b + 1
  fun i j => if j = 0 then
    if i = 0 then ((2*K+1) * 2^n : ℕ) else (2 * 2^n : ℕ)
  else if i = 0 then 0 else (2^(n-j.val) : ℕ)

private theorem first_trace (b n : ℕ) :
    let K : ℤ := ↑(2 * 2^b + 1 : ℕ)
    columnTrace (initial (family b n)) 0 =
      pairStep 0 1 (by decide) K ++ pairStep 0 1 (by decide) (-2) := by
  intro K
  let D : ℤ := 2^n
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hd : ¬ (2*K+1)*D ∣ 2*D := by
    intro h
    have := Int.le_of_dvd (by positivity : 0 < 2*D) h
    nlinarith
  have hq : ((2*K+1)*D).tdiv (2*D) = K := by
    rw [Int.mul_tdiv_mul_of_pos_left _ _ hD, Int.tdiv_eq_ediv_of_nonneg] <;> omega
  have hm : ((2*K+1)*D).tmod (2*D) = D := by
    rw [Int.tmod_def, hq]
    ring
  have hq₂ : (2*D).tdiv (-D) = -2 := by
    rw [Int.tdiv_neg, Int.mul_tdiv_cancel _ hD.ne']
  have hm₂ : (2*D).tmod (-D) = 0 := by simp
  have hr : (0 : Fin 2) ≠ 1 := by decide
  change reduceRowsTrace (initial (family b n)) 0 1 hr 0 ++ [] = _
  rw [List.append_nil]
  simp only [reduceRowsTrace, initial, family, ite_true,
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  change (if (2*K+1)*D ∣ 2*D then _ else gcdTrace _ _ _ ((2*K+1)*D) (2*D)) = _
  rw [ite_eq_right hd, gcdTrace, dite_eq_right (by positivity : (2:ℤ)*D ≠ 0), hq, hm,
    gcdTrace, dite_eq_right (neg_ne_zero.mpr hD.ne'), hq₂, hm₂, neg_zero,
    gcdTrace, dite_eq_left rfl, List.append_nil]

theorem turn_row (b n : ℕ) (j : Fin (n+1)) :
    (clearActiveColumn (initial (family b n)) 0).S 0 j =
      if j = 0 then -(2:ℤ)^n else ↑((2*2^b+1)*2^(n-j.val) : ℕ) := by
  rw [← columnTrace_run, first_trace, SmithPivot.run_append,
    (pairStep_rows _ _ _ (by decide : (0 : Fin 2) ≠ 1) _).1 j,
    (pairStep_rows _ _ _ (by decide : (0 : Fin 2) ≠ 1) _).2.1 j]
  by_cases hj : j = 0 <;> simp [initial, family, hj]
  ring

theorem perpendicular_mixed_budget (b n : ℕ) :
    mixedBudget (transposeState (clearActiveColumn (initial (family b n)) 0))
      0 0 (activeRows (n+1) 0) = n * (b+24) ∧
      budget (columnTrace (transposeState (clearActiveColumn (initial (family b n)) 0)) 0) =
        n * (b+24) := by
  let T := transposeState (clearActiveColumn (initial (family b n)) 0)
  have entry (i : Fin (n+1)) : T.S i 0 =
      if i = 0 then -(2:ℤ)^n else ↑((2*2^b+1)*2^(n-i.val) : ℕ) := turn_row b n i
  have active : activeRows (n+1) 0 = (List.finRange n).map Fin.succ := by
    simp [activeRows, List.finRange_succ, List.filter_map, Function.comp_def]
  change mixedBudget T 0 0 (activeRows (n+1) 0) = _ ∧
    budget (sweepRowsTrace T 0 0 (activeRows (n+1) 0)) = _
  rw [active]
  have h := halving_sweep_budget T 0 0 (2^b) n (by positivity) Fin.succ (Fin.succ_injective n)
    Fin.succ_ne_zero (by simp [entry, Int.natAbs_pow]) (by
      intro i
      simp only [entry, Fin.succ_ne_zero, ite_false, Int.natAbs_natCast, Fin.val_succ]
      rw [Nat.sub_sub, Nat.add_comm 1])
  simpa [Nat.size_pow, Nat.add_assoc] using h

private theorem tail_cost (n : ℕ) :
    (∑ i : Fin n, (2 * (n - (i.val+1) + 1) + 2)) = n^2 + 3*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub]
    rw [ih]
    ring

theorem input_length (b n : ℕ) :
    (encode (pack (family b n)).val).length = n^2 + 10*n + 2*b + 19 := by
  let cost (z : ℤ) := 2 * z.natAbs.size + 2
  have hodd (v : ℕ) : (2*v+1).size = v.size + 1 :=
    Nat.size_bit (b := true) (n := v) (by simp [Nat.bit])
  have hwidth : ((2*(2*2^b+1)+1)*2^n).size = b+3+n := by
    rw [← Nat.shiftLeft_eq, Nat.size_shiftLeft (by positivity), hodd, hodd, Nat.size_pow]
  have htwo : (2*2^n).size = n+2 := by
    rw [← pow_succ', Nat.size_pow]
  rw [encode_length]
  simp only [pack, List.map_ofFn, Function.comp_def,
    LeanNPHardness.BinaryNatLists.encodeNat_length_eq_size, List.sum_ofFn]
  change 2 + (n+1) + 2 + (∑ k, cost (family b n (finProdFinEquiv.symm k).1
    (finProdFinEquiv.symm k).2)) = _
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Fin.sum_univ_two]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [family, cost, Nat.size_pow, tail_cost]
  have signedWidth : (((2*(2*(2:ℤ)^b+1)+1)*2^n).natAbs).size = b+3+n := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      using (show (↑((2*(2*2^b+1)+1)*2^n : ℕ) : ℤ).natAbs.size = _ from hwidth)
  have signedTwo : (2*(2:ℤ)^n).natAbs.size = n+2 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      using (show (↑(2*2^n : ℕ) : ℤ).natAbs.size = _ from htwo)
  rw [signedWidth, signedTwo]
  ring

/-- Even the nondividing visits of the first perpendicular sweep alone can
exceed any fixed multiple of the original dense wire length. -/
theorem no_linear_mixed_budget (C : ℕ) :
    ∃ n : ℕ, C * (encode (pack (family (n^2) n)).val).length <
      mixedBudget (transposeState (clearActiveColumn (initial (family (n^2) n)) 0))
        0 0 (activeRows (n+1) 0) := by
  refine ⟨32*(C+1), ?_⟩
  rw [input_length, (perpendicular_mixed_budget _ _).1]
  nlinarith only [Nat.zero_le (C^3), Nat.zero_le (C^2), Nat.zero_le C]

#print axioms halving_sweep_budget
#print axioms turn_row
#print axioms perpendicular_mixed_budget
#print axioms input_length
#print axioms no_linear_mixed_budget

end PhdThesisLean.SmithMixedLower
