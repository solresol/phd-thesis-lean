import PhdThesisLean.MaxObjectiveDual

/-! One rational pivot after moving the chosen row and column to index zero. -/
namespace PhdThesisLean.MaxObjective.Pivot
open Matrix

variable {m n p : ℕ} (A : Matrix (Fin (m+1)) (Fin (n+1)) ℚ)
  (b : Fin (m+1) → ℚ) (x : Fin n → ℚ) (w : Fin m → ℚ)

def ratio (i : Fin m) := A i.succ 0 / A 0 0

def tailA : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j => A i.succ j.succ - ratio A i * A 0 j.succ

def tailB (i : Fin m) := b i.succ - ratio A i * b 0

def back : Fin (n+1) → ℚ :=
  Fin.cons ((b 0 - ∑ j : Fin n, A 0 j.succ * x j) / A 0 0) x

def liftW : Fin (m+1) → ℚ := Fin.cons (-(w ⬝ᵥ ratio A)) w

theorem pairing : liftW A w ⬝ᵥ b = w ⬝ᵥ tailB A b := by
  unfold dotProduct
  rw [Fin.sum_univ_succ]
  simp only [liftW, Fin.cons_zero, Fin.cons_succ, tailB, dotProduct, mul_sub,
    Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, mul_assoc]
  ring

theorem residual (h : A 0 0 ≠ 0) (i : Fin m) :
    b i.succ - (A *ᵥ back A b x) i.succ =
      tailB A b i - (tailA A *ᵥ x) i := by
  simp only [mulVec, dotProduct]
  rw [Fin.sum_univ_succ]
  simp only [back, Fin.cons_zero, Fin.cons_succ, tailB, tailA, of_apply, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  unfold ratio
  field_simp
  ring

variable [Fact p.Prime]

/-- Maximal norm among the nonzero entries of column zero suffices. -/
theorem checkDual_lift (h : A 0 0 ≠ 0)
    (hm : ∀ i : Fin m, padicNorm p (A i.succ 0) ≤ padicNorm p (A 0 0))
    (ok : checkDual p (tailA A) (tailB A b) x w = true) :
    checkDual p A b (back A b x) (liftW A w) = true := by
  simp only [checkDual, decide_eq_true_eq] at ok ⊢
  obtain ⟨ha, hw, hr⟩ := ok
  refine ⟨?_, ?_, ?_⟩
  · intro j
    change liftW A w ⬝ᵥ (fun i => A i j) = 0
    rw [pairing]
    cases j using Fin.cases with
    | zero =>
      have e : tailB A (fun i => A i 0) = 0 := by
        funext i
        simp [tailB, ratio, h]
      rw [e, dotProduct_zero]
    | succ j => exact ha j
  · intro i
    cases i using Fin.cases with
    | succ i => simpa [liftW] using hw i
    | zero =>
      simp only [liftW, Fin.cons_zero, padicNorm.neg, dotProduct]
      apply padicNorm.sum_le' _ zero_le_one
      intro i _
      rw [padicNorm.mul, ratio, padicNorm.div]
      have pos := lt_of_le_of_ne (padicNorm.nonneg (p := p) (A 0 0))
        (padicNorm.nonzero h).symm
      exact (mul_le_of_le_one_left (div_nonneg (padicNorm.nonneg _) pos.le)
        (hw i)).trans ((div_le_one pos).2 (hm i))
  · intro i
    rw [pairing]
    cases i using Fin.cases with
    | succ i => rw [residual A b x h i]; exact hr i
    | zero =>
      have e : (A *ᵥ back A b x) 0 = b 0 := by
        simp only [mulVec, dotProduct, Fin.sum_univ_succ, back, Fin.cons_zero, Fin.cons_succ]
        field_simp
        ring
      rw [e, sub_self, padicNorm.zero]
      exact padicNorm.nonneg _

#print axioms pairing
#print axioms residual
#print axioms checkDual_lift
end PhdThesisLean.MaxObjective.Pivot
