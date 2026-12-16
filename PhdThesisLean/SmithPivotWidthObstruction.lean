import PhdThesisLean.SmithSweep

/-! # A cleared two-row pass can increase pivot-width-weighted minor width -/

namespace PhdThesisLean.SmithPivotWidthObstruction

open SmithTrace SmithSweep

/-- At a cleared top row the product inside the second width is the
magnitude of the determinant of columns zero and `i`. -/
def credit {n : ℕ} (Q : State 2 (n+1)) (i : Fin (n+1)) : ℕ :=
  (Q.S 0 0).natAbs.size * (Q.S 0 0 * Q.S 1 i).natAbs.size

/-- Replacing pivot magnitude by its binary width in the one-pass
nonincrease claim fails, even starting from an integral matrix with
identity transformations and a nonzero pivot in a cleared top row. -/
theorem cleared_pass_increases_credit :
    ∃ A : Matrix (Fin 2) (Fin 3) ℤ,
      A 0 0 ≠ 0 ∧ (∀ i ≠ 0, A 0 i = 0) ∧
      (∀ i ≠ 0, credit (initial A) i = 200) ∧
      credit (cross (initial A) 0) 2 = 216 := by
  refine ⟨!![16,0,0;8,34359738372,34359738372], ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

#print axioms cleared_pass_increases_credit

end PhdThesisLean.SmithPivotWidthObstruction
