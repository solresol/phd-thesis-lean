import PhdThesisLean.MaxObjective

/-! Rational certificates for the max objective. Soundness includes competitors
over the completion. No rank assumption or choice of pivot is needed. -/

namespace PhdThesisLean.MaxObjective
open Matrix

variable {m n p : ℕ}

/-- Check a candidate and a lower-bound witness using rational arithmetic. -/
def checkDual (p : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (β : Fin n → ℚ) (w : Fin m → ℚ) : Bool :=
  decide ((∀ j, (w ᵥ* A) j = 0) ∧ (∀ i, padicNorm p (w i) ≤ 1) ∧
    ∀ i, padicNorm p (b i - (A *ᵥ β) i) ≤ padicNorm p (w ⬝ᵥ b))

variable [Fact p.Prime]

/-- A bounded linear combination that kills every column gives a lower bound. -/
theorem dual_lower (A : Matrix (Fin m) (Fin n) ℚ_[p]) (b w : Fin m → ℚ_[p])
    (hw : w ᵥ* A = 0) (h : ∀ i, ‖w i‖ ≤ 1) (x : Fin n → ℚ_[p]) :
    ‖w ⬝ᵥ b‖ ≤ supResidual A b x := by
  have e : w ⬝ᵥ (b - A *ᵥ x) = w ⬝ᵥ b := by
    rw [dotProduct_sub, dotProduct_mulVec, hw, zero_dotProduct, sub_zero]
  rw [← e, supResidual]
  unfold dotProduct
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro i _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans (norm_le_pi_norm _ i)

/-- The accepted pair gives both outputs, including the value as a rational. -/
theorem checkDual_sound (A : Matrix (Fin m) (Fin n) ℚ) (b w : Fin m → ℚ)
    (β : Fin n → ℚ) (ok : checkDual p A b β w = true) :
    let f := Rat.castHom ℚ_[p]
    IsGlobalMin (supResidual (A.map f) (f ∘ b)) (f ∘ β) ∧
      rhoMax (A.map f) (f ∘ b) = (padicNorm p (w ⬝ᵥ b) : ℝ) := by
  simp only [checkDual, decide_eq_true_eq] at ok
  obtain ⟨ha, hw, hr⟩ := ok
  let f := Rat.castHom ℚ_[p]
  have kill : (f ∘ w) ᵥ* A.map f = 0 := by
    funext j
    rw [← f.map_vecMul, ha, map_zero]
    rfl
  have small : ∀ i, ‖(f ∘ w) i‖ ≤ 1 := by
    intro i
    change ‖(w i : ℚ_[p])‖ ≤ 1
    rw [Padic.eq_padicNorm]
    exact_mod_cast hw i
  have lo := dual_lower (A.map f) (f ∘ b) (f ∘ w) kill small
  rw [← f.map_dotProduct] at lo
  change ∀ x, ‖((w ⬝ᵥ b : ℚ) : ℚ_[p])‖ ≤ _ at lo
  simp only [Padic.eq_padicNorm] at lo
  have hi : supResidual (A.map f) (f ∘ b) (f ∘ β) ≤ (padicNorm p (w ⬝ᵥ b) : ℝ) := by
    rw [supResidual, pi_norm_le_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg (p := p) (w ⬝ᵥ b))]
    intro i
    rw [Pi.sub_apply, Function.comp_apply, ← f.map_mulVec, ← map_sub]
    change ‖((b i - (A *ᵥ β) i : ℚ) : ℚ_[p])‖ ≤ _
    rw [Padic.eq_padicNorm]
    exact_mod_cast hr i
  have opt : IsGlobalMin (supResidual (A.map f) (f ∘ b)) (f ∘ β) :=
    fun x => hi.trans (lo x)
  exact ⟨opt, (rhoMax_eq_of_isGlobalMin opt).trans (le_antisymm hi (lo _))⟩

#print axioms dual_lower
#print axioms checkDual_sound

end PhdThesisLean.MaxObjective
