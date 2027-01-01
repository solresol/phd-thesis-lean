import PhdThesisLean.MaxObjectiveScan

namespace PhdThesisLean.MaxObjective.Pivot
open Matrix

variable (p : ℕ) {m n : ℕ}

/-- With no variables, a largest observation certifies the unavoidable loss. -/
theorem noColumns (A : Matrix (Fin (m+1)) (Fin 0) ℚ) (b : Fin (m+1) → ℚ) :
    let k := scan (fun i => padicNorm p (b i)) 0 (List.finRange (m+1))
    checkDual p A b 0 (fun i => if k = i then 1 else 0) = true := by
  intro k
  simp only [checkDual, decide_eq_true_eq]
  refine ⟨fun j => Fin.elim0 j, fun i => ?_, fun i => ?_⟩
  · split <;> simp
  · simp only [mulVec_zero, Pi.zero_apply, sub_zero, dotProduct, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (scan_spec (fun j => padicNorm p (b j)) 0 (List.finRange (m+1))).2 i (by simp)

variable [Fact p.Prime]

/-- Eliminate one column per call. The proof component is erased at runtime. -/
def certified : {n m : ℕ} → (A : Matrix (Fin m) (Fin n) ℚ) → (b : Fin m → ℚ) →
    {z : (Fin n → ℚ) × (Fin m → ℚ) // checkDual p A b z.1 z.2 = true}
  | _, 0, _, _ => ⟨(0, 0), by simp [checkDual]⟩
  | 0, _+1, A, b => ⟨(_, _), noColumns p A b⟩
  | n+1, m+1, A, b =>
    let e := exchange A p
    if h : A (e 0) 0 = 0 then
      let z := certified (A.submatrix id Fin.succ) b
      ⟨(Fin.cons 0 z.val.1, z.val.2),
        checkDual_skip A b (exchange_zero A h) _ _ z.property⟩
    else
      let C := A.submatrix e id
      let d := b ∘ e
      let z := certified (tailA C) (tailB C d)
      ⟨(back C d z.val.1, liftW C z.val.2 ∘ e.symm),
        checkDual_selected A b h _ _ z.property⟩
termination_by n _ _ _ => n

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- Rational coefficients and the rational value of the maximum loss. -/
def solve : (Fin n → ℚ) × ℚ :=
  let z := (certified p A b).val
  (z.1, padicNorm p (z.2 ⬝ᵥ b))

theorem solve_spec :
    let f := Rat.castHom ℚ_[p]
    IsGlobalMin (supResidual (A.map f) (f ∘ b)) (f ∘ (solve p A b).1) ∧
      rhoMax (A.map f) (f ∘ b) = ((solve p A b).2 : ℝ) :=
  checkDual_sound A b _ _ (certified p A b).property

#print axioms noColumns
#print axioms certified
#print axioms solve_spec
end PhdThesisLean.MaxObjective.Pivot
