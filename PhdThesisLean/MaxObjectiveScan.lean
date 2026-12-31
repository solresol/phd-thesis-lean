import PhdThesisLean.MaxObjectivePivot

namespace PhdThesisLean.MaxObjective.Pivot
open Matrix
variable {m n p : ℕ}

def scan {ι : Type} (f : ι → ℚ) (a : ι) : List ι → ι
  | [] => a
  | i :: l => scan f (if f a < f i then i else a) l

theorem scan_spec {ι : Type} (f : ι → ℚ) (a : ι) (l : List ι) :
    f a ≤ f (scan f a l) ∧ ∀ i ∈ l, f i ≤ f (scan f a l) := by
  induction l generalizing a with
  | nil => simp [scan]
  | cons i l ih =>
    rw [scan]
    obtain ⟨h, t⟩ := ih (if f a < f i then i else a)
    have h' : max (f a) (f i) ≤ f (if f a < f i then i else a) := by
      split <;> grind
    obtain ⟨ha, hi⟩ := max_le_iff.mp (h'.trans h)
    exact ⟨ha, fun j hj => (List.mem_cons.mp hj).elim (fun e => e.symm ▸ hi) (t j)⟩

variable (A : Matrix (Fin (m+1)) (Fin (n+1)) ℚ) (b : Fin (m+1) → ℚ)

def exchange (p : ℕ) : Equiv.Perm (Fin (m+1)) :=
  Equiv.swap 0 (scan (fun i => padicNorm p (A i 0)) 0 (List.finRange (m+1)))

theorem exchange_max (i : Fin (m+1)) :
    padicNorm p (A i 0) ≤ padicNorm p (A (exchange A p 0) 0) := by
  rw [exchange, Equiv.swap_apply_left]
  exact (scan_spec (fun k => padicNorm p (A k 0)) 0 (List.finRange (m+1))).2 i (by simp)

theorem checkDual_rows (e : Equiv.Perm (Fin (m+1))) (x : Fin (n+1) → ℚ)
    (w : Fin (m+1) → ℚ)
    (ok : checkDual p (A.submatrix e id) (b ∘ e) x w = true) :
    checkDual p A b x (w ∘ e.symm) = true := by
  simp only [checkDual, decide_eq_true_eq] at ok ⊢
  have pair (v : Fin (m+1) → ℚ) : (w ∘ e.symm) ⬝ᵥ v = w ⬝ᵥ (v ∘ e) := by
    unfold dotProduct
    rw [← Equiv.sum_comp e (fun i => (w ∘ e.symm) i * v i)]
    simp
  refine ⟨fun j => ?_, fun i => ok.2.1 (e.symm i), fun i => ?_⟩
  · change (w ∘ e.symm) ⬝ᵥ (fun i => A i j) = 0
    rw [pair]
    exact ok.1 j
  · rw [pair]
    obtain ⟨k, rfl⟩ := e.surjective i
    exact ok.2.2 k

theorem checkDual_skip (h : ∀ i, A i 0 = 0) (x : Fin n → ℚ) (w : Fin (m+1) → ℚ)
    (ok : checkDual p (A.submatrix id Fin.succ) b x w = true) :
    checkDual p A b (Fin.cons 0 x) w = true := by
  simp only [checkDual, decide_eq_true_eq] at ok ⊢
  refine ⟨?_, ok.2.1, fun i => ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simp [vecMul, dotProduct, h]
    | succ j => exact ok.1 j
  · simpa only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mul_zero, zero_add, submatrix_apply, id_eq] using ok.2.2 i

variable [Fact p.Prime]

theorem exchange_zero (h : A (exchange A p 0) 0 = 0) (i : Fin (m+1)) :
    A i 0 = 0 := by
  have hi := exchange_max (p := p) A i
  rw [h, padicNorm.zero] at hi
  by_contra hn
  exact padicNorm.nonzero hn (le_antisymm hi (padicNorm.nonneg _))

/-- The nonzero branch requires only the test on the selected entry. -/
theorem checkDual_selected (h : A (exchange A p 0) 0 ≠ 0)
    (x : Fin n → ℚ) (w : Fin m → ℚ) :
    let e := exchange A p
    let C := A.submatrix e id
    checkDual p (tailA C) (tailB C (b ∘ e)) x w = true →
    checkDual p A b (back C (b ∘ e) x) (liftW C w ∘ e.symm) = true := by
  intro e C ok
  apply checkDual_rows A b e
  exact checkDual_lift C (b ∘ e) x w h (fun i => exchange_max A (e i.succ)) ok

#print axioms exchange_max
#print axioms exchange_zero
#print axioms checkDual_rows
#print axioms checkDual_skip
#print axioms checkDual_selected
end PhdThesisLean.MaxObjective.Pivot
