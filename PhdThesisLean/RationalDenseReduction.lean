import PhdThesisLean.RationalAffineNP
import PhdThesisLean.PadicRegressionLanguage

/-!
# Sparse integral rows to dense binary rational regression

This proves the exact semantic conversion and a polynomial bound on its actual
output word. The source is the already NP-hard unary-index language. Its full
encoded length bounds both the coordinate labels and all integer magnitudes.
Every original row, including repeated and zero rows, is retained. Only an empty
row list is replaced by one zero row, with a separate affine acceptance proof.

This is the size/correctness part of the hardness bridge. No finite-machine
serializer or polynomial-time reduction is asserted here.
-/
namespace PhdThesisLean.RationalDenseReduction

open LeanNPHardness LeanNPHardness.CNF
open PadicRegressionLanguage (Row)
open scoped BigOperators Matrix
set_option backward.isDefEq.respectTransparency false

/-- Signed unit contribution at a coordinate; coordinate zero is the target. -/
def literalEntry (k : ℕ) : Literal ℕ → ℤ
  | .positive v => if v = k then 1 else 0
  | .negative v => if v = k then -1 else 0

def rowEntry (r : Row) (k : ℕ) : ℤ := (r.map (literalEntry k)).sum

def label : Literal ℕ → ℕ
  | .positive v => v
  | .negative v => v

/-- Actual four-symbol source length, including the final threshold clause. -/
def sourceLength (x : List Row × ℕ) : ℕ :=
  (PadicRegressionLanguage.unaryEncoding.encode x).length

theorem sourceLength_eq (rows : List Row) (T : ℕ) :
    sourceLength (rows,T) = (Unary.encode rows).length + T + 2 := by
  simp [sourceLength,PadicRegressionLanguage.unaryEncoding,
    PadicRegressionLanguage.instanceFormula,Unary.encode,
    Unary.encodeClause,Unary.encodeLiteral]
  omega

theorem sourceLength_pos (x : List Row × ℕ) : 0 < sourceLength x := by
  obtain ⟨rows,T⟩ := x
  rw [sourceLength_eq]
  omega

theorem literal_length (l : Literal ℕ) :
    (Unary.encodeLiteral l).length = label l + 1 := by
  cases l <;> simp [Unary.encodeLiteral,label]

theorem row_length_le (r : Row) : r.length < (Unary.encodeClause r).length := by
  have h : r.length ≤ (r.flatMap Unary.encodeLiteral).length := by
    induction r with
    | nil => simp
    | cons l r ih => simp only [List.length_cons,List.flatMap_cons,List.length_append,literal_length]; omega
  simp only [Unary.encodeClause,List.length_append,List.length_singleton]
  omega

theorem rows_length_le (rows : List Row) : rows.length ≤ (Unary.encode rows).length := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rw [Unary.encode_cons,List.length_append,List.length_cons]
    have := row_length_le r
    omega

theorem row_wire_le {r : Row} {rows : List Row} (h : r ∈ rows) :
    (Unary.encodeClause r).length ≤ (Unary.encode rows).length := by
  induction rows with
  | nil => simp at h
  | cons a rows ih =>
    rw [Unary.encode_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem literal_wire_le {l : Literal ℕ} {r : Row} (h : l ∈ r) :
    (Unary.encodeLiteral l).length ≤ (Unary.encodeClause r).length := by
  have hl : (Unary.encodeLiteral l).length ≤ (r.flatMap Unary.encodeLiteral).length := by
    induction r with
    | nil => simp at h
    | cons a r ih =>
      simp only [List.flatMap_cons,List.length_append]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega
  simp only [Unary.encodeClause,List.length_append,List.length_singleton]
  omega

theorem label_lt_source {rows : List Row} {T : ℕ} {r : Row} {l : Literal ℕ}
    (hr : r ∈ rows) (hl : l ∈ r) : label l < sourceLength (rows,T) := by
  have h1 := literal_wire_le hl
  have h2 := row_wire_le hr
  rw [literal_length] at h1
  rw [sourceLength_eq]
  omega

theorem rowEntry_bound (r : Row) (k : ℕ) : (rowEntry r k).natAbs ≤ r.length := by
  induction r with
  | nil => simp [rowEntry]
  | cons l r ih =>
    have hl : (literalEntry k l).natAbs ≤ 1 := by
      cases l <;> simp only [literalEntry] <;> split <;> norm_num
    have ha := Int.natAbs_add_le (literalEntry k l) (rowEntry r k)
    simp only [rowEntry,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- Restriction to the dense coordinates. -/
def restrict {d : ℕ} (β : ℕ → ℚ) : Fin d → ℚ := fun j => β j

/-- Zero extension supplies an unrestricted source witness. -/
def extend {d : ℕ} (β : Fin d → ℚ) : ℕ → ℚ :=
  fun j => if h : j < d then β ⟨j,h⟩ else 0

@[simp] theorem restrict_extend {d : ℕ} (β : Fin d → ℚ) : restrict (extend β) = β := by
  funext j
  simp [restrict,extend]

theorem literal_prediction {d : ℕ} (β : ℕ → ℚ) (l : Literal ℕ)
    (h : label l ≤ d) :
    (∑ j : Fin d, (literalEntry (j.val+1) l : ℚ) * β j) -
      (literalEntry 0 l : ℚ) = PadicRegressionLanguage.term β l := by
  have delta (v : ℕ) (hv : v < d) :
      (∑ j : Fin d, (if v = j.val then (1 : ℚ) else 0) * β j) = β v := by
    rw [Finset.sum_eq_single (⟨v,hv⟩ : Fin d)]
    · simp
    · intro b _ hb
      have hne : v ≠ b.val := by intro he; apply hb; exact Fin.ext he.symm
      simp [hne]
    · simp
  cases l with
  | positive v =>
    cases v with
    | zero => simp [literalEntry,PadicRegressionLanguage.term]
    | succ v =>
      have hv : v < d := by simp only [label] at h; omega
      simpa [literalEntry,PadicRegressionLanguage.term,Nat.add_comm] using delta v hv
  | negative v =>
    cases v with
    | zero => simp [literalEntry,PadicRegressionLanguage.term]
    | succ v =>
      have hv : v < d := by simp only [label] at h; omega
      have hn : (∑ j : Fin d, (if v = j.val then (-1 : ℚ) else 0) * β j) = -β v := by
        calc
          _ = -(∑ j : Fin d, (if v = j.val then (1 : ℚ) else 0) * β j) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro j _
            split <;> simp_all
          _ = _ := by rw [delta v hv]
      simpa [literalEntry,PadicRegressionLanguage.term,Nat.add_comm] using hn

theorem row_prediction {d : ℕ} (β : ℕ → ℚ) (r : Row)
    (h : ∀ l ∈ r, label l ≤ d) :
    (∑ j : Fin d, (rowEntry r (j.val+1) : ℚ) * β j) -
      (rowEntry r 0 : ℚ) = PadicRegressionLanguage.residual β r := by
  induction r with
  | nil => simp [rowEntry,PadicRegressionLanguage.residual]
  | cons l r ih =>
    have hl := literal_prediction β l (h l (by simp))
    have hr := ih (fun l hl => h l (by simp [hl]))
    simp only [rowEntry,List.map_cons,List.sum_cons,Int.cast_add,add_mul,
      Finset.sum_add_distrib,PadicRegressionLanguage.residual] at *
    linear_combination hl + hr

/-- Keep every row when there is any data. This retains intercept-pinning zeros. -/
def paddedRows : List Row → List Row
  | [] => [[]]
  | r :: rows => r :: rows

theorem paddedRows_pos (rows : List Row) : 0 < (paddedRows rows).length := by
  cases rows <;> simp [paddedRows]

theorem paddedRows_member {rows : List Row} {r : Row} (h : r ∈ paddedRows rows) :
    r = [] ∨ r ∈ rows := by
  cases rows with
  | nil => simpa [paddedRows] using h
  | cons a rows => exact Or.inr h

def design (x : List Row × ℕ) :
    Matrix (Fin (paddedRows x.1).length) (Fin (sourceLength x)) ℚ :=
  fun i j => rowEntry ((paddedRows x.1).get i) (j.val+1)

def targets (x : List Row × ℕ) : Fin (paddedRows x.1).length → ℚ :=
  fun i => rowEntry ((paddedRows x.1).get i) 0

def convert (x : List Row × ℕ) : RationalRegressionNP.Instance :=
  RationalRegressionNP.original (design x) (targets x) x.2 (paddedRows_pos x.1)

theorem design_prediction (x : List Row × ℕ) (β : ℕ → ℚ)
    (i : Fin (paddedRows x.1).length) :
    (design x *ᵥ restrict β) i - targets x i =
      PadicRegressionLanguage.residual β ((paddedRows x.1).get i) := by
  apply row_prediction
  intro l hl
  rcases paddedRows_member (List.get_mem _ i) with hz | hr
  · change l ∈ (paddedRows x.1).get i at hl
    rw [hz] at hl
    simp at hl
  · exact (label_lt_source hr hl).le

/-- Exact loss preservation, including the empty ordinary instance. -/
theorem ordinary_loss (p : ℕ) (x : List Row × ℕ) (β : ℕ → ℚ) :
    RationalWitnesses.loss p (design x) (targets x) (restrict β) =
      PadicRegressionLanguage.loss p β x.1 := by
  change (∑ i, padicNorm p ((design x *ᵥ restrict β) i - targets x i)) = _
  simp_rw [design_prediction]
  rw [← List.sum_ofFn]
  rw [List.ofFn_comp' (List.get (paddedRows x.1))
    (fun r => padicNorm p (PadicRegressionLanguage.residual β r)),List.ofFn_get]
  cases hx : x.1 with
  | nil => simp [paddedRows,PadicRegressionLanguage.loss,PadicRegressionLanguage.residual]
  | cons r rows => rfl

/-- Existing rows are preserved exactly in the affine model. -/
theorem affine_loss (p : ℕ) (x : List Row × ℕ) (β : ℕ → ℚ) (c : ℚ)
    (hne : x.1 ≠ []) :
    (∑ i, padicNorm p (targets x i - ((design x *ᵥ restrict β) i + c))) =
      PadicRegressionLanguage.affineLoss p β c x.1 := by
  have he i : targets x i - ((design x *ᵥ restrict β) i + c) =
      -(PadicRegressionLanguage.residual β ((paddedRows x.1).get i) + c) := by
    rw [← design_prediction x β i]
    ring
  simp_rw [he,padicNorm.neg]
  rw [← List.sum_ofFn]
  rw [List.ofFn_comp' (List.get (paddedRows x.1))
    (fun r => padicNorm p (PadicRegressionLanguage.residual β r + c)),List.ofFn_get]
  cases hx : x.1 with
  | nil => exact (hne hx).elim
  | cons r rows => rfl

/-- Semantic many-one correctness for the exact existing ordinary language. -/
theorem ordinary_correct (p : ℕ) [Fact p.Prime] (x : List Row × ℕ) :
    (PadicRegressionLanguage.encodedUnaryRegression p).accepts x ↔
      (RationalRegressionNP.problem p).accepts (convert x) := by
  rw [convert,RationalRegressionNP.accepts_original_iff]
  constructor
  · rintro ⟨β,hβ⟩
    exact ⟨restrict β,by simpa only [ordinary_loss] using hβ⟩
  · rintro ⟨β,hβ⟩
    exact ⟨extend β,by simpa only [← ordinary_loss,restrict_extend] using hβ⟩

/-- Semantic correctness for affine regression. Empty source instances are
always yes-instances (natural threshold); a zero intercept handles the padding. -/
theorem affine_correct (p : ℕ) [Fact p.Prime] (x : List Row × ℕ) :
    (PadicRegressionLanguage.encodedUnaryAffineRegression p).accepts x ↔
      (RationalAffineNP.problem p).accepts (convert x) := by
  rw [convert,RationalAffineNP.accepts_original_iff]
  by_cases hne : x.1 = []
  · constructor
    · intro _
      refine ⟨0,restrict (fun _ => 0),?_⟩
      have h := ordinary_loss p x (fun _ => 0)
      rw [RationalWitnesses.loss_eq_thesis] at h
      simp only [hne,PadicRegressionLanguage.loss,List.map_nil,List.sum_nil] at h
      simpa only [add_zero] using h.le.trans (Nat.cast_nonneg x.2)
    · intro _
      exact ⟨fun _ => 0,0,by simp [PadicRegressionLanguage.affineLoss,hne]⟩
  · constructor
    · rintro ⟨β,c,hβ⟩
      exact ⟨c,restrict β,by simpa only [affine_loss p x β c hne] using hβ⟩
    · rintro ⟨c,β,hβ⟩
      exact ⟨extend β,c,by simpa only [← affine_loss p x (extend β) c hne,restrict_extend] using hβ⟩

/-! ### Bounds in the original encoded source length -/

open RationalWitnessEncoding

/-- Unary labels, row count and the natural threshold are charged in the source. -/
theorem source_bounds (x : List Row × ℕ) :
    (paddedRows x.1).length ≤ sourceLength x ∧ x.2 ≤ sourceLength x := by
  obtain ⟨rows,T⟩ := x
  have hr := rows_length_le rows
  rw [sourceLength_eq]
  cases rows <;> simp only [paddedRows,List.length_nil,List.length_cons] at * <;> omega

theorem padded_row_bound (x : List Row × ℕ) (r : Row) (hr : r ∈ paddedRows x.1) :
    r.length ≤ sourceLength x := by
  rcases paddedRows_member hr with rfl | hr
  · simp
  · have h1 := row_length_le r
    have h2 := row_wire_le hr
    have he := sourceLength_eq x.1 x.2
    change sourceLength x = _ at he
    rw [he]
    omega

theorem entry_bound (x : List Row × ℕ) (r : Row) (hr : r ∈ paddedRows x.1) (k : ℕ) :
    (rowEntry r k).natAbs ≤ sourceLength x :=
  (rowEntry_bound r k).trans (padded_row_bound x r hr)

theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr n.lt_two_pow_self

/-- Exact rational serialization includes the sign, both frames and denominator. -/
theorem int_wire_bound (z : ℤ) (N : ℕ) (h : z.natAbs ≤ N) :
    (encodeRat (z : ℚ)).length ≤ 2*N+5 := by
  rw [encodeRat_length]
  simp only [RationalWitnessBounds.ratBits,Rat.num_intCast,Rat.den_intCast]
  have := (size_le_self z.natAbs).trans h
  norm_num
  omega

theorem data_wire_bound (x : List Row × ℕ) (q : ℚ)
    (hq : q ∈ inputEntries (design x) (targets x)) :
    (encodeRat q).length ≤ 2*sourceLength x+5 := by
  obtain ⟨r,hr,hq⟩ := List.mem_flatten.mp hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  rcases List.mem_cons.mp hq with rfl | hq
  · exact int_wire_bound _ _ (entry_bound x _ (List.get_mem _ i) 0)
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
    exact int_wire_bound _ _ (entry_bound x _ (List.get_mem _ i) (j.val+1))

theorem encoded_list_bound (qs : List ℚ) (N : ℕ)
    (h : ∀ q ∈ qs, (encodeRat q).length ≤ 2*N+5) :
    (encodeRats qs).length ≤ qs.length*(2*N+7)+1 := by
  have hs : (qs.flatMap encodeRat).length ≤ qs.length*(2*N+5) := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have hq := h q (by simp)
      have ht := ih (fun q hq => h q (by simp [hq]))
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      nlinarith
  have hn := size_le_self qs.length
  simp only [encodeRats,List.length_append,BinaryNatLists.encodeNat_length,BinaryNatLists.natWireSize,
    BinaryNatLists.encodeNat_length_eq_size]
  nlinarith

/-- A cubic bound on the actual dense binary word in the original unary-source
length. This includes both dimensions, every zero entry, signs, denominators,
list counts, the rational threshold and the empty-source padding. -/
theorem convert_length (x : List Row × ℕ) :
    (convert x).val.length ≤
      2*sourceLength x^3+9*sourceLength x^2+13*sourceLength x+8 := by
  let N := sourceLength x
  let r := (paddedRows x.1).length
  have hr : r ≤ N := (source_bounds x).1
  have ht : x.2 ≤ N := (source_bounds x).2
  have hd := encoded_list_bound (inputEntries (design x) (targets x)) N (data_wire_bound x)
  rw [inputEntries_length] at hd
  have hb : (encodeRat (x.2 : ℚ)).length ≤ 2*N+5 := by
    exact_mod_cast int_wire_bound (x.2 : ℤ) N (by simpa using ht)
  have hrsize := size_le_self r
  have hNsize := size_le_self N
  have hprod : r*(N+1)*(2*N+7) ≤ N*(N+1)*(2*N+7) := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)
  change (encodeInput (design x) (targets x) x.2).length ≤ _
  simp only [encodeInput,List.length_append,BinaryNatLists.encodeNat_length,BinaryNatLists.natWireSize,
    BinaryNatLists.encodeNat_length_eq_size]
  change 2*r.size+1+(2*N.size+1)+(encodeRats (inputEntries (design x) (targets x))).length+
    (encodeRat (x.2 : ℚ)).length ≤ 2*N^3+9*N^2+13*N+8
  change (encodeRats (inputEntries (design x) (targets x))).length ≤ r*(N+1)*(2*N+7)+1 at hd
  nlinarith

#print axioms ordinary_loss
#print axioms affine_loss
#print axioms ordinary_correct
#print axioms affine_correct
#print axioms convert_length

end PhdThesisLean.RationalDenseReduction
