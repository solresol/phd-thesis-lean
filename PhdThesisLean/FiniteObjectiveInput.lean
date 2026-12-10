import PhdThesisLean.CircuitBinaryCNF
import PhdThesisLean.RationalWitnessEncoding

/-!
Explicit finite truth tables and canonical binary input for rational-domain
threshold compilation. Every predicate is data, not an unencoded oracle.
These are representation, semantics and size theorems, not machine-time bounds.
-/
namespace PhdThesisLean.FiniteObjectiveInput
open LeanNPHardness CircuitBinaryCNF RationalWitnessEncoding
set_option backward.isDefEq.respectTransparency false

/-- A finite table lists the tuples with value true. Duplicate rows have no
semantic multiplicity; duplicate predicate occurrences still contribute. -/
structure Predicate (n : ℕ) where
  coordinates : List (Fin n)
  trueRows : List (List ℚ)
  deriving DecidableEq

def Predicate.toCost {n : ℕ} (p : Predicate n) : RationalDomainCNF.Cost n :=
  ⟨p.coordinates, fun xs => decide (xs ∈ p.trueRows)⟩

@[simp] theorem Predicate.value {n : ℕ} (p : Predicate n) (x : Fin n → ℚ) :
    p.toCost.value x = true ↔ p.coordinates.map x ∈ p.trueRows := by
  simp [toCost, RationalDomainCNF.Cost.value]

/-- All length-k tuples from a supplied palette, including the empty tuple. -/
def tuples (palette : List ℚ) : ℕ → List (List ℚ)
  | 0 => [[]]
  | k+1 => palette.flatMap fun v => (tuples palette k).map (v :: ·)

@[simp] theorem mem_tuples (palette : List ℚ) (k : ℕ) (xs : List ℚ) :
    xs ∈ tuples palette k ↔ xs.length = k ∧ ∀ v ∈ xs, v ∈ palette := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [tuples]
  | succ k ih =>
    cases xs with
    | nil => simp [tuples]
    | cons x xs => simp [tuples, ih, and_assoc, and_left_comm]

@[simp] theorem tuples_length (palette : List ℚ) (k : ℕ) :
    (tuples palette k).length = palette.length^k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih => simp [tuples, List.length_flatMap, ih, pow_succ, Nat.mul_comm]

/-- Materialize an arbitrary supplied predicate on the finite relevant palette. -/
def tabulate {n : ℕ} (palette : List ℚ) (p : RationalDomainCNF.Cost n) : Predicate n :=
  ⟨p.coordinates, (tuples palette p.coordinates.length).filter p.table⟩

theorem tabulate_correct {n : ℕ} (palette : List ℚ) (p : RationalDomainCNF.Cost n)
    (x : Fin n → ℚ) (hx : ∀ i, x i ∈ palette) :
    (tabulate palette p).toCost.value x = p.value x := by
  simp [tabulate, Predicate.toCost, RationalDomainCNF.Cost.value, hx]

theorem tabulate_rows {n : ℕ} (palette : List ℚ) (p : RationalDomainCNF.Cost n) :
    (tabulate palette p).trueRows.length ≤ palette.length^p.coordinates.length := by
  exact (List.length_filter_le _ _).trans_eq (tuples_length _ _)

theorem tabulate_cost {n : ℕ} (D : Fin n → List ℚ)
    (ps : List (RationalDomainCNF.Cost n)) (x : RationalDomainCNF.Assignment D) :
    RationalDomainCNF.cost ((ps.map (tabulate (RationalDomainCNF.alphabet D))).map
      Predicate.toCost) (fun i => (x i).val) =
      RationalDomainCNF.cost ps (fun i => (x i).val) := by
  unfold RationalDomainCNF.cost
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg Bool.toNat (tabulate_correct _ p _
    (fun i => (RationalDomainCNF.mem_alphabet D _).mpr ⟨i, (x i).property⟩))

/-- Coordinate indices are range-checked against the declared domain count. -/
def encodeIndex {n : ℕ} (i : Fin n) : List Bool := BinaryNatLists.encodeNat i.val

def decodeIndex (n : ℕ) (bits : List Bool) : Option (Fin n × List Bool) := do
  let (i, tail) ← BinaryNatLists.decodeNatPrefix bits
  if h : i < n then some (⟨i,h⟩, tail) else none

@[simp] theorem index_roundtrip {n : ℕ} (i : Fin n) (tail : List Bool) :
    decodeIndex n (encodeIndex i ++ tail) = some (i,tail) := by
  simp [decodeIndex, encodeIndex, i.isLt]

def Predicate.encode {n : ℕ} (p : Predicate n) : List Bool :=
  encodeList encodeIndex p.coordinates ++ encodeList encodeRats p.trueRows

def decodePredicate (n : ℕ) (bits : List Bool) : Option (Predicate n × List Bool) := do
  let (cs, tail) ← decodeList (decodeIndex n) bits
  let (rs, rest) ← decodeList decodeRatsPrefix tail
  pure (⟨cs,rs⟩,rest)

@[simp] theorem predicate_roundtrip {n : ℕ} (p : Predicate n) (tail : List Bool) :
    decodePredicate n (p.encode ++ tail) = some (p,tail) := by
  have hc := decodeList_roundtrip encodeIndex (decodeIndex n) index_roundtrip
  have hr := decodeList_roundtrip encodeRats decodeRatsPrefix decodeRatsPrefix_encode_append
  simp [decodePredicate, Predicate.encode, List.append_assoc, hc, hr]

/-- Listed domains determine the number of coordinates. The additive rational
constant is retained although it does not affect the threshold cost count. -/
structure Input where
  domains : List (List ℚ)
  predicates : List (Predicate domains.length)
  constant : ℚ
  threshold : ℕ
  deriving DecidableEq

def Input.domain (I : Input) : Fin I.domains.length → List ℚ := fun i => I.domains[i]

def Input.costs (I : Input) : List (RationalDomainCNF.Cost I.domains.length) :=
  I.predicates.map Predicate.toCost

def Input.objective (I : Input) (x : Fin I.domains.length → ℚ) : ℚ :=
  I.constant + RationalDomainCNF.cost I.costs x

def Input.encode (I : Input) : List Bool :=
  encodeList encodeRats I.domains ++ encodeList Predicate.encode I.predicates ++
    encodeRat I.constant ++ BinaryNatLists.encodeNat I.threshold

def decodeRaw (bits : List Bool) : Option Input := do
  let (ds, tail) ← decodeList decodeRatsPrefix bits
  let (ps, tail) ← decodeList (decodePredicate ds.length) tail
  let (c, tail) ← decodeRatPrefix tail
  let (t, rest) ← BinaryNatLists.decodeNatPrefix tail
  if rest = [] then some ⟨ds, ps, c, t⟩ else none

@[simp] theorem decodeRaw_encode (I : Input) : decodeRaw I.encode = some I := by
  have hd := decodeList_roundtrip encodeRats decodeRatsPrefix decodeRatsPrefix_encode_append
  have hp := decodeList_roundtrip Predicate.encode (decodePredicate I.domains.length)
    predicate_roundtrip
  have ht := BinaryNatLists.decodeNatPrefix_encodeNat_append I.threshold []
  simp only [List.append_nil] at ht
  simp [decodeRaw, Input.encode, List.append_assoc, hd, hp, ht]

/-- Canonical acceptance rejects trailing data, unreduced rational spellings,
noncanonical number frames and all out-of-range coordinate references. -/
def decode (bits : List Bool) : Option Input := do
  let I ← decodeRaw bits
  if I.encode = bits then some I else none

@[simp] theorem decode_encode (I : Input) : decode I.encode = some I := by simp [decode]

theorem decode_eq_some_iff (bits : List Bool) (I : Input) :
    decode bits = some I ↔ bits = I.encode := by
  constructor
  · intro h
    unfold decode at h
    cases hd : decodeRaw bits with
    | none => simp [hd] at h
    | some J =>
      by_cases he : J.encode = bits
      · have hj : J = I := by simpa [hd, he] using h
        exact hj ▸ he.symm
      · simp [hd, he] at h
  · rintro rfl; exact decode_encode I

theorem encode_injective : Function.Injective Input.encode := by
  intro I J h
  have := congrArg decode h
  simpa using this

/-- The entire compiler is now an executable function on finite binary words.
No finite-machine cost is asserted for evaluating this Lean function. -/
def compile (q : ℕ) (bits : List Bool) : Option (List Bool) := do
  let I ← decode bits
  pure (rationalFormula I.domain q I.costs I.threshold).encode

@[simp] theorem compile_encode (q : ℕ) (I : Input) :
    compile q I.encode = some (rationalFormula I.domain q I.costs I.threshold).encode := by
  simp [compile]

theorem objective_threshold (I : Input) (x : Fin I.domains.length → ℚ) :
    I.objective x ≤ I.constant + I.threshold ↔
      RationalDomainCNF.cost I.costs x ≤ I.threshold := by
  simp [Input.objective]

/-- Exact counts from serialized finite data, with the thesis's linear CNF
size bounds and the previously established complete binary output bound. -/
theorem compile_correct (I : Input) (q a : ℕ)
    (hq : (Finset.univ.biUnion fun i => (I.domain i).toFinset).card ≤ q)
    (ha : ∀ p ∈ I.predicates, p.coordinates.length ≤ a) :
    let f := rationalFormula I.domain q I.costs I.threshold
    let H := (4*2^(max q (a*q))+23)*(I.domains.length+I.predicates.length)+11
    compile q I.encode = some f.encode ∧
    CircuitBinaryCNF.decode f.encode = some f ∧
    f.varCount ≤ I.domains.length*q+H ∧ f.clauses.length ≤ 4*H+1 ∧
    (∀ cl ∈ f.clauses, cl.length ≤ 3) ∧
    f.encode.length ≤ 2*(I.domains.length*q+H).size + 2*(4*H+1).size + 2 +
      (4*H+1)*(6*(I.domains.length*q+H).size+13) ∧
    Nat.card {w : Fin f.varCount → Bool // CountingCircuitCNF.Satisfies f.clauses w} =
      Nat.card {x : RationalDomainCNF.Assignment I.domain //
        I.objective (fun i => (x i).val) ≤ I.constant+I.threshold} := by
  have h := rational_binary_cnf I.domain q a hq I.costs (by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact ha r hr) I.threshold
  simp only [show I.costs.length = I.predicates.length from List.length_map ..] at h
  refine ⟨compile_encode q I, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  simpa only [objective_threshold] using h.2.2.2.2.2

/-- Complete framing cost for a finite list. -/
theorem list_length {α : Type} (enc : α → List Bool) (xs : List α) :
    (encodeList enc xs).length = 2*xs.length.size+1+(xs.map fun x => (enc x).length).sum := by
  simp [encodeList, List.length_flatMap, BinaryNatLists.encodeNat_length_eq_size,
    BinaryNatLists.natWireSize]

/-- Signs, rational denominators, tuple lengths and coordinate indices all count. -/
theorem predicate_length {n : ℕ} (p : Predicate n) :
    p.encode.length = 2*p.coordinates.length.size+1 +
      (p.coordinates.map fun i => 2*i.val.size+1).sum +
      (2*p.trueRows.length.size+1 + (p.trueRows.map fun row =>
        2*row.length.size+1+(row.map fun v => 2*RationalWitnessBounds.ratBits v+3).sum).sum) := by
  simp [Predicate.encode, list_length, encodeIndex, encodeRats_length,
    BinaryNatLists.encodeNat_length_eq_size, BinaryNatLists.natWireSize]

theorem input_length (I : Input) :
    I.encode.length = 2*I.domains.length.size+1 +
      (I.domains.map fun ds => (encodeRats ds).length).sum +
      (2*I.predicates.length.size+1 + (I.predicates.map fun p => p.encode.length).sum) +
      (2*RationalWitnessBounds.ratBits I.constant+3) + (2*I.threshold.size+1) := by
  simp [Input.encode, list_length, encodeRat_length, Nat.add_assoc,
    BinaryNatLists.encodeNat_length_eq_size, BinaryNatLists.natWireSize]

/-- Even empty entries pay their list frame; n and m are bounded by input bits. -/
theorem list_count_le {α : Type} (enc : α → List Bool) (xs : List α)
    (h : ∀ x ∈ xs, 1 ≤ (enc x).length) : xs.length ≤ (encodeList enc xs).length := by
  have hs : xs.length ≤ (xs.map fun x => (enc x).length).sum := by
    calc
      xs.length = (xs.map fun _ => 1).sum := by simp
      _ ≤ _ := List.sum_le_sum h
  rw [list_length]
  omega

theorem input_counts_le (I : Input) :
    I.domains.length + I.predicates.length ≤ I.encode.length := by
  have hd := list_count_le encodeRats I.domains (by
    intro ds _
    rw [encodeRats_length]
    omega)
  have hp := list_count_le Predicate.encode I.predicates (by
    intro p _
    rw [predicate_length]
    omega)
  simp only [Input.encode, List.length_append]
  omega

/-- The finite table is bounded by q^arity; q+1 handles q=0 uniformly. -/
theorem tabulate_rows_bound {n : ℕ} (palette : List ℚ) (p : RationalDomainCNF.Cost n)
    (q a : ℕ) (hq : palette.length ≤ q) (ha : p.coordinates.length ≤ a) :
    (tabulate palette p).trueRows.length ≤ (q+1)^a := by
  calc
    _ ≤ palette.length^p.coordinates.length := tabulate_rows palette p
    _ ≤ (q+1)^p.coordinates.length := Nat.pow_le_pow_left (by omega) _
    _ ≤ (q+1)^a := Nat.pow_le_pow_right (by omega) ha

/-- Turning a function predicate into finite data preserves all threshold counts
on the original domain product. This is a representation bridge, not a claim
that an arbitrary Lean function can be evaluated within a machine-time bound. -/
theorem tabulate_count {n : ℕ} (D : Fin n → List ℚ)
    (ps : List (RationalDomainCNF.Cost n)) (t : ℕ) :
    Nat.card {x : RationalDomainCNF.Assignment D //
      RationalDomainCNF.cost ((ps.map (tabulate (RationalDomainCNF.alphabet D))).map
        Predicate.toCost) (fun i => (x i).val) ≤ t} =
    Nat.card {x : RationalDomainCNF.Assignment D //
      RationalDomainCNF.cost ps (fun i => (x i).val) ≤ t} := by
  simp only [tabulate_cost]

/-- The actual emitted word has polynomial length in the complete input word,
for fixed q,a. This output-size result does not assert compiler runtime. -/
theorem compile_output_length (I : Input) (q a : ℕ)
    (hq : (Finset.univ.biUnion fun i => (I.domain i).toFinset).card ≤ q)
    (ha : ∀ p ∈ I.predicates, p.coordinates.length ≤ a) :
    let K := q+4*(4*2^(max q (a*q))+23)+45
    (rationalFormula I.domain q I.costs I.threshold).encode.length ≤
      (6*K^2+17*K+2)*(I.encode.length+1)^2 := by
  let c := 4*2^(max q (a*q))+23
  let K := q+4*c+45
  let L := I.encode.length
  let f := rationalFormula I.domain q I.costs I.threshold
  have h := compile_correct I q a hq ha
  have hn := h.2.2.1
  have hm := h.2.2.2.1
  have hc : I.domains.length+I.predicates.length ≤ L := input_counts_le I
  have hn' : f.varCount ≤ K*(L+1) := by
    have h1 := Nat.mul_le_mul_right c hc
    have h2 := Nat.mul_le_mul_right q (show I.domains.length ≤ L by omega)
    change f.varCount ≤ I.domains.length*q+c*(I.domains.length+I.predicates.length)+11 at hn
    dsimp [K]
    nlinarith
  have hm' : f.clauses.length ≤ K*(L+1) := by
    have h1 := Nat.mul_le_mul_right c hc
    change f.clauses.length ≤ 4*(c*(I.domains.length+I.predicates.length)+11)+1 at hm
    dsimp [K]
    nlinarith
  have hsN : f.varCount.size ≤ K*(L+1) :=
    (Nat.size_le.mpr f.varCount.lt_two_pow_self).trans hn'
  have hsM : f.clauses.length.size ≤ K*(L+1) :=
    (Nat.size_le.mpr f.clauses.length.lt_two_pow_self).trans hm'
  have he := CircuitBinaryCNF.encode_length f h.2.2.2.2.1
  have hp := Nat.mul_le_mul hm'
    (show 6*f.varCount.size+13 ≤ 6*(K*(L+1))+13 by omega)
  have hl : L+1 ≤ (L+1)^2 := by nlinarith
  have hk := Nat.mul_le_mul_left (17*K) hl
  change f.encode.length ≤ (6*K^2+17*K+2)*(L+1)^2
  nlinarith

end PhdThesisLean.FiniteObjectiveInput
