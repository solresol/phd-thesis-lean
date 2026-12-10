import PhdThesisLean.RationalDomainCNF
import LeanNPHardness.BinaryNatLists

/-!
Executable consecutive circuit numbering and a canonical binary CNF codec.
The variable-count header retains unused variables, hence assignment counts.
Theorems below concern representation, semantics and bit length; compiler
machine runtime and access to encoded predicate tables remain separate.
-/
namespace PhdThesisLean.CircuitBinaryCNF
open CountingCircuitCNF LeanNPHardness
set_option backward.isDefEq.respectTransparency false

/-- Extend a supplied numbering by assigning the fresh gate the next index. -/
def extend {α : Type} {n : ℕ} (e : α ≃ Fin n) : Option α ≃ Fin (n+1) :=
  (Equiv.optionCongr e).trans finSuccEquivLast.symm

@[simp] theorem extend_some {α : Type} {n : ℕ} (e : α ≃ Fin n) (a : α) :
    (extend e (some a)).val = (e a).val := by simp [extend]

@[simp] theorem extend_none {α : Type} {n : ℕ} (e : α ≃ Fin n) :
    (extend e none).val = n := by simp [extend]

/-- Original inputs keep their indices; gates are numbered in creation order.
No choice of a finite enumeration is used. -/
def numbering {α : Type} (c : Circuit α) {n : ℕ} (e : α ≃ Fin n) :
    c.Wires ≃ Fin (n+c.gates) :=
  match c with
  | .nil => e
  | .cons _ rest =>
    (numbering rest (extend e)).trans (finCongr (by simp [Circuit.gates]; omega))

@[simp] theorem numbering_input {α : Type} (c : Circuit α) {n : ℕ}
    (e : α ≃ Fin n) (a : α) : (numbering c e (c.input a)).val = (e a).val := by
  induction c generalizing n with
  | nil => rfl
  | cons g rest ih =>
    change (numbering rest (extend e) (rest.input (some a))).val = (e a).val
    exact (ih (extend e) (some a)).trans (extend_some e a)

/-- The actual executable CNF, with a supplied executable input numbering. -/
def numbered {α : Type} (c : Circuit α) {n : ℕ} (e : α ≃ Fin n)
    (out : c.Wires) : CNF (Fin (n+c.gates)) :=
  rename (c.accepting out) (numbering c e)

@[simp] theorem numbered_length {α : Type} (c : Circuit α) {n : ℕ}
    (e : α ≃ Fin n) (out : c.Wires) : (numbered c e out).length = 4*c.gates+1 := by
  simp [numbered, rename]

theorem numbered_width {α : Type} (c : Circuit α) {n : ℕ}
    (e : α ≃ Fin n) (out : c.Wires) :
    ∀ cl ∈ numbered c e out, cl.length ≤ 3 := by
  intro cl hc
  obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hc
  simpa using c.accepting_width out old ho

/-- Exact preservation, including unused input bits. -/
def numberedEquiv {α : Type} (c : Circuit α) {n : ℕ}
    (e : α ≃ Fin n) (out : c.Wires) :
    {x : α → Bool // c.eval x out = true} ≃
    {w : Fin (n+c.gates) → Bool // Satisfies (numbered c e out) w} :=
  (c.acceptingEquiv out).trans (renameEquiv (c.accepting out) (numbering c e))

theorem numbered_count {α : Type} (c : Circuit α) {n : ℕ}
    (e : α ≃ Fin n) (out : c.Wires) :
    Nat.card {w : Fin (n+c.gates) → Bool // Satisfies (numbered c e out) w} =
      Nat.card {x : α → Bool // c.eval x out = true} :=
  Nat.card_congr (numberedEquiv c e out).symm

/-- Generic length-framed list codec. All lengths and identifiers are binary. -/
def encodeList {α : Type} (enc : α → List Bool) (xs : List α) : List Bool :=
  BinaryNatLists.encodeNat xs.length ++ xs.flatMap enc

def readList {α : Type} (dec : List Bool → Option (α × List Bool)) :
    ℕ → List Bool → Option (List α × List Bool)
  | 0, bits => some ([], bits)
  | k+1, bits => do
    let (a, tail) ← dec bits
    let (as, rest) ← readList dec k tail
    pure (a :: as, rest)

def decodeList {α : Type} (dec : List Bool → Option (α × List Bool))
    (bits : List Bool) : Option (List α × List Bool) := do
  let (k, tail) ← BinaryNatLists.decodeNatPrefix bits
  readList dec k tail

theorem readList_roundtrip {α : Type} (enc : α → List Bool)
    (dec : List Bool → Option (α × List Bool))
    (h : ∀ a tail, dec (enc a ++ tail) = some (a, tail))
    (xs : List α) (tail : List Bool) :
    readList dec xs.length (xs.flatMap enc ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [readList, List.append_assoc, h, ih]

theorem decodeList_roundtrip {α : Type} (enc : α → List Bool)
    (dec : List Bool → Option (α × List Bool))
    (h : ∀ a tail, dec (enc a ++ tail) = some (a, tail))
    (xs : List α) (tail : List Bool) :
    decodeList dec (encodeList enc xs ++ tail) = some (xs, tail) := by
  simp [decodeList, encodeList, List.append_assoc, readList_roundtrip enc dec h]

def encodeLiteral {n : ℕ} (l : Literal (Fin n)) : List Bool :=
  l.2 :: BinaryNatLists.encodeNat l.1.val

/-- Reject out-of-range variable references, including every reference for n=0. -/
def decodeLiteral (n : ℕ) : List Bool → Option (Literal (Fin n) × List Bool)
  | [] => none
  | sign :: bits => do
    let (v, tail) ← BinaryNatLists.decodeNatPrefix bits
    if h : v < n then some ((⟨v, h⟩, sign), tail) else none

@[simp] theorem literal_roundtrip {n : ℕ} (l : Literal (Fin n)) (tail : List Bool) :
    decodeLiteral n (encodeLiteral l ++ tail) = some (l, tail) := by
  simp [decodeLiteral, encodeLiteral, l.1.isLt]

/-- Keep the declared variable count even if no clause mentions some variables. -/
structure Formula where
  varCount : ℕ
  clauses : CNF (Fin varCount)
  deriving DecidableEq

def Formula.encode (f : Formula) : List Bool :=
  BinaryNatLists.encodeNat f.varCount ++ encodeList (encodeList encodeLiteral) f.clauses

def decodeRaw (bits : List Bool) : Option Formula := do
  let (n, tail) ← BinaryNatLists.decodeNatPrefix bits
  let (cs, rest) ← decodeList (decodeList (decodeLiteral n)) tail
  if rest = [] then some ⟨n, cs⟩ else none

@[simp] theorem decodeRaw_encode (f : Formula) : decodeRaw f.encode = some f := by
  have hc := decodeList_roundtrip encodeLiteral (decodeLiteral f.varCount) literal_roundtrip
  have hf := decodeList_roundtrip (encodeList encodeLiteral)
    (decodeList (decodeLiteral f.varCount)) hc f.clauses []
  simp only [List.append_nil] at hf
  simp [decodeRaw, Formula.encode, hf]

/-- Require the canonical encoding: reject trailing bits and noncanonical naturals. -/
def decode (bits : List Bool) : Option Formula := do
  let f ← decodeRaw bits
  if f.encode = bits then some f else none

@[simp] theorem decode_encode (f : Formula) : decode f.encode = some f := by simp [decode]

theorem decode_eq_some_iff (bits : List Bool) (f : Formula) :
    decode bits = some f ↔ bits = f.encode := by
  constructor
  · intro h
    unfold decode at h
    cases hd : decodeRaw bits with
    | none => simp [hd] at h
    | some g =>
      by_cases he : g.encode = bits
      · have hg : g = f := by simpa [hd, he] using h
        exact hg ▸ he.symm
      · simp [hd, he] at h
  · rintro rfl; exact decode_encode f

theorem encode_injective : Function.Injective Formula.encode := by
  intro f g h
  have := congrArg decode h
  simpa using this

/-- Literal size includes the sign and the self-delimiting identifier frame. -/
theorem literal_length {n : ℕ} (l : Literal (Fin n)) :
    (encodeLiteral l).length ≤ 2*n.size+2 := by
  have h := Nat.size_le_size (Nat.le_of_lt l.1.isLt)
  simp only [encodeLiteral, List.length_cons, BinaryNatLists.encodeNat_length, BinaryNatLists.encodeNat_length_eq_size,
    BinaryNatLists.natWireSize]
  omega

theorem encodeList_length_le {α : Type} (enc : α → List Bool) (xs : List α)
    (b : ℕ) (h : ∀ x ∈ xs, (enc x).length ≤ b) :
    (encodeList enc xs).length ≤ 2*xs.length.size+1+xs.length*b := by
  have hs : (xs.map (fun x => (enc x).length)).sum ≤ xs.length*b := by
    calc
      _ ≤ (xs.map (fun _ => b)).sum := List.sum_le_sum h
      _ = _ := by simp
  simp only [encodeList, List.length_append, BinaryNatLists.encodeNat_length, BinaryNatLists.encodeNat_length_eq_size,
    BinaryNatLists.natWireSize, List.length_flatMap]
  omega

/-- Actual binary output length: O(M log(N+1)+log(M+1)+log(N+1)) for 3-CNF.
The header is essential for counting unused variables. -/
theorem encode_length (f : Formula) (hw : ∀ cl ∈ f.clauses, cl.length ≤ 3) :
    f.encode.length ≤ 2*f.varCount.size + 2*f.clauses.length.size + 2 +
      f.clauses.length*(6*f.varCount.size+13) := by
  have hc : ∀ cl ∈ f.clauses, (encodeList encodeLiteral cl).length ≤ 6*f.varCount.size+13 := by
    intro cl hcl
    have h := encodeList_length_le encodeLiteral cl (2*f.varCount.size+2)
      (fun l _ => literal_length l)
    have hs := Nat.size_le_size (hw cl hcl)
    have hm := Nat.mul_le_mul_right (2*f.varCount.size+2) (hw cl hcl)
    have h3 : Nat.size 3 = 2 := by decide
    nlinarith
  have h := encodeList_length_le (encodeList encodeLiteral) f.clauses _ hc
  simp only [Formula.encode, List.length_append, BinaryNatLists.encodeNat_length, BinaryNatLists.encodeNat_length_eq_size,
    BinaryNatLists.natWireSize]
  omega

theorem encode_length_mono (f : Formula) (hw : ∀ cl ∈ f.clauses, cl.length ≤ 3)
    (N M : ℕ) (hN : f.varCount ≤ N) (hM : f.clauses.length ≤ M) :
    f.encode.length ≤ 2*N.size+2*M.size+2+M*(6*N.size+13) := by
  have hn := Nat.size_le_size hN
  have hm := Nat.size_le_size hM
  have hp := Nat.mul_le_mul hM (show 6*f.varCount.size+13 ≤ 6*N.size+13 by omega)
  have h := encode_length f hw
  omega

/-- Binary formula for the original rational-domain threshold instance.
The row-major product numbering is executable, even when n or q is zero. -/
def rationalFormula {n : ℕ} (D : Fin n → List ℚ) (q : ℕ)
    (ps : List (RationalDomainCNF.Cost n)) (t : ℕ) : Formula :=
  let test := RationalDomainCNF.encoding D q ps t
  ⟨n*q+test.circuit.gates, numbered test.circuit finProdFinEquiv test.output⟩

/-- A concrete canonical binary output, exact counts and the linear variable
and clause bounds, plus its charged bit length. This is a representation
result; no machine-time theorem or external counter assumption is used. -/
theorem rational_binary_cnf {n : ℕ} (D : Fin n → List ℚ) (q a : ℕ)
    (hq : (Finset.univ.biUnion fun i => (D i).toFinset).card ≤ q)
    (ps : List (RationalDomainCNF.Cost n))
    (ha : ∀ p ∈ ps, p.coordinates.length ≤ a) (t : ℕ) :
    let f := rationalFormula D q ps t
    let H := (4*2^(max q (a*q))+23)*(n+ps.length)+11
    decode f.encode = some f ∧
    f.varCount ≤ n*q+H ∧ f.clauses.length ≤ 4*H+1 ∧
    (∀ cl ∈ f.clauses, cl.length ≤ 3) ∧
    f.encode.length ≤ 2*(n*q+H).size + 2*(4*H+1).size + 2 +
      (4*H+1)*(6*(n*q+H).size+13) ∧
    Nat.card {w : Fin f.varCount → Bool // Satisfies f.clauses w} =
      Nat.card {x : RationalDomainCNF.Assignment D //
        RationalDomainCNF.cost ps (fun i => (x i).val) ≤ t} := by
  dsimp only
  let test := RationalDomainCNF.encoding D q ps t
  have old := RationalDomainCNF.rational_cnf D q a hq ps ha t
  have hn : (rationalFormula D q ps t).varCount ≤
      n*q+(4*2^(max q (a*q))+23)*(n+ps.length)+11 := by
    simpa [Circuit.wires_card, Fintype.card_prod, rationalFormula] using old.1
  have hm : (rationalFormula D q ps t).clauses.length ≤
      4*((4*2^(max q (a*q))+23)*(n+ps.length)+11)+1 := by
    simpa [rationalFormula] using old.2.1
  have hw := numbered_width test.circuit finProdFinEquiv test.output
  refine ⟨decode_encode _, hn, hm, hw, encode_length_mono _ hw _ _ hn hm, ?_⟩
  exact (numbered_count test.circuit finProdFinEquiv test.output).trans
    ((test.circuit.count_indexed test.output).symm.trans old.2.2.2)

end PhdThesisLean.CircuitBinaryCNF
