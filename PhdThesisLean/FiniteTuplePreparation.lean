import PhdThesisLean.FiniteTupleFraming

/-!
For each fixed arity, parse binary coordinate prefixes followed by a counted
rational assignment, and construct the actual tuple-machine source. Every
coordinate expansion is payload-bounded. The counted arity dispatcher and
complete objective validation are separate obligations.
-/
namespace PhdThesisLean.FiniteTuplePreparation
open Computability hiding FinEncoding finEncodingNatBool finEncodingBoolBool
open Turing StateTransition LeanNPHardness
open LeanNPHardness.MachineComposition LeanNPHardness.MachineAdapters
open RationalDimensionRouting
set_option backward.isDefEq.respectTransparency false

/-- The type depth is the fixed arity, not an unbounded machine register. -/
def Parsed : ℕ → Type
  | 0 => Bits
  | k+1 => Bits × Parsed k

def encoding : (k : ℕ) → FinEncoding (Parsed k)
  | 0 => RationalFractionPrefix.Machine.outputEncoding
  | k+1 => PairEncoding.finEncoding RationalFractionPrefix.Machine.outputEncoding (encoding k)

def parse : (k : ℕ) → List Bool → Parsed k
  | 0, bs => RationalCountedList.output bs
  | k+1, bs => let p := splitCount bs; (p.1,parse k p.2)

noncomputable def parser : (k : ℕ) →
    TM2ComputableInPolyTime MachinePrimitives.RawBoolList.finEncoding (encoding k) (parse k)
  | 0 => RationalCountedList.computableInPolyTime
  | k+1 => compositionComputableInPolyTime _ _ _ _ _
      RationalDimensionRouting.computableInPolyTime
      (pairRightComputableInPolyTime _ _ _ _ (parser k))

/-- Left tags are coordinates, right tags are assignment fields. -/
def classify : (k : ℕ) → (encoding k).Γ → Sum (Option Bool) (Option Bool)
  | 0, b => .inr b
  | _+1, .inl b => .inl b
  | k+1, .inr b => classify k b

def coordinates (k : ℕ) (bs : List (encoding k).Γ) : List Bool :=
  bs.filterMap fun b => (classify k b).elim (fun v => some (v.getD false)) (fun _ => none)
def assignment (k : ℕ) (bs : List (encoding k).Γ) : Bits :=
  bs.filterMap fun b => (classify k b).elim (fun _ => none) some
def route (k : ℕ) (bs : List (encoding k).Γ) : List FiniteTuple.Source :=
  (assignment k bs).map Sum.inl ++ (coordinates k bs).map Sum.inr

namespace Routing
inductive Stack | input | coordinates | assignment | output deriving DecidableEq, Fintype
inductive Label | scan | coordinates | assignment deriving DecidableEq, Fintype
variable (k : ℕ)
abbrev State := Option (encoding k).Γ × Option Bool × Option (Option Bool)
def initial : State k := (none,none,none)
def Alphabet : Stack → Type
  | .input => (encoding k).Γ | .coordinates => Bool
  | .assignment => Option Bool | .output => FiniteTuple.Source

def go (l : Label) : TM2.Stmt (Alphabet k) Label (State k) :=
  .load (fun _ => initial k) (.goto fun _ => l)
def program : Label → TM2.Stmt (Alphabet k) Label (State k)
  | .scan => .pop .input (fun s b => (b,s.2)) <|
      .branch (fun s => s.1.isSome)
        (.branch (fun s => s.1.any (fun b => (classify k b).isLeft))
          (.push .coordinates (fun s => s.1.bind (fun b =>
            (classify k b).elim id (fun _ => none)) |>.getD false) (go k .scan))
          (.push .assignment (fun s => s.1.bind (fun b =>
            (classify k b).elim (fun _ => none) id)) (go k .scan)))
        (go k .coordinates)
  | .coordinates => .pop .coordinates (fun s b => (s.1,b,s.2.2)) <|
      .branch (fun s => s.2.1.isSome)
        (.push .output (fun s => .inr (s.2.1.getD false)) (go k .coordinates))
        (go k .assignment)
  | .assignment => .pop .assignment (fun s b => (s.1,s.2.1,b)) <|
      .branch (fun s => s.2.2.isSome)
        (.push .output (fun s => .inl (s.2.2.getD none)) (go k .assignment))
        (.load (fun _ => initial k) .halt)

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet k
  Λ := Label
  main := .scan
  σ := State k
  initialState := initial k
  Γk₀Fin := (encoding k).ΓFin
  m := program k

def contents (bs : List (encoding k).Γ) (cs : List Bool) (fs : Bits)
    (out : List FiniteTuple.Source) : (s : Stack) → List (Alphabet k s)
  | .input => bs | .coordinates => cs | .assignment => fs | .output => out
def cfg (l : Option Label) (bs : List (encoding k).Γ) (cs : List Bool) (fs : Bits)
    (out : List FiniteTuple.Source) : (computer k).Cfg :=
  ⟨l,initial k,contents k bs cs fs out⟩

local macro "machine_step" : tactic => `(tactic|
  (simp [computer,FinTM2.step,cfg,program,contents,initial,go,Function.update]
   <;> first | rfl | (funext s; cases s <;> rfl)))

theorem scan_run (bs : List (encoding k).Γ) (cs : List Bool) (fs : Bits) :
    (fun q => q.bind (computer k).step)^[bs.length+1]
      (some (cfg k (some .scan) bs cs fs [])) =
    some (cfg k (some .coordinates) [] ((coordinates k bs).reverse++cs)
      ((assignment k bs).reverse++fs) []) := by
  induction bs generalizing cs fs with
  | nil => machine_step
  | cons b bs ih =>
      have hs : (computer k).step (cfg k (some .scan) (b::bs) cs fs []) =
          some (match classify k b with
            | .inl v => cfg k (some .scan) bs (v.getD false::cs) fs []
            | .inr v => cfg k (some .scan) bs cs (v::fs) []) := by
        cases h : classify k b <;> simp [computer,FinTM2.step,cfg,program,contents,
          initial,go,Function.update,h]
        all_goals funext s; cases s <;> rfl
      rw [List.length_cons,Function.iterate_succ_apply,Option.bind_some,hs]
      cases h : classify k b <;>
        simpa [coordinates,assignment,List.filterMap_cons,h,List.reverse_cons,List.append_assoc]
          using ih _ _

theorem assignment_run (fs : Bits) (out : List FiniteTuple.Source) :
    (fun q => q.bind (computer k).step)^[fs.length+1]
      (some (cfg k (some .assignment) [] [] fs out)) =
    some (cfg k none [] [] [] (fs.reverse.map Sum.inl ++ out)) := by
  induction fs generalizing out with
  | nil => machine_step
  | cons b bs ih =>
      have hs : (computer k).step (cfg k (some .assignment) [] [] (b::bs) out) =
          some (cfg k (some .assignment) [] [] bs (.inl b::out)) := by machine_step
      rw [List.length_cons,Function.iterate_succ_apply,Option.bind_some,hs,ih]
      simp [List.reverse_cons,List.map_append,List.append_assoc]

theorem coordinates_run (cs : List Bool) (fs : Bits) (out : List FiniteTuple.Source) :
    (fun q => q.bind (computer k).step)^[cs.length+1]
      (some (cfg k (some .coordinates) [] cs fs out)) =
    some (cfg k (some .assignment) [] [] fs (cs.reverse.map Sum.inr ++ out)) := by
  induction cs generalizing out with
  | nil => machine_step
  | cons b bs ih =>
      have hs : (computer k).step (cfg k (some .coordinates) [] (b::bs) fs out) =
          some (cfg k (some .coordinates) [] bs fs (.inr b::out)) := by machine_step
      rw [List.length_cons,Function.iterate_succ_apply,Option.bind_some,hs,ih]
      simp [List.reverse_cons,List.map_append,List.append_assoc]

theorem partition_length (bs : List (encoding k).Γ) :
    (assignment k bs).length+(coordinates k bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases h : classify k b <;>
      simp_all [coordinates,assignment] <;> omega

def outputsInTime (bs : List (encoding k).Γ) :
    TM2OutputsInTime (computer k) bs (some (route k bs)) (2*bs.length+3) := by
  have hi : initList (computer k) bs = cfg k (some .scan) bs [] [] [] := by
    unfold initList cfg; congr; funext s; cases s <;> rfl
  have ho (out) : haltList (computer k) out = cfg k none [] [] [] out := by
    unfold haltList cfg; congr; funext s; cases s <;> rfl
  refine { steps := ((assignment k bs).length+1)+((coordinates k bs).length+1)+(bs.length+1)
           steps_le_m := by have := partition_length k bs; omega
           evals_in_steps := ?_ }
  change (fun q => q.bind (computer k).step)^[_] (some (initList (computer k) bs)) = _
  rw [hi,Function.iterate_add_apply,scan_run]
  simp only [List.append_nil]
  rw [Function.iterate_add_apply]
  simpa [route,ho] using congrArg
    ((fun q => q.bind (computer k).step)^[(assignment k bs).length+1])
    (coordinates_run k (coordinates k bs).reverse (assignment k bs).reverse []) |>.trans
      (by simpa using assignment_run k (assignment k bs).reverse ((coordinates k bs).map Sum.inr))
end Routing

/-- Raw output encoding, without hiding a construction in its encoder. -/
def sourceEncoding : FinEncoding (List FiniteTuple.Source) where
  Γ := FiniteTuple.Source
  encode := id
  decode := some
  decode_encode _ := rfl
  ΓFin := inferInstance

noncomputable def routing (k : ℕ) : TM2ComputableInPolyTime (encoding k) sourceEncoding
    (fun p => route k ((encoding k).encode p)) where
  tm := Routing.computer k
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2*Polynomial.X+3
  outputsFun p := by simpa [sourceEncoding,Equiv.refl] using!
    Routing.outputsInTime k ((encoding k).encode p)

def prepare (k : ℕ) (bs : List Bool) : List FiniteTuple.Source :=
  route k ((encoding k).encode (parse k bs))

noncomputable def computableInPolyTime (k : ℕ) :
    TM2ComputableInPolyTime MachinePrimitives.RawBoolList.finEncoding sourceEncoding (prepare k) :=
  compositionComputableInPolyTime _ _ _ (parse k)
    (fun p => route k ((encoding k).encode p)) (parser k) (routing k)

def fieldPart (k : ℕ) (p : Parsed k) := assignment k ((encoding k).encode p)
def indexPart (k : ℕ) (p : Parsed k) := coordinates k ((encoding k).encode p)

@[simp] theorem fieldPart_zero (p : Bits) : fieldPart 0 p = p := by
  simp [fieldPart,assignment,encoding,classify,RationalFractionPrefix.Machine.outputEncoding]
@[simp] theorem indexPart_zero (p : Bits) : indexPart 0 p = [] := by
  simp [indexPart,coordinates,classify]
@[simp] theorem fieldPart_succ (k : ℕ) (a : Bits) (p : Parsed k) :
    fieldPart (k+1) (a,p) = fieldPart k p := by
  simp [fieldPart,assignment,encoding,PairEncoding.finEncoding,classify,
    RationalFractionPrefix.Machine.outputEncoding,List.filterMap_map]
@[simp] theorem indexPart_succ (k : ℕ) (a : Bits) (p : Parsed k) :
    indexPart (k+1) (a,p) = a.map (fun b => b.getD false) ++ indexPart k p := by
  simp [indexPart,coordinates,encoding,PairEncoding.finEncoding,classify,
    RationalFractionPrefix.Machine.outputEncoding,List.filterMap_map]

/-- Source binary words use unchanged coordinate prefixes and the original
counted rational assignment codec. The arity is a fixed machine parameter. -/
def binaryInput (xs : List ℚ) (is : List ℕ) : List Bool :=
  is.flatMap BinaryNatLists.encodeNat ++ RationalWitnessEncoding.encodeRats xs

theorem parsed_parts (xs : List ℚ) (is : List ℕ)
    (valid : ∀ i ∈ is, i < xs.length) :
    fieldPart is.length (parse is.length (binaryInput xs is)) =
      FiniteTuple.fields (xs.map RationalWitnessEncoding.encodeRat) ++ [none] ∧
    indexPart is.length (parse is.length (binaryInput xs is)) = FiniteTuple.indices is := by
  induction is with
  | nil =>
      have h := RationalCountedList.output_encodeRats_append xs []
      simp only [List.length_nil,parse,fieldPart_zero,indexPart_zero,binaryInput,
        List.flatMap_nil,List.nil_append]
      constructor
      · simpa only [List.append_nil,List.map_nil,FiniteTuple.fields,FiniteTuple.field,
          RationalCountedFields.wire] using! h
      · rfl
  | cons i is ih =>
      have vi := valid i (by simp)
      have vs : ∀ j ∈ is, j < xs.length := fun j hj => valid j (by simp [hj])
      have hb : i ≤ (binaryInput xs is).length := by
        have := RationalWitnessEncoding.count_le_encodeRats xs
        simp only [binaryInput,List.length_append]
        omega
      have hs : binaryInput xs (i::is) = BinaryNatLists.encodeNat i ++ binaryInput xs is := by
        simp [binaryInput,List.append_assoc]
      simp only [List.length_cons,hs,parse,splitCount_encode_append,hb,ite_true,
        fieldPart_succ,indexPart_succ]
      rcases ih vs with ⟨hf,hc⟩
      simp [hf,hc,countWord,FiniteTuple.indices,FiniteTuple.index]

/-- The extra empty field is an inaccessible end marker, beyond all valid
coordinates. No rational payload or coordinate order is changed. -/
theorem prepare_encode (xs : List ℚ) (is : List ℕ)
    (valid : ∀ i ∈ is, i < xs.length) :
    prepare is.length (binaryInput xs is) =
      FiniteTuple.input (xs.map RationalWitnessEncoding.encodeRat ++ [[]]) is := by
  rcases parsed_parts xs is valid with ⟨hf,hc⟩
  change (fieldPart _ _).map Sum.inl ++ (indexPart _ _).map Sum.inr = _
  rw [hf,hc]
  simp [FiniteTuple.input,FiniteTuple.fields,FiniteTuple.field]

theorem suffix_length_le (bs : List Bool) : (splitCount bs).2.length ≤ bs.length := by
  rcases splitCount_cases bs with h | ⟨n,rest,h,he,hn⟩
  · simp [h]
  · rw [h,he]; simp

theorem parsed_length_le (k : ℕ) (bs : List Bool) :
    ((encoding k).encode (parse k bs)).length ≤ (k+1)*(2*bs.length+1) := by
  induction k generalizing bs with
  | zero => simpa [encoding,parse,RationalFractionPrefix.Machine.outputEncoding] using
      RationalCountedList.output_length_le bs
  | succ k ih =>
      have hs := RationalRecordPrefix.splitCount_length_le bs
      have ht := suffix_length_le bs
      have hp := ih (splitCount bs).2
      change ((PairEncoding.finEncoding _ _).encode _).length ≤ _
      simp only [PairEncoding.finEncoding,List.length_append,List.length_map,
        RationalFractionPrefix.Machine.outputEncoding,id_eq,parse]
      have hm := Nat.mul_le_mul_left (k+1) (show 2*(splitCount bs).2.length+1 ≤ 2*bs.length+1 by omega)
      nlinarith

theorem prepare_length_le (k : ℕ) (bs : List Bool) :
    (prepare k bs).length ≤ (k+1)*(2*bs.length+1) := by
  have h := Routing.partition_length k ((encoding k).encode (parse k bs))
  simpa only [prepare,route,List.length_append,List.length_map,h] using parsed_length_le k bs

/-- Original binary bits are the input size. All parsing, unary construction,
preservation adapters, routing and intermediate transfers are charged. -/
noncomputable def originalOutputsInTime (xs : List ℚ) (is : List ℕ)
    (valid : ∀ i ∈ is, i < xs.length) :
    let c := computableInPolyTime is.length
    TM2OutputsInTime c.tm ((binaryInput xs is).map c.inputAlphabet.symm)
      (some ((FiniteTuple.input (xs.map RationalWitnessEncoding.encodeRat ++ [[]]) is).map
        c.outputAlphabet.symm)) (c.time.eval (binaryInput xs is).length) := by
  simpa only [MachinePrimitives.RawBoolList.finEncoding,sourceEncoding,id_eq,
    prepare_encode xs is valid] using! (computableInPolyTime is.length).outputsFun (binaryInput xs is)

/-- The stored end marker cannot alter any valid coordinate lookup. -/
def guardedIndices (xs : List ℚ) (is : List (Fin xs.length)) :
    List (Fin (xs.map RationalWitnessEncoding.encodeRat ++ [[]]).length) :=
  is.map fun i => ⟨i.val,by simp⟩

theorem selected_guard (xs : List ℚ) (is : List (Fin xs.length)) :
    FiniteTuple.selected (xs.map RationalWitnessEncoding.encodeRat ++ [[]]) (guardedIndices xs is) =
      (is.map fun i => xs[i.val]).map RationalWitnessEncoding.encodeRat := by
  simp only [FiniteTuple.selected,guardedIndices,List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [List.getElem_append_left, i.isLt]

#print axioms selected_guard
#print axioms computableInPolyTime
#print axioms prepare_encode
#print axioms prepare_length_le
#print axioms originalOutputsInTime
end PhdThesisLean.FiniteTuplePreparation
