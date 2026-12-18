import PhdThesisLean.FiniteMachineDispatch

/-! One finite machine selects tuples of every arity up to fixed a, starting
with the original binary coordinate-list header. Correctness is for canonical
rational data and valid coordinates; malformed-payload rejection is separate. -/
namespace PhdThesisLean.FiniteTupleDispatch
open Computability Turing StateTransition LeanNPHardness
open LeanNPHardness.MachineComposition
open FiniteTuplePreparation
set_option backward.isDefEq.respectTransparency false
noncomputable section

def branch (k : ℕ) : TM2ComputableAux Bool Bool where
  tm := FiniteTupleBinary.computer k
  inputAlphabet := (computableInPolyTime k).inputAlphabet
  outputAlphabet := Equiv.refl Bool

def dispatch (a : ℕ) : TM2ComputableAux (FiniteArityHeader.Out a) Bool where
  tm := FiniteMachineDispatch.computer (fun i : Fin (a+1) => branch i.val)
  inputAlphabet := Equiv.refl (FiniteArityHeader.Out a)
  outputAlphabet := Equiv.refl Bool

def aux (a : ℕ) : TM2ComputableAux Bool Bool :=
  compositionAux (FiniteArityHeader.computableInPolyTime a).toTM2ComputableAux (dispatch a)

def computer (a : ℕ) : FinTM2 := (aux a).tm

/-- Summing the finitely many branch polynomials yields a single polynomial for
all arities bounded by a. This does not assert a polynomial uniform in a. -/
def time (a : ℕ) : Polynomial ℕ :=
  (FiniteArityHeader.computableInPolyTime a).time +
  (∑ i : Fin (a+1), FiniteTupleBinary.time i.val) +
  6*Polynomial.X + 6*(a : Polynomial ℕ)*(((a : Polynomial ℕ)+1)*(2*Polynomial.X+1)) + 15

def input (xs : List ℚ) (is : List ℕ) : List Bool :=
  BinaryNatLists.encodeNatList is ++ RationalWitnessEncoding.encodeRats xs

/-- Header decoding, dispatch, every tuple parser, traversal, canonical framing,
all transfers and workspace cleanup run in polynomial time in original bits. -/
def outputsInTime (a : ℕ) (xs : List ℚ) (is : List (Fin xs.length)) (ha : is.length ≤ a) :
    let bits := input xs (is.map Fin.val)
    let c := aux a
    TM2OutputsInTime c.tm (bits.map c.inputAlphabet.symm)
      (some ((RationalWitnessEncoding.encodeRats (is.map fun i => xs[i.val])).map c.outputAlphabet.symm))
      ((time a).eval bits.length) := by
  let bits := input xs (is.map Fin.val)
  let bs := binaryInput xs (is.map Fin.val)
  let out := RationalWitnessEncoding.encodeRats (is.map fun i => xs[i.val])
  let c := FiniteArityHeader.computableInPolyTime a
  let tag : Fin (a+1) := ⟨is.length,by omega⟩
  let mid : List (FiniteArityHeader.Out a) := .inl tag :: bs.map Sum.inr
  have hfirst : TM2OutputsInTime c.tm (bits.map c.inputAlphabet.symm)
      (some (mid.map c.outputAlphabet.symm)) (c.time.eval bits.length) := by
    simpa only [mid,tag,bits,bs,c,input,FiniteArityHeader.render,List.length_map,binaryInput] using!
      FiniteArityHeader.coordinatesOutputsInTime a (is.map Fin.val)
        (RationalWitnessEncoding.encodeRats xs) (by simpa using ha)
  have hb := FiniteTupleBinary.outputsInTime xs is
  have hd := FiniteMachineDispatch.outputsInTime (fun i : Fin (a+1) => branch i.val)
    tag bs out ((FiniteTupleBinary.time is.length).eval bs.length) (by
      change TM2OutputsInTime (FiniteTupleBinary.computer is.length)
        (bs.map (computableInPolyTime is.length).inputAlphabet.symm)
        (some (out.map id)) ((FiniteTupleBinary.time is.length).eval bs.length)
      simpa only [List.map_id] using! hb)
  have he : (mid.map c.outputAlphabet.symm).map
      (middleAlphabetEquiv c.toTM2ComputableAux (dispatch a)) = mid := by
    simpa only [dispatch,Equiv.refl,List.map_id] using!
      map_outputAlphabet_invFun_middleAlphabetEquiv c.toTM2ComputableAux (dispatch a) mid
  have hs : TM2OutputsInTime (dispatch a).tm
      ((mid.map c.outputAlphabet.symm).map
        (middleAlphabetEquiv c.toTM2ComputableAux (dispatch a))) (some out)
      ((FiniteTupleBinary.time is.length).eval bs.length+2*bs.length+2*out.length+5) := by
    rw [he]; exact hd
  have h := compositionMachine_outputsInTime c.toTM2ComputableAux (dispatch a)
    (bits.map c.inputAlphabet.symm) (mid.map c.outputAlphabet.symm) out
    (c.time.eval bits.length)
    ((FiniteTupleBinary.time is.length).eval bs.length+2*bs.length+2*out.length+5) hfirst hs
  have hbl : bs.length ≤ bits.length := by
    simp [bs,bits,binaryInput,input,BinaryNatLists.encodeNatList]
  have hml : mid.length ≤ bits.length+1 := by simp only [mid,List.length_cons,List.length_map]; omega
  have hol := FiniteTupleBinary.output_length xs is
  change out.length ≤ 3*is.length*((is.length+1)*(2*bs.length+1))+1 at hol
  have hm : (is.length+1)*(2*bs.length+1) ≤ (a+1)*(2*bits.length+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have ho : out.length ≤ 3*a*((a+1)*(2*bits.length+1))+1 := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 3 ha) hm
    omega
  have ht := MachineRuntime.polynomial_eval_mono (FiniteTupleBinary.time is.length) hbl
  have hsum : (FiniteTupleBinary.time is.length).eval bits.length ≤
      ∑ i : Fin (a+1), (FiniteTupleBinary.time i.val).eval bits.length := by
    have hh := Finset.single_le_sum (f := fun i : Fin (a+1) => (FiniteTupleBinary.time i.val).eval bits.length)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ tag)
    simpa only [tag] using hh
  change TM2OutputsInTime (computer a) (bits.map c.inputAlphabet.symm)
    (some (out.map id)) ((time a).eval bits.length)
  rw [List.map_id]
  refine { toEvalsTo := h.toEvalsTo, steps_le_m := h.steps_le_m.trans ?_ }
  simp only [List.length_map,time,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_natCast,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,
    Polynomial.eval_finsetSum,Nat.cast_id]
  dsimp only [c] at ht hsum hml ho ⊢
  nlinarith only [ho,ht,hsum,hml,hbl]

#print axioms outputsInTime
end
end PhdThesisLean.FiniteTupleDispatch
