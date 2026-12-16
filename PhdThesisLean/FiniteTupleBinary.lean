import PhdThesisLean.FiniteTuplePreparation

/-!
One finite-machine execution from fixed-arity binary coordinates and a counted
rational assignment to its canonical selected tuple. Parsing, unary construction,
traversal, both transfers, count framing and cleanup are included. The execution
contract is for valid coordinates; this is not a canonical-input recognizer.
-/
namespace PhdThesisLean.FiniteTupleBinary
open Computability Turing StateTransition LeanNPHardness
open LeanNPHardness.MachineComposition
open FiniteTuplePreparation
set_option backward.isDefEq.respectTransparency false

/-- General word tuples also allow the parser's inaccessible empty end marker. -/
noncomputable def wordsOutputsInTime (ws : List (List Bool)) (is : List (Fin ws.length)) :
    let src := FiniteTuple.input ws (is.map Fin.val)
    let mid := FiniteTuple.fields (FiniteTuple.selected ws is)
    TM2OutputsInTime FiniteTupleFraming.tupleComputer src
      (some (FiniteTupleFraming.output mid))
      (8*(is.length*src.length+1)^2 + 3*src.length^2 +
        8*src.length + 4*is.length*src.length + 9) := by
  let src := FiniteTuple.input ws (is.map Fin.val)
  let mid := FiniteTuple.fields (FiniteTuple.selected ws is)
  have he : mid.map (middleAlphabetEquiv FiniteTupleFraming.traversal
      FiniteTupleFraming.framing) = mid := by
    induction mid with
    | nil => rfl
    | cons b bs ih => change b :: bs.map _ = b :: bs; rw [ih]
  have hs : TM2OutputsInTime FiniteTupleFraming.framing.tm
      (mid.map (middleAlphabetEquiv FiniteTupleFraming.traversal FiniteTupleFraming.framing))
      (some (FiniteTupleFraming.output mid)) (8*(mid.length+1)^2) := by
    rw [he]; exact FiniteTupleFraming.outputsInTime mid
  have h := compositionMachine_outputsInTime FiniteTupleFraming.traversal
    FiniteTupleFraming.framing src mid (FiniteTupleFraming.output mid)
    (3*src.length^2+8*src.length+5) (8*(mid.length+1)^2)
    (FiniteTuple.outputsInTime ws is) hs
  have hm : mid.length ≤ is.length*src.length := by
    apply (FiniteTupleFraming.selected_length ws is).trans
    apply Nat.mul_le_mul_left
    simp [src,FiniteTuple.input]
  refine { toEvalsTo := h.toEvalsTo, steps_le_m := h.steps_le_m.trans ?_ }
  have hp := Nat.mul_self_le_mul_self (Nat.add_le_add_right hm 1)
  change _ ≤ 8*(is.length*src.length+1)^2 + 3*src.length^2 +
    8*src.length + 4*is.length*src.length + 9
  nlinarith

def tupleAux : TM2ComputableAux sourceEncoding.Γ Bool where
  tm := FiniteTupleFraming.tupleComputer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

/-- k is fixed in the finite program, as the predicate arity is fixed. -/
noncomputable def computer (k : ℕ) : FinTM2 :=
  compositionMachine (computableInPolyTime k).toTM2ComputableAux tupleAux

/-- A polynomial in the original binary word length, including source construction.
The traversal/framing overhead is quadratic for each fixed k. -/
noncomputable def time (k : ℕ) : Polynomial ℕ :=
  let M : Polynomial ℕ := ((k : Polynomial ℕ)+1)*(2*Polynomial.X+1)
  (computableInPolyTime k).time + 8*((k : Polynomial ℕ)*M+1)^2 + 3*M^2 + 12*M + 4*(k : Polynomial ℕ)*M + 13

/-- Exact output and polynomial execution time for one composed machine, with no
precomputed source hidden in the input encoding. All private stacks are cleared
and finite control is reset by the canonical halted-configuration contract. -/
noncomputable def outputsInTime (xs : List ℚ) (is : List (Fin xs.length)) :
    let bs := binaryInput xs (is.map Fin.val)
    let c := computableInPolyTime is.length
    TM2OutputsInTime (computer is.length) (bs.map c.inputAlphabet.symm)
      (some (RationalWitnessEncoding.encodeRats (is.map fun i => xs[i.val])))
      ((time is.length).eval bs.length) := by
  let bs := binaryInput xs (is.map Fin.val)
  let ws := xs.map RationalWitnessEncoding.encodeRat ++ [[]]
  let js := guardedIndices xs is
  let src := FiniteTuple.input ws (is.map Fin.val)
  let c := computableInPolyTime is.length
  have valid : ∀ i ∈ is.map Fin.val, i < xs.length := by
    intro i hi; rcases List.mem_map.mp hi with ⟨j,_,rfl⟩; exact j.isLt
  have prep : prepare is.length bs = src := by
    simpa only [List.length_map] using prepare_encode xs (is.map Fin.val) valid
  have hj : js.map Fin.val = is.map Fin.val := by
    simp [js,guardedIndices,List.map_map,Function.comp_def]
  have hfirst : TM2OutputsInTime c.tm (bs.map c.inputAlphabet.symm)
      (some (src.map c.outputAlphabet.symm)) (c.time.eval bs.length) := by
    simpa only [MachinePrimitives.RawBoolList.finEncoding,sourceEncoding,id_eq,prep]
      using! c.outputsFun bs
  have hwords := wordsOutputsInTime ws js
  have hsecond : TM2OutputsInTime tupleAux.tm
      ((src.map c.outputAlphabet.symm).map
        (middleAlphabetEquiv c.toTM2ComputableAux tupleAux))
      (some (RationalWitnessEncoding.encodeRats (is.map fun i => xs[i.val])))
      (8*(is.length*src.length+1)^2+3*src.length^2+
        8*src.length+4*is.length*src.length+9) := by
    have he := map_outputAlphabet_invFun_middleAlphabetEquiv c.toTM2ComputableAux tupleAux src
    have he' : (src.map c.outputAlphabet.symm).map
        (middleAlphabetEquiv c.toTM2ComputableAux tupleAux) = src := by
      simpa only [tupleAux,Equiv.refl,List.map_id] using! he
    rw [he']
    dsimp only at hwords
    rw [hj] at hwords
    have hg := selected_guard xs is
    change FiniteTuple.selected ws js = _ at hg
    rw [hg,FiniteTupleFraming.output_rationals] at hwords
    simpa only [js,guardedIndices,List.length_map] using! hwords
  have h := compositionMachine_outputsInTime c.toTM2ComputableAux tupleAux
    (bs.map c.inputAlphabet.symm) (src.map c.outputAlphabet.symm)
    (RationalWitnessEncoding.encodeRats (is.map fun i => xs[i.val]))
    (c.time.eval bs.length)
    (8*(is.length*src.length+1)^2+3*src.length^2+
      8*src.length+4*is.length*src.length+9) hfirst hsecond
  have hm : src.length ≤ (is.length+1)*(2*bs.length+1) := by
    rw [← prep]; exact prepare_length_le is.length bs
  have hkm := Nat.mul_le_mul_left is.length hm
  have hp := Nat.mul_self_le_mul_self (Nat.add_le_add_right hkm 1)
  have hq := Nat.mul_self_le_mul_self hm
  refine { toEvalsTo := h.toEvalsTo, steps_le_m := h.steps_le_m.trans ?_ }
  simp only [List.length_map,time,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_natCast,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,Nat.cast_id]
  dsimp only [bs,c] at hm hkm hp hq ⊢
  nlinarith

/-- Selected values retain coordinate order and multiplicity, and their full
canonical output is linear in original bits for each fixed arity. -/
theorem output_length (xs : List ℚ) (is : List (Fin xs.length)) :
    (RationalWitnessEncoding.encodeRats (is.map fun i => xs[i.val])).length ≤
      3*is.length*((is.length+1)*(2*(binaryInput xs (is.map Fin.val)).length+1))+1 := by
  let ws := xs.map RationalWitnessEncoding.encodeRat ++ [[]]
  let js := guardedIndices xs is
  have h := FiniteTupleFraming.output_length (FiniteTuple.fields (FiniteTuple.selected ws js))
  rw [selected_guard,FiniteTupleFraming.output_rationals] at h
  have hm := FiniteTupleFraming.selected_length ws js
  have valid : ∀ i ∈ is.map Fin.val, i < xs.length := by
    intro i hi; rcases List.mem_map.mp hi with ⟨j,_,rfl⟩; exact j.isLt
  have hs := prepare_length_le is.length (binaryInput xs (is.map Fin.val))
  have he := prepare_encode xs (is.map Fin.val) valid
  simp only [List.length_map] at he
  rw [he] at hs
  simp only [FiniteTuple.input,List.length_append,List.length_map] at hs
  have hk : js.length = is.length := by simp [js,guardedIndices]
  rw [hk] at hm
  have hh := Nat.mul_le_mul_left is.length (show (FiniteTuple.fields ws).length ≤
      (is.length+1)*(2*(binaryInput xs (is.map Fin.val)).length+1) by dsimp only [ws]; omega)
  rw [selected_guard] at hm
  nlinarith

#print axioms wordsOutputsInTime
#print axioms outputsInTime
#print axioms output_length
end PhdThesisLean.FiniteTupleBinary
