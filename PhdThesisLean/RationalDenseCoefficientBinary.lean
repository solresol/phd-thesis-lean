import PhdThesisLean.RationalDenseCoefficient
import LeanNPHardness.BinaryConvertNat

/-!
# Binary rational output for a computed sparse coefficient

This executes sign extraction, unary-to-binary magnitude conversion, framing,
denominator-one emission and output restoration. Composition with the sparse
coefficient scanner produces the exact binary rational field used by the dense
reduction. The full matrix traversal and record assembly remain separate.
-/
namespace PhdThesisLean.RationalDenseCoefficientBinary

open LeanNPHardness LeanNPHardness.CNF
open Computability hiding FinEncoding finEncodingNatBool finEncodingBoolBool
open Turing hiding TM2ComputableInPolyTime TM2Computable TM2ComputableInTime
open Routines BinaryConvert
open RationalDenseCoefficient (encodeInt)
set_option backward.isDefEq.respectTransparency false

def signH (s : Unary.Sym) : CR := pushList .buf [b2s (decide (s = .neg))]
def collectH : Unary.Sym → CR
  | .mark => pushList .cnt [.mark]
  | _ => skip
def collect : CR := loop .input (dispatch .input collectH)
def denominator : CR := pushList .buf [.pos,.neg,.pos]
def serializer : CR :=
  seq (dispatch .input signH) <| seq collect <| seq emitNat <|
    seq denominator (moveAll .buf .out s2b false)

theorem collect_exits (n c : ℕ) (S : CS)
    (hi : S .input = marks n ++ [Unary.Sym.endClause]) (hc : S .cnt = marks c) :
    collect.ExitsLE S (3*n+4)
      (Function.update (Function.update S .input []) .cnt (marks (c+n))) := by
  induction n generalizing c S with
  | zero =>
    have hb := dispatch_exitsLE (Γ := CAlpha) .input collectH S .endClause []
      (by simpa using hi) (skip_exitsLE (Function.update S .input []) 0)
    have he := loop_exitsLE_nil (Γ := CAlpha) CStack.input (dispatch .input collectH)
      (Function.update S .input []) (by simp) 0
    refine ((loop_exitsLE_cons _ _ (by simp [hi]) hb he).mono (by omega)).congr ?_
    funext k; cases k <;> simp [hc]
  | succ n ih =>
    have hb := dispatch_exitsLE (Γ := CAlpha) .input collectH S .mark (marks n ++ [Unary.Sym.endClause])
      (by simp [hi,marks_succ])
      (by simpa only [collectH] using
        (pushList_exitsLE (Γ := CAlpha) CStack.cnt [Unary.Sym.mark]
          (Function.update S .input (marks n ++ [Unary.Sym.endClause])) 0))
    have he := ih (c+1) (Function.update (Function.update S .input (marks n ++ [Unary.Sym.endClause]))
      .cnt ([.mark] ++ S .cnt)) (by simp) (by simp [hc,marks_succ])
    refine ((loop_exitsLE_cons _ _ (by simp [hi,marks_succ]) hb he).mono (by omega)).congr ?_
    funext k; cases k <;> simp [Nat.add_comm,Nat.add_left_comm]

def initS (bs : List Unary.Sym) : CS
  | .input => bs | _ => []
def outS (bs : List Bool) : CS
  | .out => bs | _ => []

def field (negative : Bool) (n : ℕ) : List Bool :=
  negative :: BinaryNatLists.encodeNat n ++ BinaryNatLists.encodeNat 1

theorem field_length (negative : Bool) (n : ℕ) :
    (field negative n).length ≤ 2*n+5 := by
  have hn := bitsOf_length_le n
  rw [bitsOf_eq] at hn
  simp only [field,List.length_cons,List.length_append,BinaryNatLists.encodeNat,
    BinaryNatLists.frame,List.length_append,List.length_replicate,List.length_cons] at *
  change _ + (1 + (1+1)) + 1 ≤ _
  omega

theorem serializer_exits (negative : Bool) (n : ℕ) :
    serializer.ExitsLE
      (initS ((if negative then Unary.Sym.neg else .pos) :: marks n ++ [Unary.Sym.endClause]))
      (100*(n+3)^2) (outS (field negative n)) := by
  let s := if negative then Unary.Sym.neg else .pos
  let S := initS (s :: marks n ++ [Unary.Sym.endClause])
  have hs : decide (s = .neg) = negative := by cases negative <;> rfl
  have h1 := dispatch_exitsLE (Γ := CAlpha) .input signH S s (marks n ++ [Unary.Sym.endClause]) rfl
    (by simpa only [signH] using
      (pushList_exitsLE (Γ := CAlpha) CStack.buf [b2s (decide (s = .neg))]
        (Function.update S .input (marks n ++ [Unary.Sym.endClause])) 0))
  simp only [hs] at h1
  let S₁ : CS := Function.update (Function.update S .input (marks n ++ [Unary.Sym.endClause]))
    .buf [b2s negative]
  have h1' : (dispatch .input signH).ExitsLE S 2 S₁ := by simpa [S,initS,S₁] using h1
  have h2 := collect_exits n 0 S₁ (by simp [S₁]) (by simp [S₁,S,initS])
  let S₂ : CS := Function.update (Function.update S₁ .input []) .cnt (marks n)
  have h2' : collect.ExitsLE S₁ (3*n+4) S₂ := by simpa [S₂] using h2
  have h3 := emitNat_exits n S₂ (by simp [S₂]) (by simp [S₂,S₁,S,initS])
    (by simp [S₂,S₁,S,initS]) (by simp [S₂,S₁,S,initS])
    (by simp [S₂,S₁,S,initS]) (by simp [S₂,S₁,S,initS])
  let S₃ : CS := Function.update (Function.update S₂ .cnt []) .buf
    ((frameSyms n).reverse ++ [b2s negative])
  have h3' : emitNat.ExitsLE S₂ (emitNatCost n) S₃ := by simpa [S₃,S₂,S₁] using h3
  have h4 := pushList_exitsLE (Γ := CAlpha) CStack.buf [Unary.Sym.pos,.neg,.pos] S₃ 0
  let S₄ : CS := Function.update S₃ .buf ([.pos,.neg,.pos] ++ S₃ .buf)
  have h5 := (moveAll_exits (Γ := CAlpha) CStack.buf CStack.out (by decide) s2b false S₄).le
  have hall := seq_exitsLE _ _ h1' (seq_exitsLE _ _ h2'
    (seq_exitsLE _ _ h3' (seq_exitsLE _ _ h4 h5)))
  have hlen : (S₄ .buf).length = (field negative n).length := by
    simp [S₄,S₃,field,frameSyms]
    rfl
  refine (hall.mono ?_).congr ?_
  · have := field_length negative n
    rw [hlen]
    unfold emitNatCost
    nlinarith
  · funext k
    cases k <;> simp [S₄,S₃,S₂,S₁,S,initS,outS]
    simp [frameSyms,List.map_map,Function.comp_def,field]
    rfl

theorem field_int (z : ℤ) :
    field (decide (z < 0)) z.natAbs = RationalWitnessEncoding.encodeRat (z : ℚ) := by
  simp [field,RationalWitnessEncoding.encodeRat,SmithEncoding.encodeInt]

theorem encodeInt_eq (z : ℤ) :
    encodeInt z = (if z < 0 then Unary.Sym.neg else .pos) :: marks z.natAbs ++ [.endClause] := by
  unfold encodeInt RationalDenseCoefficient.intLiteral RationalDenseCoefficient.literal
  split <;> simp_all [Unary.encode,Unary.encodeClause,Unary.encodeLiteral,marks]

def computer : FinTM2 := toMachine serializer .input .out

noncomputable def outputsInTime (z : ℤ) :
    TM2OutputsInTime computer (encodeInt z)
      (some (RationalWitnessEncoding.encodeRat (z : ℚ)))
      (100*((encodeInt z).length+1)^2) := by
  have h := serializer_exits (decide (z < 0)) z.natAbs
  rw [field_int] at h
  have hin : (initList computer (encodeInt z)).stk = initS (encodeInt z) := by
    funext k; cases k <;> rfl
  have hout : (haltList computer (RationalWitnessEncoding.encodeRat (z : ℚ))).stk =
      outS (RationalWitnessEncoding.encodeRat (z : ℚ)) := by
    funext k; cases k <;> rfl
  apply toMachine_outputsInTime_le serializer .input .out
  change serializer.ExitsLE (initList computer (encodeInt z)).stk _
    (haltList computer (RationalWitnessEncoding.encodeRat (z : ℚ))).stk
  rw [hin,hout,encodeInt_eq]
  simpa [List.length_cons,List.length_append,marks] using h

noncomputable def serializeComputableInPolyTime :
    TM2ComputableInPolyTime RationalDenseCoefficient.outputEncoding
      MachinePrimitives.RawBoolList.finEncoding
      (fun z => RationalWitnessEncoding.encodeRat (z : ℚ)) where
  tm := computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 100*(Polynomial.X+1)^2
  outputsFun z := by
    simpa [RationalDenseCoefficient.outputEncoding,MachinePrimitives.RawBoolList.finEncoding,
      Equiv.refl] using! outputsInTime z

/-- The output is the exact original binary rational field, including the sign,
both framed magnitudes and denominator one. Transfers are charged by composition. -/
noncomputable def composed :=
  MachineComposition.compositionComputableInPolyTime _ _ _ _ _
    RationalDenseCoefficient.computableInPolyTime serializeComputableInPolyTime

theorem intermediate_length_le (k : ℕ) (r : PadicRegressionLanguage.Row) :
    (encodeInt (RationalDenseReduction.rowEntry r k)).length ≤
      (RationalDenseCoefficient.wire k r).length := by
  have hb := RationalDenseReduction.rowEntry_bound r k
  have hr := RationalDenseReduction.row_length_le r
  simp only [encodeInt_eq,RationalDenseCoefficient.wire_eq,List.length_cons,List.length_append,
    marks,RationalDenseCoefficient.marks,List.length_replicate,List.length_nil]
  omega

/-- Explicit quadratic clock for the composed scanner, binary serializer and
the physical transfer of the intermediate signed integer. -/
noncomputable def coefficientOutputsInTime (k : ℕ) (r : PadicRegressionLanguage.Row) :
    TM2OutputsInTime composed.tm (RationalDenseCoefficient.wire k r)
      (some (RationalWitnessEncoding.encodeRat (RationalDenseReduction.rowEntry r k : ℚ)))
      (100*((RationalDenseCoefficient.wire k r).length+1)^2+
        7*(RationalDenseCoefficient.wire k r).length+4) := by
  let first := RationalDenseCoefficient.computableInPolyTime.toTM2ComputableAux
  let second := serializeComputableInPolyTime.toTM2ComputableAux
  have hs : TM2OutputsInTime second.tm
      ((encodeInt (RationalDenseReduction.rowEntry r k)).map
        (MachineComposition.middleAlphabetEquiv first second))
      (some (RationalWitnessEncoding.encodeRat (RationalDenseReduction.rowEntry r k : ℚ)))
      (100*((encodeInt (RationalDenseReduction.rowEntry r k)).length+1)^2) := by
    change TM2OutputsInTime computer
      ((encodeInt (RationalDenseReduction.rowEntry r k)).map id) _ _
    simpa using outputsInTime (RationalDenseReduction.rowEntry r k)
  have h := MachineComposition.compositionMachine_outputsInTime first second
    (RationalDenseCoefficient.wire k r) (encodeInt (RationalDenseReduction.rowEntry r k))
    (RationalWitnessEncoding.encodeRat (RationalDenseReduction.rowEntry r k : ℚ))
    _ _ (RationalDenseCoefficient.Machine.outputsInTime k r) hs
  have hl := intermediate_length_le k r
  have hsq := Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) 2
  exact { h with steps_le_m := h.steps_le_m.trans (by nlinarith) }

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime RationalDenseCoefficient.inputEncoding
      MachinePrimitives.RawBoolList.finEncoding
      (fun x => RationalWitnessEncoding.encodeRat (RationalDenseReduction.rowEntry x.2 x.1 : ℚ)) :=
  { composed with
    time := 100*(Polynomial.X+1)^2+7*Polynomial.X+4
    outputsFun x := by
      simpa [composed,MachineComposition.compositionComputableInPolyTime,
        MachineComposition.compositionAux,RationalDenseCoefficient.computableInPolyTime,
        serializeComputableInPolyTime,RationalDenseCoefficient.inputEncoding,
        MachinePrimitives.RawBoolList.finEncoding,Equiv.refl]
        using! coefficientOutputsInTime x.1 x.2 }

#print axioms serializer_exits
#print axioms outputsInTime
#print axioms coefficientOutputsInTime
#print axioms computableInPolyTime

end PhdThesisLean.RationalDenseCoefficientBinary
