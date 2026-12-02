import PhdThesisLean.RationalDenseRows

/-!
# Original sparse input to complete binary dense data

Compose original-source preparation with the executed row traversal. The output
retains unary Boolean row-count, dimension, and threshold fields followed by
exactly the target's canonical binary rational data. Only outer binary record
assembly remains before the polynomial-time hardness bridge.
-/
namespace PhdThesisLean.RationalDenseData

open LeanNPHardness LeanNPHardness.CNF
open Computability hiding FinEncoding finEncodingNatBool finEncodingBoolBool
open Turing hiding TM2ComputableInPolyTime TM2Computable TM2ComputableInTime
open MachineComposition RationalDenseReduction RationalDenseSource RationalDenseRows
open PadicRegressionLanguage (Row)
open RationalDenseQueries (Query fields)
set_option backward.isDefEq.respectTransparency false
noncomputable section

def output (x : List Row × ℕ) : List Bool :=
  headers (paddedRows x.1).length (sourceLength x) x.2 ++
    (rowQueries (sourceLength x) (paddedRows x.1)).flatMap result

def first := RationalDenseSource.computableInPolyTime.toTM2ComputableAux
def second : TM2ComputableAux (Option RationalDenseQueries.Symbol) Bool where
  tm := RationalDenseRows.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
def composed := compositionAux first second

/-- Literal row-major equality with all the target record's binary data fields.
This includes multiplicity, responses, zero coefficients and empty-source padding. -/
theorem output_eq (x : List Row × ℕ) :
    output x = headers (paddedRows x.1).length (sourceLength x) x.2 ++
      (RationalWitnessEncoding.inputEntries (design x) (targets x)).flatMap
        RationalWitnessEncoding.encodeRat := by
  unfold output
  congr 1
  simp only [rowQueries,List.flatMap_map]
  conv_lhs => rw [← List.ofFn_get (paddedRows x.1)]
  simp only [List.flatMap, RationalWitnessEncoding.inputEntries, List.map_flatten,
    List.map_ofFn, List.flatten_flatten]
  congr 2
  funext i
  exact RationalDenseRow.bits_dense_row x i

theorem passTime_eval (s : ℕ) : RationalDenseRows.passTime.eval s =
    200*(s+1)^3 + 2*s + 14*(s+1)^2 + 4 := by
  simp [RationalDenseRows.passTime_eval,body,RationalDenseRow.computableInPolyTime]

/-- Full execution from the original source word, including preparation,
physical transfer, header retention, all row calls and output collection. -/
def outputsInTime (x : List Row × ℕ) :
    TM2OutputsInTime composed.tm (PadicRegressionLanguage.unaryEncoding.encode x)
      (some (output x)) (6000*(sourceLength x+1)^4) := by
  have hs := headers_run (paddedRows x.1).length (sourceLength x) x.2
    (rowQueries (sourceLength x) (paddedRows x.1)) (2*sourceLength x+2)
    (prepared_query_bound x)
  have hs' : TM2OutputsInTime second.tm
      ((prepared x).map (middleAlphabetEquiv first second)) (some (output x))
      (((rowQueries (sourceLength x) (paddedRows x.1)).length+1)*
        RationalDenseRows.passTime.eval (2*sourceLength x+2)+
        2*((paddedRows x.1).length+sourceLength x+x.2+3)) := by
    change TM2OutputsInTime RationalDenseRows.computer ((prepared x).map id) _ _
    simpa [output,prepared] using! hs
  have h := compositionMachine_outputsInTime first second
    (PadicRegressionLanguage.unaryEncoding.encode x) (prepared x) (output x) _ _
    (RationalDenseSource.Machine.outputsInTime x) hs'
  apply MachinePrimitives.evalsToInTimeMono h
  rw [passTime_eval]
  simp only [rowQueries,List.length_map]
  have hb := source_bounds x
  have hl := prepared_length x
  have hm := Nat.mul_le_mul_right
    (200*(2*sourceLength x+2+1)^3+2*(2*sourceLength x+2)+14*(2*sourceLength x+2+1)^2+4)
    (Nat.add_le_add_right hb.1 1)
  have hp : (sourceLength x+1)*
      (200*(2*sourceLength x+2+1)^3+2*(2*sourceLength x+2)+14*(2*sourceLength x+2+1)^2+4)+
      6*sourceLength x+6+30*(sourceLength x+1)^2+4 ≤ 6000*(sourceLength x+1)^4 := by
    nlinarith [Nat.zero_le (sourceLength x ^ 3), Nat.zero_le (sourceLength x ^ 4)]
  omega

/-- Prime-independent executed dense data conversion in original input length. -/
def computableInPolyTime :
    TM2ComputableInPolyTime PadicRegressionLanguage.unaryEncoding
      MachinePrimitives.RawBoolList.finEncoding output where
  tm := composed.tm
  inputAlphabet := composed.inputAlphabet
  outputAlphabet := composed.outputAlphabet
  time := 6000*(Polynomial.X+1)^4
  outputsFun x := by
    simpa [composed,compositionAux,first,second,RationalDenseSource.computableInPolyTime,
      sourceLength,MachinePrimitives.RawBoolList.finEncoding,Equiv.refl] using! outputsInTime x

#print axioms output_eq
#print axioms outputsInTime
#print axioms computableInPolyTime

end
end PhdThesisLean.RationalDenseData
