import PhdThesisLean.RationalDenseTraversal

/-!
# Polynomial-time sparse-to-dense row conversion

This composes actual query generation with coefficient-machine traversal and
charges their transfer. The result is exactly the response followed by every
design coefficient, serialized as canonical binary rational fields. The
dimension is a runtime unary input. Original-instance preparation, traversal
of all source rows, and outer record headers remain separate obligations.
-/
namespace PhdThesisLean.RationalDenseRow

open LeanNPHardness LeanNPHardness.CNF
open Computability hiding FinEncoding finEncodingNatBool finEncodingBoolBool
open Turing hiding TM2ComputableInPolyTime TM2Computable TM2ComputableInTime
open RationalDenseQueries
open RationalDenseCoefficient (wire)
open MachineComposition
set_option backward.isDefEq.respectTransparency false
noncomputable section

def bits (d : ℕ) (r : PadicRegressionLanguage.Row) : List Bool :=
  (queries d r).flatMap RationalDenseTraversal.result

/-- Exact response-first order, including all zero and absent coefficients. -/
theorem bits_eq (d : ℕ) (r : PadicRegressionLanguage.Row) :
    bits d r =
      ((RationalDenseReduction.rowEntry r 0 : ℚ) ::
        List.ofFn (fun j : Fin d => (RationalDenseReduction.rowEntry r (j.val+1) : ℚ))).flatMap
          RationalWitnessEncoding.encodeRat := by
  have he : (List.range (d+1)).map (fun k => (RationalDenseReduction.rowEntry r k : ℚ)) =
      List.ofFn (fun k : Fin (d+1) => (RationalDenseReduction.rowEntry r k : ℚ)) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,List.length_ofFn]
    · intro i h₁ h₂
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  calc
    _ = ((List.range (d+1)).map (fun k => (RationalDenseReduction.rowEntry r k : ℚ))).flatMap
        RationalWitnessEncoding.encodeRat := by
      simp [bits,queries,List.flatMap_map,RationalDenseTraversal.result]
    _ = _ := by rw [he,List.ofFn_succ]; rfl

def composed := compositionComputableInPolyTime _ _ _ _ _
  RationalDenseQueries.computableInPolyTime RationalDenseTraversal.computableInPolyTime

theorem passTime_eval (s : ℕ) : RationalDenseTraversal.passTime.eval s =
    100*(s+1)^2+13*s+18 := by
  simp [RationalDenseTraversal.passTime,RationalDenseTraversal.body,
    RationalDenseCoefficientBinary.computableInPolyTime]
  ring

/-- Query copying, every embedded coefficient computation, all collection and
reversal, and the physical inter-machine transfer fit a cubic input clock. -/
def outputsInTime (d : ℕ) (r : PadicRegressionLanguage.Row) :
    TM2OutputsInTime composed.tm (wire d r) (some (bits d r))
      (200*((wire d r).length+1)^3) := by
  let first := RationalDenseQueries.computableInPolyTime.toTM2ComputableAux
  let second := RationalDenseTraversal.computableInPolyTime.toTM2ComputableAux
  have ht := RationalDenseTraversal.run_bounded (queries d r) [] (wire d r).length (query_wire_le d r)
  simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.add_zero,queries_length,
    RationalDenseTraversal.ready_eq_initList,RationalDenseTraversal.done_eq_haltList] at ht
  have hs : TM2OutputsInTime second.tm
      ((fields (queries d r)).map (middleAlphabetEquiv first second))
      (some (bits d r)) ((d+2)*RationalDenseTraversal.passTime.eval (wire d r).length) := by
    change TM2OutputsInTime RationalDenseTraversal.computer
      ((fields (queries d r)).map id) _ _
    simpa [bits,Nat.add_assoc,TM2OutputsInTime,RationalDenseTraversal.Run,FinTM2.step] using! ht
  have h := compositionMachine_outputsInTime first second (wire d r) (fields (queries d r))
    (bits d r) _ _ (RationalDenseQueries.Machine.outputsInTime d r) hs
  have hl := queries_wire_length d r
  have hd : d+2 ≤ (wire d r).length+1 := by
    simp only [RationalDenseCoefficient.wire_eq,List.length_cons,List.length_append,
      RationalDenseCoefficient.marks,List.length_replicate]
    omega
  have hm := Nat.mul_le_mul_right (RationalDenseTraversal.passTime.eval (wire d r).length) hd
  rw [passTime_eval] at hm
  refine { h with steps_le_m := h.steps_le_m.trans ?_ }
  rw [passTime_eval]
  nlinarith

def computableInPolyTime :
    TM2ComputableInPolyTime RationalDenseCoefficient.inputEncoding
      MachinePrimitives.RawBoolList.finEncoding (fun x => bits x.1 x.2) :=
  { composed with
    time := 200*(Polynomial.X+1)^3
    outputsFun x := by
      simpa [composed,compositionComputableInPolyTime,compositionAux,
        RationalDenseQueries.computableInPolyTime,RationalDenseTraversal.computableInPolyTime,
        RationalDenseCoefficient.inputEncoding,MachinePrimitives.RawBoolList.finEncoding,Equiv.refl]
        using! outputsInTime x.1 x.2 }

/-- The same bound is polynomial in the complete original sparse instance,
provided the row/dimension word has already been prepared. -/
def sourceRowOutputsInTime (x : List PadicRegressionLanguage.Row × ℕ)
    (r : PadicRegressionLanguage.Row) (hr : r ∈ RationalDenseReduction.paddedRows x.1) :
    TM2OutputsInTime composed.tm (wire (RationalDenseReduction.sourceLength x) r)
      (some (bits (RationalDenseReduction.sourceLength x) r))
      (200*(2*RationalDenseReduction.sourceLength x+3)^3) := by
  apply MachinePrimitives.evalsToInTimeMono (outputsInTime _ r)
  apply Nat.mul_le_mul_left 200
  apply Nat.pow_le_pow_left
  have := RationalDenseCoefficient.query_length x r hr _ le_rfl
  omega

/-- Literal equality with a row of the previously proved dense conversion. -/
theorem bits_dense_row (x : List PadicRegressionLanguage.Row × ℕ)
    (i : Fin (RationalDenseReduction.paddedRows x.1).length) :
    bits (RationalDenseReduction.sourceLength x) ((RationalDenseReduction.paddedRows x.1).get i) =
      (RationalDenseReduction.targets x i :: List.ofFn (RationalDenseReduction.design x i)).flatMap
        RationalWitnessEncoding.encodeRat := by
  rw [bits_eq]
  rfl

#print axioms bits_eq
#print axioms outputsInTime
#print axioms computableInPolyTime
#print axioms sourceRowOutputsInTime
#print axioms bits_dense_row

end
end PhdThesisLean.RationalDenseRow
