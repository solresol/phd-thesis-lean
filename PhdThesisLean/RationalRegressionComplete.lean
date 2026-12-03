import PhdThesisLean.RationalDenseAssembly
import PhdThesisLean.FixedPrimeMaxCutMachine

/-!
# NP-completeness of binary rational summed regression at every fixed prime

The original sparse source is physically converted to the exact dense binary
record, with a polynomial TM2 clock including outer record assembly and all
transfers. Compose that machine with the existing fixed-prime hardness results
and the independently checked ordinary and affine NP memberships.
-/
namespace PhdThesisLean.RationalRegressionComplete
open LeanNPHardness LeanNPHardness.CNF
open Computability hiding FinEncoding finEncodingNatBool finEncodingBoolBool
open Turing hiding TM2ComputableInPolyTime TM2Computable TM2ComputableInTime
open MachineComposition RationalDenseReduction RationalDenseAssembly
open RationalWitnessEncoding
open PadicRegressionLanguage (Row)
set_option backward.isDefEq.respectTransparency false
noncomputable section

def data (x : List Row × ℕ) : List Bool :=
  (inputEntries (design x) (targets x)).flatMap encodeRat

/-- Exact target encoding, including the computed list count and rational threshold. -/
theorem record_eq (x : List Row × ℕ) :
    binaryRecord (paddedRows x.1).length (sourceLength x) x.2 (data x) =
      RationalRegressionNP.encoding.encode (convert x) := by
  have ht : RationalDenseCoefficientBinary.field false x.2 = encodeRat (x.2 : ℚ) := by
    have hn : ¬ (x.2 : ℤ) < 0 := by omega
    simpa [hn] using RationalDenseCoefficientBinary.field_int (x.2 : ℤ)
  simp only [binaryRecord,ht,RationalRegressionNP.encoding,convert,RationalRegressionNP.original,encodeInput,
    encodeRats,inputEntries_length,data,List.append_assoc]

theorem data_length (x : List Row × ℕ) :
    (data x).length ≤ 2*sourceLength x^3+9*sourceLength x^2+13*sourceLength x+8 := by
  have h := convert_length x
  change (encodeInput (design x) (targets x) x.2).length ≤ _ at h
  simp only [encodeInput,encodeRats,List.length_append] at h
  exact (by dsimp [data]; omega)

def first := RationalDenseData.computableInPolyTime.toTM2ComputableAux
def second : TM2ComputableAux Bool Bool where
  tm := computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
def composed := compositionAux first second

/-- Full original-source reduction clock: preparation, every row computation,
record assembly, binary output and physical inter-machine transfers. -/
def outputsInTime (x : List Row × ℕ) :
    TM2OutputsInTime composed.tm (PadicRegressionLanguage.unaryEncoding.encode x)
      (some (RationalRegressionNP.encoding.encode (convert x)))
      (50000*(sourceLength x+1)^4) := by
  have ha := RationalDenseAssembly.outputsInTime (paddedRows x.1).length
    (sourceLength x) x.2 (data x)
  rw [record_eq] at ha
  have hs : TM2OutputsInTime second.tm
      ((RationalDenseData.output x).map (middleAlphabetEquiv first second))
      (some (RationalRegressionNP.encoding.encode (convert x)))
      (300*((paddedRows x.1).length+sourceLength x+x.2+2)^4+4*(data x).length) := by
    change TM2OutputsInTime computer ((RationalDenseData.output x).map id) _ _
    simpa only [List.map_id,RationalDenseData.output_eq,data] using! ha
  have h := compositionMachine_outputsInTime first second
    (PadicRegressionLanguage.unaryEncoding.encode x) (RationalDenseData.output x)
    (RationalRegressionNP.encoding.encode (convert x)) _ _
    (RationalDenseData.outputsInTime x) hs
  apply MachinePrimitives.evalsToInTimeMono h
  have hb := source_bounds x
  have hd := data_length x
  have hout : (RationalDenseData.output x).length ≤
      3*sourceLength x+3+(data x).length := by
    rw [RationalDenseData.output_eq]
    simp only [List.length_append,RationalDenseRows.headers,RationalDenseRows.unaryHeader,
      List.length_replicate,List.length_singleton]
    dsimp [data]
    omega
  have hpow := Nat.pow_le_pow_left
    (show (paddedRows x.1).length+sourceLength x+x.2+2 ≤ 3*(sourceLength x+1) by omega) 4
  nlinarith [Nat.zero_le (sourceLength x^2),Nat.zero_le (sourceLength x^3),
    Nat.zero_le (sourceLength x^4)]

/-- Prime-independent binary rational encoding bridge, with an executed clock. -/
def computableInPolyTime :
    TM2ComputableInPolyTime PadicRegressionLanguage.unaryEncoding
      RationalRegressionNP.encoding convert where
  tm := composed.tm
  inputAlphabet := composed.inputAlphabet
  outputAlphabet := composed.outputAlphabet
  time := 50000*(Polynomial.X+1)^4
  outputsFun x := by
    simpa [composed,compositionAux,first,second,RationalDenseData.computableInPolyTime,
      RationalDenseData.composed,RationalDenseData.first,RationalDenseData.second,
      RationalDenseSource.computableInPolyTime,sourceLength,Equiv.refl]
      using! outputsInTime x

def ordinaryReduction (p : ℕ) [Fact p.Prime] :
    (PadicRegressionLanguage.encodedUnaryRegression p).PolytimeReducesTo
      (RationalRegressionNP.problem p) where
  map := convert
  correct := ordinary_correct p
  polytime := ⟨computableInPolyTime⟩

def affineReduction (p : ℕ) [Fact p.Prime] :
    (PadicRegressionLanguage.encodedUnaryAffineRegression p).PolytimeReducesTo
      (RationalAffineNP.problem p) where
  map := convert
  correct := affine_correct p
  polytime := ⟨computableInPolyTime⟩

theorem ordinary_NPHard (p : ℕ) [Fact p.Prime] : (RationalRegressionNP.problem p).NPHard :=
  EncodedLanguage.NPHard.of_reduction (ordinaryReduction p)
    (FixedPrimeMaxCutMachine.encodedUnaryRegression_NPHard p)

theorem affine_NPHard (p : ℕ) [Fact p.Prime] : (RationalAffineNP.problem p).NPHard :=
  EncodedLanguage.NPHard.of_reduction (affineReduction p)
    (FixedPrimeMaxCutMachine.encodedUnaryAffineRegression_NPHard p)

/-- Thesis `prop:regression-np-complete`, ordinary binary-rational problem. -/
theorem ordinary_NPComplete (p : ℕ) [Fact p.Prime] : (RationalRegressionNP.problem p).NPComplete :=
  ⟨ordinary_NPHard p,RationalRegressionNP.inNP p⟩

/-- Thesis `prop:regression-np-complete`, free-intercept binary-rational problem. -/
theorem affine_NPComplete (p : ℕ) [Fact p.Prime] : (RationalAffineNP.problem p).NPComplete :=
  ⟨affine_NPHard p,RationalAffineNP.inNP p⟩

#print axioms record_eq
#print axioms outputsInTime
#print axioms computableInPolyTime
#print axioms ordinary_NPComplete
#print axioms affine_NPComplete
end
end PhdThesisLean.RationalRegressionComplete
