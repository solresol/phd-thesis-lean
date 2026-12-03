import PhdThesisLean.RationalRegressionComplete

/-! Positive-dimensional instances give exactly the thesis's r,d ≥ 1 boundary.
The subtype uses the same bits and the same verifier machines. Its semantic
decoder is not executed or charged as a computational operation. -/
namespace PhdThesisLean.RationalPositiveComplete
open LeanNPHardness RationalRegressionComplete RationalDenseReduction
open scoped BigOperators Matrix
open RationalWitnessEncoding
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Restrict the instance universe while preserving the literal encoding. -/
def restrictedEncoding {α : Type} (enc : FinEncoding α) (P : α → Prop) :
    FinEncoding {x : α // P x} := by
  classical
  exact {
    Γ := enc.Γ
    ΓFin := enc.ΓFin
    encode x := enc.encode x.val
    decode bits := (enc.decode bits).bind fun x => if h : P x then some ⟨x,h⟩ else none
    decode_encode x := by simp [enc.decode_encode,x.property] }

def restrictedProblem {α : Type} (problem : EncodedLanguage α) (P : α → Prop) :
    EncodedLanguage {x : α // P x} where
  encoding := restrictedEncoding problem.encoding P
  accepts x := problem.accepts x.val

/-- Restriction changes neither input bits, certificate bounds nor machine runs. -/
def restrictedVerifier {α : Type} (problem : EncodedLanguage α) (P : α → Prop)
    (v : EncodedLanguage.PolytimeVerifier problem) :
    EncodedLanguage.PolytimeVerifier (restrictedProblem problem P) where
  verify x := v.verify (x.1.val,x.2)
  certificateBound := v.certificateBound
  sound x w h := v.sound x.val w h
  complete x h := v.complete x.val h
  polytime := by
    obtain ⟨c⟩ := v.polytime
    exact ⟨{
      tm := c.tm
      inputAlphabet := c.inputAlphabet
      outputAlphabet := c.outputAlphabet
      time := c.time
      outputsFun x := c.outputsFun (x.1.val,x.2) }⟩

def Positive (x : RationalRegressionNP.Instance) : Prop :=
  ∃ (r d : ℕ) (A : Matrix (Fin r) (Fin d) ℚ) (y : Fin r → ℚ) (B : ℚ),
    0 < r ∧ 0 < d ∧ x.val = encodeInput A y B

abbrev Instance := {x : RationalRegressionNP.Instance // Positive x}

def ordinary (p : ℕ) [Fact p.Prime] := restrictedProblem (RationalRegressionNP.problem p) Positive
def affine (p : ℕ) [Fact p.Prime] := restrictedProblem (RationalAffineNP.problem p) Positive

def convertPositive (x : List PadicRegressionLanguage.Row × ℕ) : Instance :=
  ⟨convert x,⟨_,_,design x,targets x,x.2,paddedRows_pos x.1,sourceLength_pos x,rfl⟩⟩

def computableInPolyTime :
    TM2ComputableInPolyTime PadicRegressionLanguage.unaryEncoding
      (restrictedEncoding RationalRegressionNP.encoding Positive) convertPositive where
  tm := RationalRegressionComplete.computableInPolyTime.tm
  inputAlphabet := RationalRegressionComplete.computableInPolyTime.inputAlphabet
  outputAlphabet := RationalRegressionComplete.computableInPolyTime.outputAlphabet
  time := RationalRegressionComplete.computableInPolyTime.time
  outputsFun x := RationalRegressionComplete.computableInPolyTime.outputsFun x

def ordinaryReduction (p : ℕ) [Fact p.Prime] :
    (PadicRegressionLanguage.encodedUnaryRegression p).PolytimeReducesTo (ordinary p) where
  map := convertPositive
  correct := ordinary_correct p
  polytime := ⟨computableInPolyTime⟩

def affineReduction (p : ℕ) [Fact p.Prime] :
    (PadicRegressionLanguage.encodedUnaryAffineRegression p).PolytimeReducesTo (affine p) where
  map := convertPositive
  correct := affine_correct p
  polytime := ⟨computableInPolyTime⟩

/-- Exact thesis dimension boundary, with original binary rational encoding. -/
theorem ordinary_NPComplete (p : ℕ) [Fact p.Prime] : (ordinary p).NPComplete :=
  ⟨EncodedLanguage.NPHard.of_reduction (ordinaryReduction p)
    (FixedPrimeMaxCutMachine.encodedUnaryRegression_NPHard p),
    ⟨restrictedVerifier _ Positive (RationalRegressionNP.polytimeVerifier p)⟩⟩

/-- Exact thesis dimension boundary and a free rational intercept. -/
theorem affine_NPComplete (p : ℕ) [Fact p.Prime] : (affine p).NPComplete := by
  refine ⟨EncodedLanguage.NPHard.of_reduction (affineReduction p)
    (FixedPrimeMaxCutMachine.encodedUnaryAffineRegression_NPHard p),?_⟩
  obtain ⟨v⟩ := RationalAffineNP.inNP p
  exact ⟨restrictedVerifier _ Positive v⟩

/-- Membership for the concrete matrix statement in the thesis. -/
theorem ordinary_accepts {r d : ℕ} (p : ℕ) [Fact p.Prime]
    (A : Matrix (Fin r) (Fin d) ℚ) (y : Fin r → ℚ) (B : ℚ)
    (hr : 0 < r) (hd : 0 < d) :
    (ordinary p).accepts ⟨RationalRegressionNP.original A y B hr,⟨r,d,A,y,B,hr,hd,rfl⟩⟩ ↔
      ∃ β : Fin d → ℚ, RationalWitnesses.loss p A y β ≤ B :=
  RationalRegressionNP.accepts_original_iff p A y B hr

theorem affine_accepts {r d : ℕ} (p : ℕ) [Fact p.Prime]
    (A : Matrix (Fin r) (Fin d) ℚ) (y : Fin r → ℚ) (B : ℚ)
    (hr : 0 < r) (hd : 0 < d) :
    (affine p).accepts ⟨RationalRegressionNP.original A y B hr,⟨r,d,A,y,B,hr,hd,rfl⟩⟩ ↔
      ∃ c : ℚ, ∃ β : Fin d → ℚ, ∑ i, padicNorm p (y i - ((A *ᵥ β) i + c)) ≤ B :=
  RationalAffineNP.accepts_original_iff p A y B hr

#print axioms ordinary_NPComplete
#print axioms affine_NPComplete
#print axioms ordinary_accepts
#print axioms affine_accepts
end
end PhdThesisLean.RationalPositiveComplete
