import PhdThesisLean.RationalDenseData
import LeanNPHardness.BinaryConvertNat

/-!
# Executed binary record assembly

Consume the three unary Boolean headers produced by the dense-data machine.
Compute the entry count by physical unary copying, frame all four naturals,
retain every data bit and append the canonical nonnegative rational threshold.
-/
namespace PhdThesisLean.RationalDenseAssembly
open LeanNPHardness LeanNPHardness.CNF
open Computability hiding FinEncoding finEncodingNatBool finEncodingBoolBool
open Turing hiding TM2ComputableInPolyTime TM2Computable TM2ComputableInTime
open Routines BinaryConvert
open RationalDenseRows (unaryHeader headers)
set_option backward.isDefEq.respectTransparency false

def readH : Bool → CR
  | true => pushList .cnt [.mark]
  | false => popOne .go
def readLoop : CR := loop .go (dispatch .out readH)
def readHeader : CR := seq (pushList .go [.mark]) readLoop

/-- A delimited unary prefix is consumed without reading its suffix. -/
theorem readLoop_exits (n c : ℕ) (tail : List Bool) (S : CS)
    (hi : S .out = unaryHeader n ++ tail) (hc : S .cnt = marks c)
    (hg : S .go = [.mark]) :
    readLoop.ExitsLE S (3*n+4)
      (Function.update (Function.update (Function.update S .out tail) .cnt (marks (c+n))) .go []) := by
  induction n generalizing c S with
  | zero =>
    have hb := dispatch_exitsLE (Γ := CAlpha) .out readH S false tail
      (by simpa [unaryHeader] using hi)
      (popOne_exitsLE (Γ := CAlpha) CStack.go (Function.update S .out tail) 0)
    have he := loop_exitsLE_nil (Γ := CAlpha) CStack.go (dispatch .out readH)
      (Function.update (Function.update S .out tail) .go []) (by simp) 0
    have hb' : (dispatch .out readH).ExitsLE S 2
        (Function.update (Function.update S .out tail) .go []) := by simpa [hg] using hb
    refine ((loop_exitsLE_cons _ _ (by simp [hg]) hb' he).mono (by omega)).congr ?_
    funext k; cases k <;> simp [hc]
  | succ n ih =>
    have hb := dispatch_exitsLE (Γ := CAlpha) .out readH S true (unaryHeader n ++ tail)
      (by simpa [unaryHeader,List.replicate_succ] using hi)
      (pushList_exitsLE (Γ := CAlpha) CStack.cnt [Unary.Sym.mark]
        (Function.update S .out (unaryHeader n ++ tail)) 0)
    have he := ih (c+1)
      (Function.update (Function.update S .out (unaryHeader n ++ tail)) .cnt ([.mark] ++ S .cnt))
      (by simp) (by simp [hc,marks_succ]) (by simp [hg])
    refine ((loop_exitsLE_cons _ _ (by simp [hg]) hb he).mono (by omega)).congr ?_
    funext k; cases k <;> simp [Nat.add_comm,Nat.add_left_comm]

theorem readHeader_exits (n : ℕ) (tail : List Bool) (S : CS)
    (hi : S .out = unaryHeader n ++ tail) (hc : S .cnt = []) (hg : S .go = []) :
    readHeader.ExitsLE S (3*n+5)
      (Function.update (Function.update S .out tail) .cnt (marks n)) := by
  have h := seq_exitsLE _ _ (pushList_exitsLE (Γ := CAlpha) CStack.go [Unary.Sym.mark] S 0)
    (readLoop_exits n 0 tail (Function.update S .go ([.mark] ++ S .go))
      (by simp [hi]) (by simp [hc]) (by simp [hg]))
  refine (h.mono (by omega)).congr ?_
  funext k; cases k <;> simp [hg]

def copyRows : CR := copyAll .cnt .cl .go2 id id id .mark .mark .mark
def copyCols : CR := copyAll .cnt .cl2 .go2 id id id .mark .mark .mark
def addCols : CR := copyAll .cl2 .cnt .go2 id id id .mark .mark .mark
def multiply : CR := loop .cl (seq (popOne .cl) addCols)

/-- Actual copying computes the entry count; the dimension counter is restored. -/
theorem multiply_exits (r d c : ℕ) (S : CS)
    (hr : S .cl = marks r) (hd : S .cl2 = marks d)
    (hc : S .cnt = marks c) (hs : S .go2 = []) :
    multiply.ExitsLE S (r*(4*d+4)+1)
      (Function.update (Function.update S .cl []) .cnt (marks (c+r*d))) := by
  induction r generalizing c S with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    refine (loop_exitsLE_nil (Γ := CAlpha) CStack.cl (seq (popOne .cl) addCols) S (by simp [hr]) 0).congr ?_
    funext k; cases k <;> simp [hr,hc]
  | succ r ih =>
    let S₁ := Function.update S CStack.cl (marks r)
    have hp : (popOne (Γ := CAlpha) CStack.cl).ExitsLE S 1 S₁ := by
      simpa [S₁,hr,marks_succ] using popOne_exitsLE (Γ := CAlpha) CStack.cl S 0
    have ha := (copyAll_exits (Γ := CAlpha) CStack.cl2 CStack.cnt CStack.go2
      id id id Unary.Sym.mark .mark .mark (by decide) (by decide) (by decide)
      (fun _ => rfl) S₁ (by simp [S₁,hs])).le
    have ha' : addCols.ExitsLE S₁ (4*d+2) (Function.update S₁ .cnt (marks (c+d))) := by
      simpa [addCols,S₁,hd,hc,← marks_add,Nat.add_comm] using ha
    have he := ih (c+d) (Function.update S₁ .cnt (marks (c+d)))
      (by simp [S₁]) (by simp [S₁,hd]) (by simp) (by simp [S₁,hs])
    refine ((loop_exitsLE_cons _ _ (by simp [hr,marks_succ]) (seq_exitsLE _ _ hp ha') he).mono (by nlinarith)).congr ?_
    funext k; cases k <;> simp [S₁,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- State notation exposes all private work stacks as empty. -/
def state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) : CS
  | .out => wire | .buf => buf | .cl => marks r | .cl2 => marks d
  | .keep => marks t | .cnt => marks c | _ => []

def binaryRecord (r d t : ℕ) (data : List Bool) : List Bool :=
  BinaryNatLists.encodeNat r ++ BinaryNatLists.encodeNat d ++
    BinaryNatLists.encodeNat (r*(d+1)) ++ data ++
      RationalDenseCoefficientBinary.field false t

theorem read_state (n r d t : ℕ) (tail : List Bool) (buf : List Unary.Sym) :
    readHeader.ExitsLE (state (unaryHeader n ++ tail) buf r d t 0)
      (3*n+5) (state tail buf r d t n) := by
  refine (readHeader_exits n tail _ rfl rfl rfl).congr ?_
  funext k; cases k <;> rfl

theorem emit_state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) :
    emitNat.ExitsLE (state wire buf r d t c) (emitNatCost c)
      (state wire ((frameSyms c).reverse ++ buf) r d t 0) := by
  refine (emitNat_exits c _ rfl rfl rfl rfl rfl rfl).congr ?_
  funext k; cases k <;> rfl

theorem copyRows_state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) :
    (copyRows : CR).ExitsLE (state wire buf r d t c) (4*c+2)
      (state (wire) (buf) (r+c) (d) (t) (c)) := by
  have h := (copyAll_exits (Γ := CAlpha) CStack.cnt CStack.cl CStack.go2 id id id Unary.Sym.mark .mark .mark (by decide) (by decide) (by decide) (fun _ => rfl) (state wire buf r d t c) rfl).le
  refine (h.mono (by simp [state])).congr ?_
  funext k; cases k <;> simp [state,← marks_add,Nat.add_comm]

theorem copyCols_state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) :
    (copyCols : CR).ExitsLE (state wire buf r d t c) (4*c+2)
      (state (wire) (buf) (r) (d+c) (t) (c)) := by
  have h := (copyAll_exits (Γ := CAlpha) CStack.cnt CStack.cl2 CStack.go2 id id id Unary.Sym.mark .mark .mark (by decide) (by decide) (by decide) (fun _ => rfl) (state wire buf r d t c) rfl).le
  refine (h.mono (by simp [state])).congr ?_
  funext k; cases k <;> simp [state,← marks_add,Nat.add_comm]

theorem incrementCols_state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) :
    (pushList .cl2 [.mark] : CR).ExitsLE (state wire buf r d t c) (1)
      (state (wire) (buf) (r) (d+1) (t) (c)) := by
  have h := (pushList_exits (Γ := CAlpha) CStack.cl2 [Unary.Sym.mark] (state wire buf r d t c)).le
  refine (h.mono (by simp)).congr ?_
  funext k; cases k <;> simp [state,marks_succ]

theorem saveThreshold_state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) :
    (moveAll .cnt .keep id .mark : CR).ExitsLE (state wire buf r d t c) (2*c+1)
      (state (wire) (buf) (r) (d) (t+c) (0)) := by
  have h := (moveAll_exits (Γ := CAlpha) CStack.cnt CStack.keep (by decide) id Unary.Sym.mark (state wire buf r d t c)).le
  refine (h.mono (by simp [state])).congr ?_
  funext k; cases k <;> simp [state,← marks_add,Nat.add_comm]

theorem multiply_state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) :
    (multiply : CR).ExitsLE (state wire buf r d t c) (r*(4*d+4)+1)
      (state (wire) (buf) (0) (d) (t) (c+r*d)) := by
  refine (multiply_exits r d c _ rfl rfl rfl rfl).congr ?_
  funext k; cases k <;> simp [state]

theorem clearCols_state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) :
    (drain .cl2 : CR).ExitsLE (state wire buf r d t c) (2*d+1)
      (state (wire) (buf) (r) (0) (t) (c)) := by
  have h := (drain_exits (Γ := CAlpha) CStack.cl2 (state wire buf r d t c)).le
  refine (h.mono (by simp [state])).congr ?_
  funext k; cases k <;> simp [state]

theorem retainData_state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) :
    (moveAll .out .buf b2s .mark : CR).ExitsLE (state wire buf r d t c) (2*wire.length+1)
      (state ([]) (wire.reverse.map b2s ++ buf) (r) (d) (t) (c)) := by
  have h := (moveAll_exits (Γ := CAlpha) CStack.out CStack.buf (by decide) b2s Unary.Sym.mark (state wire buf r d t c)).le
  refine (h.mono (by simp [state])).congr ?_
  funext k; cases k <;> simp [state,List.map_reverse]

theorem emitSign_state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) :
    (pushList .buf [.neg] : CR).ExitsLE (state wire buf r d t c) (1)
      (state (wire) (.neg :: buf) (r) (d) (t) (c)) := by
  have h := (pushList_exits (Γ := CAlpha) CStack.buf [Unary.Sym.neg] (state wire buf r d t c)).le
  refine (h.mono (by simp)).congr ?_
  funext k; cases k <;> simp [state]

theorem loadThreshold_state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) :
    (moveAll .keep .cnt id .mark : CR).ExitsLE (state wire buf r d t c) (2*t+1)
      (state (wire) (buf) (r) (d) (0) (c+t)) := by
  have h := (moveAll_exits (Γ := CAlpha) CStack.keep CStack.cnt (by decide) id Unary.Sym.mark (state wire buf r d t c)).le
  refine (h.mono (by simp [state])).congr ?_
  funext k; cases k <;> simp [state,← marks_add,Nat.add_comm]

theorem emitDenominator_state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) :
    (pushList .buf [.pos,.neg,.pos] : CR).ExitsLE (state wire buf r d t c) (1)
      (state (wire) ([.pos,.neg,.pos] ++ buf) (r) (d) (t) (c)) := by
  have h := (pushList_exits (Γ := CAlpha) CStack.buf [Unary.Sym.pos,.neg,.pos] (state wire buf r d t c)).le
  refine (h.mono (by simp)).congr ?_
  funext k; cases k <;> simp [state]

theorem restoreOutput_state (wire : List Bool) (buf : List Unary.Sym) (r d t c : ℕ) :
    (moveAll .buf .out s2b false : CR).ExitsLE (state wire buf r d t c) (2*buf.length+1)
      (state (buf.reverse.map s2b ++ wire) ([]) (r) (d) (t) (c)) := by
  have h := (moveAll_exits (Γ := CAlpha) CStack.buf CStack.out (by decide) s2b false (state wire buf r d t c)).le
  refine (h.mono (by simp [state])).congr ?_
  funext k; cases k <;> simp [state,List.map_reverse]


def assembler : CR :=
  seq (readHeader) <| seq (copyRows) <| seq (emitNat) <| seq (readHeader) <| seq (copyCols) <| seq (emitNat) <| seq (pushList .cl2 [.mark]) <| seq (readHeader) <| seq (moveAll .cnt .keep id .mark) <| seq (multiply) <| seq (drain .cl2) <| seq (emitNat) <| seq (moveAll .out .buf b2s .mark) <| seq (pushList .buf [.neg]) <| seq (moveAll .keep .cnt id .mark) <| seq (emitNat) <| seq (pushList .buf [.pos,.neg,.pos]) <| (moveAll .buf .out s2b false)

def assemblyCost (r d t z : ℕ) : ℕ :=
  (3*r+5)+(4*r+2)+emitNatCost r+
  (3*d+5)+(4*d+2)+emitNatCost d+1+
  (3*t+5)+(2*t+1)+(r*(4*(d+1)+4)+1)+(2*(d+1)+1)+
  emitNatCost (r*(d+1))+(2*z+1)+1+(2*t+1)+emitNatCost t+1+
  (2*(3+(frameSyms t).length+1+z+(frameSyms (r*(d+1))).length+
    (frameSyms d).length+(frameSyms r).length)+1)

theorem assembler_exits (r d t : ℕ) (data : List Bool) :
    assembler.ExitsLE (state (headers r d t ++ data) [] 0 0 0 0)
      (assemblyCost r d t data.length) (state (binaryRecord r d t data) [] 0 0 0 0) := by
  have h0 := read_state r 0 0 0 (unaryHeader d ++ unaryHeader t ++ data) []
  have h1 := copyRows_state (unaryHeader d ++ unaryHeader t ++ data) ([]) (0) (0) (0) (r)
  have h2 := emit_state (unaryHeader d ++ unaryHeader t ++ data) ([]) (r) (0) (0) (r)
  have h3 := read_state d r 0 0 (unaryHeader t ++ data) ((frameSyms r).reverse)
  have h4 := copyCols_state (unaryHeader t ++ data) ((frameSyms r).reverse) (r) (0) (0) (d)
  have h5 := emit_state (unaryHeader t ++ data) ((frameSyms r).reverse) (r) (d) (0) (d)
  have h6 := incrementCols_state (unaryHeader t ++ data) ((frameSyms d).reverse ++ (frameSyms r).reverse) (r) (d) (0) (0)
  have h7 := read_state t (r) (d+1) (0) data ((frameSyms d).reverse ++ (frameSyms r).reverse)
  have h8 := saveThreshold_state (data) ((frameSyms d).reverse ++ (frameSyms r).reverse) (r) (d+1) (0) (t)
  have h9 := multiply_state (data) ((frameSyms d).reverse ++ (frameSyms r).reverse) (r) (d+1) (t) (0)
  have h10 := clearCols_state (data) ((frameSyms d).reverse ++ (frameSyms r).reverse) (0) (d+1) (t) (r*(d+1))
  have h11 := emit_state (data) ((frameSyms d).reverse ++ (frameSyms r).reverse) (0) (0) (t) (r*(d+1))
  have h12 := retainData_state (data) ((frameSyms (r*(d+1))).reverse ++ (frameSyms d).reverse ++ (frameSyms r).reverse) (0) (0) (t) (0)
  have h13 := emitSign_state ([]) (data.reverse.map b2s ++ (frameSyms (r*(d+1))).reverse ++ (frameSyms d).reverse ++ (frameSyms r).reverse) (0) (0) (t) (0)
  have h14 := loadThreshold_state ([]) (.neg :: (data.reverse.map b2s ++ (frameSyms (r*(d+1))).reverse ++ (frameSyms d).reverse ++ (frameSyms r).reverse)) (0) (0) (t) (0)
  have h15 := emit_state ([]) (.neg :: (data.reverse.map b2s ++ (frameSyms (r*(d+1))).reverse ++ (frameSyms d).reverse ++ (frameSyms r).reverse)) (0) (0) (0) (t)
  have h16 := emitDenominator_state ([]) ((frameSyms t).reverse ++ (.neg :: (data.reverse.map b2s ++ (frameSyms (r*(d+1))).reverse ++ (frameSyms d).reverse ++ (frameSyms r).reverse))) (0) (0) (0) (0)
  have h17 := restoreOutput_state ([]) ([.pos,.neg,.pos] ++ (frameSyms t).reverse ++ (.neg :: (data.reverse.map b2s ++ (frameSyms (r*(d+1))).reverse ++ (frameSyms d).reverse ++ (frameSyms r).reverse))) (0) (0) (0) (0)
  simp only [Nat.zero_add, List.append_nil, List.append_assoc] at h1 h2 h4 h8 h9 h14 h17
  simp only [List.append_assoc] at h0 h3 h5 h6 h7 h10 h11 h12 h13 h15 h16
  have h := seq_exitsLE _ _ h0 (seq_exitsLE _ _ h1 (seq_exitsLE _ _ h2 (seq_exitsLE _ _ h3 (seq_exitsLE _ _ h4 (seq_exitsLE _ _ h5 (seq_exitsLE _ _ h6 (seq_exitsLE _ _ h7 (seq_exitsLE _ _ h8 (seq_exitsLE _ _ h9 (seq_exitsLE _ _ h10 (seq_exitsLE _ _ h11 (seq_exitsLE _ _ h12 (seq_exitsLE _ _ h13 (seq_exitsLE _ _ h14 (seq_exitsLE _ _ h15 (seq_exitsLE _ _ h16 (h17)))))))))))))))))
  simp only [headers, List.append_assoc]
  change assembler.ExitsLE (state (unaryHeader r ++ (unaryHeader d ++ (unaryHeader t ++ data))) [] 0 0 0 0) _ _
  refine (h.mono (by simp only [assemblyCost, List.length_append, List.length_cons,
    List.length_nil, List.length_map, List.length_reverse]; omega)).congr ?_
  funext k; cases k <;> simp [state,binaryRecord,frameSyms,
    RationalDenseCoefficientBinary.field,List.map_map,Function.comp_def,
    List.append_assoc,List.reverse_append,List.reverse_cons]
  constructor <;> rfl


theorem frame_length (n : ℕ) : (frameSyms n).length ≤ 2*n+1 := by
  have h := bitsOf_length_le n
  rw [bitsOf_eq] at h
  simp only [frameSyms,List.length_map,BinaryNatLists.encodeNat,BinaryNatLists.frame,
    List.length_append,List.length_replicate,List.length_cons]
  omega

/-- Bit moves are linear in the retained data; unary header arithmetic has a
quartic bound, including the framing of the computed product. -/
theorem assemblyCost_le (r d t z : ℕ) :
    assemblyCost r d t z ≤ 300*(r+d+t+2)^4+4*z := by
  have hr := frame_length r
  have hd := frame_length d
  have ht := frame_length t
  have hp := frame_length (r*(d+1))
  let s := r+d+t+2
  have hrs : r+1 ≤ s := by dsimp [s]; omega
  have hds : d+1 ≤ s := by dsimp [s]; omega
  have hts : t+1 ≤ s := by dsimp [s]; omega
  have hprod : r*(d+1)+1 ≤ s^2 := by
    have := Nat.mul_le_mul hrs hds
    have : (r+1)*(d+1) ≤ s^2 := by nlinarith
    nlinarith
  have hr2 := Nat.pow_le_pow_left hrs 2
  have hd2 := Nat.pow_le_pow_left hds 2
  have ht2 := Nat.pow_le_pow_left hts 2
  have hp2 := Nat.pow_le_pow_left hprod 2
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hs2 : s ≤ s^2 := by nlinarith
  have hs4 : s^2 ≤ s^4 := by nlinarith [Nat.zero_le (s^2)]
  unfold assemblyCost emitNatCost
  change _ ≤ 300*s^4+4*z
  nlinarith [show (s^2)^2 = s^4 by ring]

def computer : FinTM2 := toMachine assembler .out .out

noncomputable def outputsInTime (r d t : ℕ) (data : List Bool) :
    TM2OutputsInTime computer (headers r d t ++ data)
      (some (binaryRecord r d t data)) (300*(r+d+t+2)^4+4*data.length) := by
  apply toMachine_outputsInTime_le assembler .out .out
  have h := (assembler_exits r d t data).mono (assemblyCost_le r d t data.length)
  have hi : (initList computer (headers r d t ++ data)).stk = state (headers r d t ++ data) [] 0 0 0 0 := by
    funext k; cases k <;> rfl
  have ho : (haltList computer (binaryRecord r d t data)).stk = state (binaryRecord r d t data) [] 0 0 0 0 := by
    funext k; cases k <;> rfl
  change assembler.ExitsLE (initList computer (headers r d t ++ data)).stk _
    (haltList computer (binaryRecord r d t data)).stk
  rw [hi,ho]
  exact h

#print axioms multiply_exits
#print axioms assembler_exits
#print axioms outputsInTime

end PhdThesisLean.RationalDenseAssembly
