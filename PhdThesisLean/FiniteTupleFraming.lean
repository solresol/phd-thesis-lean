import PhdThesisLean.FiniteTupleMachine

/-!
Convert delimited tuple fields to the count-prefixed Boolean tuple consumed by
finite-table lookup. The machine computes the count by binary carries, retains
every payload bit, frames the count, and clears all workspace. This does not
validate rational fields or prepare coordinates from the original objective.
-/
namespace PhdThesisLean.FiniteTupleFraming
open Computability Turing StateTransition LeanNPHardness
open LeanNPHardness.MachinePrimitives
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Wire := Option Bool
abbrev Word := List Bool

def count : List Wire → ℕ
  | [] => 0 | none::bs => count bs+1 | some _::bs => count bs
def payload (bs : List Wire) : Word := bs.filterMap id
def output (bs : List Wire) : Word := BinaryNatLists.encodeNat (count bs) ++ payload bs

inductive Stack | input | saved | counter | work | tally | output deriving DecidableEq, Fintype
inductive Label | scan | carry | restore | payload | count | bits | prefix deriving DecidableEq, Fintype
structure State where
  cell : Option Wire := none
  bit : Option Bool := none
  mark : Option Unit := none
  deriving DecidableEq, Fintype
def initial : State := ⟨none,none,none⟩
def Alphabet : Stack → Type | .input => Wire | .tally => Unit | _ => Bool
def reset (next : TM2.Stmt Alphabet Label State) : TM2.Stmt Alphabet Label State :=
  .load (fun _ => initial) next
def go (l : Label) : TM2.Stmt Alphabet Label State := reset (.goto fun _ => l)
def program : Label → TM2.Stmt Alphabet Label State
  | .scan => .pop .input (fun s c => {s with cell := c}) <|
      .branch (fun s => s.cell.isSome)
        (.branch (fun s => (s.cell.getD none).isSome)
          (.push .saved (fun s => (s.cell.getD none).getD false) (go .scan))
          (go .carry)) (go .payload)
  | .carry => .pop .counter (fun s b => {s with bit := b}) <|
      .branch (fun s => s.bit.getD false)
        (.push .work (fun _ => false) (go .carry))
        (.push .counter (fun _ => true) (go .restore))
  | .restore => .pop .work (fun s b => {s with bit := b}) <|
      .branch (fun s => s.bit.isSome)
        (.push .counter (fun s => s.bit.getD false) (go .restore)) (go .scan)
  | .payload => .pop .saved (fun s b => {s with bit := b}) <|
      .branch (fun s => s.bit.isSome)
        (.push .output (fun s => s.bit.getD false) (go .payload)) (go .count)
  | .count => .pop .counter (fun s b => {s with bit := b}) <|
      .branch (fun s => s.bit.isSome)
        (.push .work (fun s => s.bit.getD false) <|
          .push .tally (fun _ => ()) (go .count)) (go .bits)
  | .bits => .pop .work (fun s b => {s with bit := b}) <|
      .branch (fun s => s.bit.isSome)
        (.push .output (fun s => s.bit.getD false) (go .bits))
        (.push .output (fun _ => false) (go .prefix))
  | .prefix => .pop .tally (fun s b => {s with mark := b}) <|
      .branch (fun s => s.mark.isSome)
        (.push .output (fun _ => true) (go .prefix)) (reset .halt)

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .scan
  σ := State
  initialState := initial
  Γk₀Fin := inferInstanceAs (Fintype Wire)
  m := program

def contents (i : List Wire) (s c w : Word) (n : ℕ) (o : Word) : (k : Stack) → List (Alphabet k)
  | .input => i | .saved => s | .counter => c | .work => w
  | .tally => List.replicate n () | .output => o
def cfg (l : Option Label) (i : List Wire) (s c w : Word) (n : ℕ) (o : Word) : computer.Cfg :=
  ⟨l, initial, contents i s c w n o⟩
abbrev Run (a b : computer.Cfg) (t : ℕ) := EvalsToInTime computer.step a (some b) t
def one {a b : computer.Cfg} (h : computer.step a = some b) : Run a b 1 :=
  { steps := 1, evals_in_steps := by simpa [Function.iterate_one] using! h, steps_le_m := le_rfl }
def seq {a b c : computer.Cfg} {m n : ℕ} (h : Run a b m) (h' : Run b c n) : Run a c (m+n) := by
  simpa [Nat.add_comm] using! EvalsToInTime.trans computer.step m n a b (some c) h h'
local macro "machine_step" : tactic => `(tactic|
  (simp [computer, FinTM2.step, cfg, program, contents, Alphabet, initial, reset, go,
    Function.update,List.replicate_succ]
   <;> first | rfl | (funext k; cases k <;> rfl)))

def restore_run (w c : Word) (i : List Wire) (s : Word) :
    Run (cfg (some .restore) i s c w 0 [])
      (cfg (some .scan) i s (w.reverse++c) [] 0 []) (w.length+1) := by
  induction w generalizing c with
  | nil => exact one (by machine_step)
  | cons b w ih =>
      have h : Run (cfg (some .restore) i s c (b::w) 0 [])
          (cfg (some .restore) i s (b::c) w 0 []) 1 := one (by machine_step)
      simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using seq h (ih (b::c))

def carry_run (c w : Word) (i : List Wire) (s : Word) :
    Run (cfg (some .carry) i s c w 0 [])
      (cfg (some .scan) i s (w.reverse++binarySuccBits c) [] 0 [])
      (2*c.length+w.length+2) := by
  induction c generalizing w with
  | nil =>
      have h : Run (cfg (some .carry) i s [] w 0 [])
          (cfg (some .restore) i s [true] w 0 []) 1 := one (by machine_step)
      simpa [binarySuccBits,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using seq h (restore_run w [true] i s)
  | cons b c ih =>
      cases b with
      | false =>
          have h : Run (cfg (some .carry) i s (false::c) w 0 [])
              (cfg (some .restore) i s (true::c) w 0 []) 1 := one (by machine_step)
          apply evalsToInTimeMono (by simpa [binarySuccBits] using! seq h (restore_run w (true::c) i s))
          simp; omega
      | true =>
          have h : Run (cfg (some .carry) i s (true::c) w 0 [])
              (cfg (some .carry) i s c (false::w) 0 []) 1 := one (by machine_step)
          convert seq h (ih (false::w)) using 1
          · simp [binarySuccBits,List.reverse_cons,List.append_assoc]
          · simp only [List.length_cons]; omega

def scanTime : List Wire → ℕ → ℕ
  | [], _ => 1
  | some _::bs,n => 1+scanTime bs n
  | none::bs,n => 2*(Computability.encodeNat n).length+3+scanTime bs (n+1)

def scan_run (bs : List Wire) (n : ℕ) (s : Word) :
    Run (cfg (some .scan) bs s (Computability.encodeNat n) [] 0 [])
      (cfg (some .payload) [] ((payload bs).reverse++s)
        (Computability.encodeNat (n+count bs)) [] 0 []) (scanTime bs n) := by
  induction bs generalizing n s with
  | nil => exact one (by machine_step)
  | cons b bs ih =>
      cases b with
      | none =>
          have h : Run (cfg (some .scan) (none::bs) s (Computability.encodeNat n) [] 0 [])
              (cfg (some .carry) bs s (Computability.encodeNat n) [] 0 []) 1 := one (by machine_step)
          have hc := carry_run (Computability.encodeNat n) [] bs s
          simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.add_zero,binarySuccBits_encodeNat] at hc
          convert seq (seq h hc) (ih (n+1) s) using 1
          · simp [count,payload,Nat.add_assoc,Nat.add_comm]
          · simp only [scanTime]; omega
      | some b =>
          have h : Run (cfg (some .scan) (some b::bs) s (Computability.encodeNat n) [] 0 [])
              (cfg (some .scan) bs (b::s) (Computability.encodeNat n) [] 0 []) 1 := one (by machine_step)
          simpa [scanTime,count,payload,List.reverse_cons,List.append_assoc] using seq h (ih n (b::s))

theorem scanTime_le (bs : List Wire) (n : ℕ) :
    scanTime bs n ≤ 4*bs.length*(n+bs.length+1)+1 := by
  induction bs generalizing n with
  | nil => simp [scanTime]
  | cons b bs ih =>
      cases b with
      | none =>
          have h := ih (n+1)
          have hb := BinaryNatLists.encodeNat_length_le n
          simp only [scanTime,List.length_cons]
          nlinarith
      | some b =>
          have h := ih n
          simp only [scanTime,List.length_cons]
          nlinarith

def payload_run (s o c : Word) :
    Run (cfg (some .payload) [] s c [] 0 o)
      (cfg (some .count) [] [] c [] 0 (s.reverse++o)) (s.length+1) := by
  induction s generalizing o with
  | nil => exact one (by machine_step)
  | cons b s ih =>
      have h : Run (cfg (some .payload) [] (b::s) c [] 0 o)
          (cfg (some .payload) [] s c [] 0 (b::o)) 1 := one (by machine_step)
      simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using seq h (ih (b::o))

def count_run (c w o : Word) (n : ℕ) :
    Run (cfg (some .count) [] [] c w n o)
      (cfg (some .bits) [] [] [] (c.reverse++w) (n+c.length) o) (c.length+1) := by
  induction c generalizing w n with
  | nil => exact one (by machine_step)
  | cons b c ih =>
      have h : Run (cfg (some .count) [] [] (b::c) w n o)
          (cfg (some .count) [] [] c (b::w) (n+1) o) 1 := one (by machine_step)
      simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using seq h (ih (b::w) (n+1))

def bits_run (w o : Word) (n : ℕ) :
    Run (cfg (some .bits) [] [] [] w n o)
      (cfg (some .prefix) [] [] [] [] n (false::(w.reverse++o))) (w.length+1) := by
  induction w generalizing o with
  | nil => exact one (by machine_step)
  | cons b w ih =>
      have h : Run (cfg (some .bits) [] [] [] (b::w) n o)
          (cfg (some .bits) [] [] [] w n (b::o)) 1 := one (by machine_step)
      simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using seq h (ih (b::o))

def prefix_run (n : ℕ) (o : Word) :
    Run (cfg (some .prefix) [] [] [] [] n o)
      (cfg none [] [] [] [] 0 (List.replicate n true++o)) (n+1) := by
  induction n generalizing o with
  | zero => exact one (by machine_step)
  | succ n ih =>
      have h : Run (cfg (some .prefix) [] [] [] [] (n+1) o)
          (cfg (some .prefix) [] [] [] [] n (true::o)) 1 := one (by machine_step)
      simpa [List.replicate_succ',List.append_assoc,Nat.add_comm] using seq h (ih (true::o))

def finish_run (s c : Word) :
    Run (cfg (some .payload) [] s c [] 0 [])
      (cfg none [] [] [] [] 0 (BinaryNatLists.frame c++s.reverse))
      (s.length+3*c.length+4) := by
  have hp := payload_run s [] c
  have hc := count_run c [] s.reverse 0
  have hb := bits_run c.reverse s.reverse c.length
  have hf := prefix_run c.length (false::(c++s.reverse))
  simp only [List.append_nil,List.reverse_reverse,Nat.zero_add] at hp hc hb
  have h := seq hp (seq hc (seq hb hf))
  convert h using 1
  · simp [BinaryNatLists.frame,List.append_assoc]
  · simp only [List.length_reverse]; omega

theorem count_payload_length (bs : List Wire) : count bs+(payload bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp_all [count,payload] <;> omega

/-- Total machine execution, including binary carries, framing and cleanup. -/
def outputsInTime (bs : List Wire) :
    TM2OutputsInTime computer bs (some (output bs)) (8*(bs.length+1)^2) := by
  have hs := scan_run bs 0 []
  simp only [List.append_nil,Nat.zero_add] at hs
  have h := seq hs
    (finish_run (payload bs).reverse (Computability.encodeNat (count bs)))
  have hi : initList computer bs = cfg (some .scan) bs [] [] [] 0 [] := by
    unfold initList cfg; congr; funext k; cases k <;> rfl
  have ho : haltList computer (output bs) = cfg none [] [] [] [] 0 (output bs) := by
    unfold haltList cfg; congr; funext k; cases k <;> rfl
  refine { steps := h.steps, evals_in_steps := ?_, steps_le_m := h.steps_le_m.trans ?_ }
  · simp only [Option.map_some]
    rw [hi,ho]
    simpa [output,BinaryNatLists.encodeNat,Computability.encodeNat,Computability.encodeNum] using! h.evals_in_steps
  · have ht := scanTime_le bs 0
    have hl := count_payload_length bs
    have hb := BinaryNatLists.encodeNat_length_le (count bs)
    simp only [List.length_reverse]
    nlinarith

/-- The only added payload is the existing canonical count prefix. -/
theorem output_length (bs : List Wire) : (output bs).length ≤ 3*bs.length+1 := by
  have h := count_payload_length bs
  have hb := BinaryNatLists.natWireSize_le_two_mul_add_one (count bs)
  simp only [output,List.length_append,BinaryNatLists.encodeNat_length]
  omega

theorem count_fields (ws : List Word) : count (FiniteTuple.fields ws) = ws.length := by
  have hf (w : Word) (rest : List Wire) : count (FiniteTuple.field w++rest) = count rest+1 := by
    induction w <;> simp_all [FiniteTuple.field,count]
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [FiniteTuple.fields_cons,hf,ih]; rfl

theorem payload_fields (ws : List Word) : payload (FiniteTuple.fields ws) = ws.flatten := by
  simp [payload,FiniteTuple.fields,FiniteTuple.field,List.filterMap_flatMap,List.filterMap_append]

/-- Exact canonical rational tuple, including empty tuples and repeated values. -/
theorem output_rationals (xs : List ℚ) :
    output (FiniteTuple.fields (xs.map RationalWitnessEncoding.encodeRat)) =
      RationalWitnessEncoding.encodeRats xs := by
  simp [output,count_fields,payload_fields,RationalWitnessEncoding.encodeRats,List.flatMap]

def rationalOutputsInTime (xs : List ℚ) :
    TM2OutputsInTime computer (FiniteTuple.fields (xs.map RationalWitnessEncoding.encodeRat))
      (some (RationalWitnessEncoding.encodeRats xs))
      (8*((FiniteTuple.fields (xs.map RationalWitnessEncoding.encodeRat)).length+1)^2) := by
  simpa only [output_rationals] using outputsInTime (FiniteTuple.fields (xs.map RationalWitnessEncoding.encodeRat))

/-- A reusable total polynomial-time pass on raw delimited storage. -/
noncomputable def computableInPolyTime :
    LeanNPHardness.TM2ComputableInPolyTime RationalFractionPrefix.Machine.outputEncoding
      MachinePrimitives.RawBoolList.finEncoding output where
  tm := computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 8*(Polynomial.X+1)^2
  outputsFun bs := by
    simpa [RationalFractionPrefix.Machine.outputEncoding,MachinePrimitives.RawBoolList.finEncoding,
      Equiv.refl] using! outputsInTime bs

/-- Selected field storage includes every repetition but stays quadratic. -/
theorem selected_length (ws : List Word) (is : List (Fin ws.length)) :
    (FiniteTuple.fields (FiniteTuple.selected ws is)).length ≤
      is.length*(FiniteTuple.fields ws).length := by
  induction is with
  | nil => simp [FiniteTuple.selected,FiniteTuple.fields]
  | cons i is ih =>
      have split := FiniteTuple.split_at ws i
      have hfield : (FiniteTuple.field ws[i.val]).length ≤ (FiniteTuple.fields ws).length := by
        conv_rhs => rw [split]
        simp only [FiniteTuple.fields_append,FiniteTuple.fields_cons,List.length_append]
        omega
      simp only [FiniteTuple.selected,List.map_cons,FiniteTuple.fields_cons,List.length_append,
        List.length_cons] at *
      nlinarith

def traversal : TM2ComputableAux FiniteTuple.Source Wire where
  tm := FiniteTuple.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
def framing : TM2ComputableAux Wire Bool where
  tm := computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
def tupleComputer : FinTM2 := MachineComposition.compositionMachine traversal framing

/-- Traverse all coordinates, transfer the delimited fields, and compute their
binary count prefix on one composed finite machine. Source preparation is not
included: the assignment fields and unary valid indices are already stored. -/
noncomputable def tupleOutputsInTime (xs : List ℚ) (is : List (Fin xs.length)) :
    let src := FiniteTuple.input (xs.map RationalWitnessEncoding.encodeRat) (is.map Fin.val)
    TM2OutputsInTime tupleComputer src
      (some (RationalWitnessEncoding.encodeRats (is.map fun i => xs[i.val])))
      (8*(src.length^2+1)^2+7*src.length^2+8*src.length+9) := by
  let src := FiniteTuple.input (xs.map RationalWitnessEncoding.encodeRat) (is.map Fin.val)
  let mid := FiniteTuple.fields ((is.map fun i => xs[i.val]).map RationalWitnessEncoding.encodeRat)
  have hfirst := FiniteTuple.rationalOutputsInTime xs is
  have hsecond := rationalOutputsInTime (is.map fun i => xs[i.val])
  have hsecond' : TM2OutputsInTime framing.tm
      (mid.map (MachineComposition.middleAlphabetEquiv traversal framing))
      (some (RationalWitnessEncoding.encodeRats (is.map fun i => xs[i.val])))
      (8*(mid.length+1)^2) := by
    have he : mid.map (MachineComposition.middleAlphabetEquiv traversal framing) = mid := by
      induction mid with
      | nil => rfl
      | cons b bs ih => change b :: bs.map _ = b :: bs; rw [ih]
    rw [he]
    exact hsecond
  have h := MachineComposition.compositionMachine_outputsInTime traversal framing src mid
    (RationalWitnessEncoding.encodeRats (is.map fun i => xs[i.val]))
    (3*src.length^2+8*src.length+5) (8*(mid.length+1)^2) hfirst hsecond'
  have hm : mid.length ≤ src.length^2 := by
    let js : List (Fin (xs.map RationalWitnessEncoding.encodeRat).length) :=
      is.map fun i => ⟨i.val,by simp [i.isLt]⟩
    have hl := selected_length (xs.map RationalWitnessEncoding.encodeRat) js
    simp only [js,FiniteTuple.selected,List.map_map,List.getElem_map,List.length_map,
      Function.comp_def] at hl
    replace hl : mid.length ≤ is.length*(FiniteTuple.fields (xs.map RationalWitnessEncoding.encodeRat)).length := by
      simpa [mid,List.map_map,Function.comp_def] using hl
    have hk : is.length ≤ src.length := by
      simp only [src,FiniteTuple.input,List.length_append,List.length_map,FiniteTuple.indices_length]
      omega
    have hf : (FiniteTuple.fields (xs.map RationalWitnessEncoding.encodeRat)).length ≤ src.length := by
      simp [src,FiniteTuple.input]
    have hp := Nat.mul_le_mul hk hf
    nlinarith
  refine { toEvalsTo := h.toEvalsTo, steps_le_m := h.steps_le_m.trans ?_ }
  have hp := Nat.mul_self_le_mul_self (Nat.add_le_add_right hm 1)
  change _ ≤ 8*(src.length^2+1)^2+7*src.length^2+8*src.length+9
  nlinarith

#print axioms tupleOutputsInTime

#print axioms computableInPolyTime

#print axioms outputsInTime
#print axioms rationalOutputsInTime
#print axioms output_rationals
end PhdThesisLean.FiniteTupleFraming
