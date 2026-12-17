import PhdThesisLean.FiniteTupleBinary

/-!
A total finite-machine decoder for a coordinate-list count bounded by fixed a.
The accepted output is a finite arity tag followed by the unchanged binary
payload. Rejection clears all output and workspace. This prepares dispatch;
it does not execute a tuple machine or validate the payload itself.
-/
namespace PhdThesisLean.FiniteArityHeader
open Computability hiding FinEncoding finEncodingNatBool finEncodingBoolBool
open Turing StateTransition LeanNPHardness
open RationalDimensionRouting
set_option backward.isDefEq.respectTransparency false

abbrev Cell := Sum (Option Bool) Bool
abbrev Out (a : ℕ) := Sum (Fin (a+1)) Bool
inductive Mode (a : ℕ) | count (n : Fin (a+1)) | copy (n : Fin (a+1)) | reject
  deriving DecidableEq, Fintype

def next (a : ℕ) : Mode a → Cell → Mode a
  | .count n, .inl (some true) => if h : n.val < a then .count ⟨n.val+1,by omega⟩ else .reject
  | .count n, .inl none => .copy n
  | .copy n, .inr _ => .copy n
  | _, _ => .reject

def tag {a : ℕ} : Mode a → Option (Fin (a+1))
  | .copy n => some n | _ => none

def payload (bs : List Cell) : List Bool := bs.filterMap Sum.getRight?
def render {a : ℕ} (k : Option (Fin (a+1))) (bs : List Bool) : List (Out a) :=
  match k with | none => [] | some n => .inl n :: bs.map Sum.inr

def route (a : ℕ) (bs : List Cell) : List (Out a) :=
  render (tag (bs.foldl (next a) (.count 0))) (payload bs)

namespace Machine
inductive Stack | input | saved | output deriving DecidableEq, Fintype
inductive Label (a : ℕ) | scan (mode : Mode a) | finish (k : Option (Fin (a+1)))
  deriving DecidableEq, Fintype
abbrev State := Option Cell × Option Bool
variable (a : ℕ)
def Alphabet : Stack → Type
  | .input => Cell | .saved => Bool | .output => Out a
def initial : State := (none,none)
def go (l : Label a) : TM2.Stmt (Alphabet a) (Label a) State :=
  .load (fun _ => initial) (.goto fun _ => l)
def program : Label a → TM2.Stmt (Alphabet a) (Label a) State
  | .scan mode => .pop .input (fun s b => (b,s.2)) <|
      .branch (fun s => s.1.isSome)
        (.branch (fun s => (s.1.getD (.inl none)).isRight)
          (.push .saved (fun s => ((s.1.getD (.inl none)).getRight?).getD false)
            (.load (fun s => s) (.goto fun s => .scan (next a mode (s.1.getD (.inl none))))))
          (.goto fun s => .scan (next a mode (s.1.getD (.inl none)))))
        (go a (.finish (tag mode)))
  | .finish k => .pop .saved (fun s b => (s.1,b)) <|
      .branch (fun s => s.2.isSome)
        (if k.isSome then .push .output (fun s => .inr (s.2.getD false)) (go a (.finish k))
         else go a (.finish k))
        (match k with
         | none => .load (fun _ => initial) .halt
         | some n => .push .output (fun _ => .inl n) (.load (fun _ => initial) .halt))
def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet a
  Λ := Label a
  main := .scan (.count 0)
  σ := State
  initialState := initial
  Γk₀Fin := inferInstanceAs (Fintype Cell)
  m := program a

def contents (bs : List Cell) (saved : List Bool) (out : List (Out a)) :
    (k : Stack) → List (Alphabet a k)
  | .input => bs | .saved => saved | .output => out
def cfg (l : Label a) (obs : Option Cell) (bs : List Cell) (saved : List Bool)
    (out : List (Out a)) : (computer a).Cfg := ⟨some l,(obs,none),contents a bs saved out⟩

theorem step_scan (mode : Mode a) (obs : Option Cell) (b : Cell) (bs : List Cell)
    (saved : List Bool) (out : List (Out a)) :
    (computer a).step (cfg a (.scan mode) obs (b::bs) saved out) =
      some (cfg a (.scan (next a mode b)) (some b) bs
        (match b with | .inl _ => saved | .inr v => v::saved) out) := by
  cases b <;> simp [computer,FinTM2.step,cfg,program,contents,Function.update]
  all_goals funext k; cases k <;> rfl

theorem scan_run (mode : Mode a) (obs : Option Cell) (bs : List Cell)
    (saved : List Bool) (out : List (Out a)) :
    (fun q => q.bind (computer a).step)^[bs.length+1]
      (some (cfg a (.scan mode) obs bs saved out)) =
    some (cfg a (.finish (tag (bs.foldl (next a) mode))) none []
      ((payload bs).reverse++saved) out) := by
  induction bs generalizing mode obs saved with
  | nil => simp [computer,FinTM2.step,cfg,program,contents,go,initial,Function.update,payload]
  | cons b bs ih =>
      rw [List.length_cons,Function.iterate_succ_apply,Option.bind_some,step_scan,ih]
      cases b <;> simp [payload,List.reverse_cons,List.append_assoc]

theorem finish_run (k : Option (Fin (a+1))) (saved : List Bool) (out : List (Out a)) :
    (fun q => q.bind (computer a).step)^[saved.length+1]
      (some (cfg a (.finish k) none [] saved out)) =
    some (haltList (computer a) (render k saved.reverse ++ out)) := by
  induction saved generalizing out with
  | nil =>
      cases k <;> simp [computer,FinTM2.step,cfg,program,contents,initial,render,haltList,Function.update]
      all_goals funext s; cases s <;> rfl
  | cons b bs ih =>
      rw [List.length_cons,Function.iterate_succ_apply]
      have hs : (computer a).step (cfg a (.finish k) none [] (b::bs) out) =
          some (cfg a (.finish k) none [] bs (if k.isSome then .inr b::out else out)) := by
        cases k <;> simp [computer,FinTM2.step,cfg,program,contents,initial,go,Function.update]
        all_goals funext s; cases s <;> rfl
      rw [Option.bind_some,hs,ih]
      cases k <;> simp [render,List.reverse_cons,List.map_append,List.append_assoc]

def outputsInTime (bs : List Cell) :
    TM2OutputsInTime (computer a) bs (some (route a bs)) (2*bs.length+2) := by
  have hi : initList (computer a) bs = cfg a (.scan (.count 0)) none bs [] [] := by
    unfold initList cfg; congr; funext k; cases k <;> rfl
  refine { steps := (payload bs).length+1+(bs.length+1)
           steps_le_m := by have := List.length_filterMap_le Sum.getRight? bs; dsimp [payload]; omega
           evals_in_steps := ?_ }
  change (fun q => q.bind (computer a).step)^[_] (some (initList (computer a) bs)) = _
  rw [hi,Function.iterate_add_apply,scan_run,List.append_nil]
  simpa [route] using finish_run a (tag (bs.foldl (next a) (.count 0))) (payload bs).reverse []
end Machine

@[simp] theorem reject_fold (a : ℕ) (bs : List Cell) :
    bs.foldl (next a) .reject = .reject := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [next] using ih

@[simp] theorem copy_fold (a : ℕ) (n : Fin (a+1)) (bs : List Bool) :
    (bs.map Sum.inr).foldl (next a) (.copy n) = .copy n := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [next] using ih

theorem count_fold (a : ℕ) (n : Fin (a+1)) (k : ℕ) :
    (List.replicate k (.inl (some true) : Cell)).foldl (next a) (.count n) =
      if h : n.val+k ≤ a then .count ⟨n.val+k,by omega⟩ else .reject := by
  induction k generalizing n with
  | zero => simp [Nat.le_of_lt_succ n.isLt]
  | succ k ih =>
      rw [List.replicate_succ,List.foldl_cons]
      by_cases h : n.val < a
      · simp only [next,h,↓reduceDIte]
        rw [ih]
        simp only [Nat.add_assoc,Nat.add_comm 1 k]
      · have hn : ¬ n.val+(k+1) ≤ a := by omega
        simp [next,h,hn]

theorem route_pair (a n : ℕ) (rest : List Bool) :
    route a (pairEncoding.encode (countWord n,rest)) =
      if h : n ≤ a then render (some ⟨n,by omega⟩) rest else [] := by
  have he : pairEncoding.encode (countWord n,rest) =
      List.replicate n (.inl (some true)) ++ .inl none :: rest.map Sum.inr := by
    simp [pairEncoding,PairEncoding.finEncoding,RationalFractionPrefix.Machine.outputEncoding,
      MachinePrimitives.RawBoolList.finEncoding,countWord]
  rw [he]
  simp only [route,List.foldl_append,count_fold]
  simp only [Fin.val_zero,Nat.zero_add]
  split <;> simp [List.foldl_cons,next,payload,render,tag,List.filterMap_append]

@[simp] theorem route_empty (a : ℕ) : route a [] = [] := rfl

def output (a : ℕ) (bits : List Bool) : List (Out a) :=
  route a (pairEncoding.encode (splitCount bits))

theorem output_encode (a n : ℕ) (rest : List Bool) :
    output a (BinaryNatLists.encodeNat n ++ rest) =
      if h : n ≤ a ∧ n ≤ rest.length then render (some ⟨n,by omega⟩) rest else [] := by
  rw [output,splitCount_encode_append]
  by_cases hr : n ≤ rest.length
  · rw [ite_eq_left hr,route_pair]
    by_cases ha : n ≤ a <;> simp [ha,hr]
  · simp [hr,pairEncoding,PairEncoding.finEncoding,RationalFractionPrefix.Machine.outputEncoding,
      MachinePrimitives.RawBoolList.finEncoding]

theorem output_success_iff (a : ℕ) (bits : List Bool) :
    output a bits ≠ [] ↔ ∃ n rest,
      bits = BinaryNatLists.encodeNat n ++ rest ∧ n ≤ a ∧ n ≤ rest.length := by
  obtain h | ⟨n,rest,_,he,hn⟩ := splitCount_cases bits
  · simp [output,h,pairEncoding,PairEncoding.finEncoding,RationalFractionPrefix.Machine.outputEncoding,
      MachinePrimitives.RawBoolList.finEncoding]
    rintro n rest rfl _
    apply Nat.lt_of_not_ge
    intro hn
    have hh := splitCount_encode_append n rest
    rw [ite_eq_left hn,h] at hh
    have := congrArg (fun p : Pair => p.1.length) hh
    simp [countWord] at this
  · subst bits
    rw [output_encode]
    by_cases ha : n ≤ a
    · simp [ha,hn,render]; exact ⟨n,rest,rfl,ha,hn⟩
    · simp only [ha,false_and,↓reduceDIte,ne_eq,not_true_eq_false,false_iff,not_exists,not_and]
      intro m tail he hm htail
      have hdecode := congrArg BinaryNatLists.decodeNatPrefix he
      simp only [BinaryNatLists.decodeNatPrefix_encodeNat_append,Option.some.injEq,Prod.mk.injEq] at hdecode
      omega

theorem output_length (a : ℕ) (bits : List Bool) :
    (output a bits).length ≤ bits.length+1 := by
  obtain h | ⟨n,rest,_,he,hn⟩ := splitCount_cases bits
  · simp [output,h,pairEncoding,PairEncoding.finEncoding,RationalFractionPrefix.Machine.outputEncoding,
      MachinePrimitives.RawBoolList.finEncoding]
  · subst bits
    rw [output_encode]
    split <;> simp [render]

/-- The payload-length guard always holds for a real list of encoded coordinates.
The suffix can contain an assignment, a truth table, or further record fields. -/
theorem coordinates_output (a : ℕ) (is : List ℕ) (rest : List Bool)
    (ha : is.length ≤ a) :
    output a (BinaryNatLists.encodeNatList is ++ rest) =
      render (some ⟨is.length,by omega⟩) (is.flatMap BinaryNatLists.encodeNat ++ rest) := by
  have hn : is.length ≤ (is.flatMap BinaryNatLists.encodeNat).length := by
    clear ha
    induction is with
    | nil => simp
    | cons i is ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_cons,
          BinaryNatLists.encodeNat_length,BinaryNatLists.natWireSize]
        omega
  rw [BinaryNatLists.encodeNatList,List.append_assoc,output_encode]
  simp only [ha,true_and]
  split
  · rfl
  · simp only [List.length_append] at *; omega

/-- A failed decode is exactly the absence of an admissible canonical header. -/
theorem output_nil_iff (a : ℕ) (bits : List Bool) :
    output a bits = [] ↔ ¬ ∃ n rest,
      bits = BinaryNatLists.encodeNat n ++ rest ∧ n ≤ a ∧ n ≤ rest.length := by
  simpa using not_congr (output_success_iff a bits)

def outputEncoding (a : ℕ) : FinEncoding (List (Out a)) where
  Γ := Out a
  encode := id
  decode := some
  decode_encode _ := rfl
  ΓFin := inferInstance

noncomputable def routing (a : ℕ) : TM2ComputableInPolyTime pairEncoding (outputEncoding a)
    (fun p => route a (pairEncoding.encode p)) where
  tm := Machine.computer a
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2*Polynomial.X+2
  outputsFun p := by
    simpa [outputEncoding,Equiv.refl] using! Machine.outputsInTime a (pairEncoding.encode p)

/-- Total parsing, bounded expansion, arity checking and suffix transfer on
original binary input. a is fixed in the finite alphabets and control. -/
noncomputable def computableInPolyTime (a : ℕ) :
    TM2ComputableInPolyTime MachinePrimitives.RawBoolList.finEncoding (outputEncoding a) (output a) :=
  MachineComposition.compositionComputableInPolyTime _ _ _ splitCount
    (fun p => route a (pairEncoding.encode p))
    RationalDimensionRouting.computableInPolyTime (routing a)

/-- One actual composed finite machine, including parser transfers and cleanup,
with its polynomial measured in the original raw input bits. -/
noncomputable def outputsInTime (a : ℕ) (bits : List Bool) :
    let c := computableInPolyTime a
    TM2OutputsInTime c.tm (bits.map c.inputAlphabet.symm)
      (some ((output a bits).map c.outputAlphabet.symm)) (c.time.eval bits.length) :=
  (computableInPolyTime a).outputsFun bits

noncomputable def coordinatesOutputsInTime (a : ℕ) (is : List ℕ) (rest : List Bool)
    (ha : is.length ≤ a) :
    let c := computableInPolyTime a
    let bits := BinaryNatLists.encodeNatList is ++ rest
    TM2OutputsInTime c.tm (bits.map c.inputAlphabet.symm)
      (some ((render (some ⟨is.length,by omega⟩)
        (is.flatMap BinaryNatLists.encodeNat ++ rest)).map c.outputAlphabet.symm))
      (c.time.eval bits.length) := by
  simpa only [coordinates_output a is rest ha] using outputsInTime a
    (BinaryNatLists.encodeNatList is ++ rest)

#print axioms Machine.outputsInTime
#print axioms output_success_iff
#print axioms output_length
#print axioms computableInPolyTime
end PhdThesisLean.FiniteArityHeader
