import PhdThesisLean.RationalRecordPrefix

/-!
Binary-index coordinate selection from an original counted rational assignment.
Both parsers, index routing, selection, suffix preservation and cleanup execute
on finite machines. This is a compiler component, not the complete compiler.
-/
namespace PhdThesisLean.FiniteCoordinate
open Computability hiding FinEncoding finEncodingNatBool finEncodingBoolBool
open Turing hiding TM2ComputableInPolyTime TM2Computable TM2ComputableInTime
open LeanNPHardness RationalDimensionRouting
open LeanNPHardness.MachineComposition LeanNPHardness.MachineAdapters
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

abbrev Cell := Sum (Option Bool) (Option Bool)
inductive Phase | count | seek | skip | copy | rest | ignore | tail
  deriving DecidableEq, Fintype
inductive Action | keep | inc | dec deriving DecidableEq, Fintype

def route : Phase → Bool → Cell → Option (Phase × Action × Option (Option Bool))
  | .count, _, .inl (some true) => some (.count,.inc,none)
  | .count, _, .inl none => some (.seek,.keep,none)
  | .seek, true, .inr (some b) => some (.copy,.keep,some (some b))
  | .seek, false, .inr (some _) => some (.skip,.dec,none)
  | .skip, _, .inr (some _) => some (.skip,.keep,none)
  | .skip, _, .inr none => some (.seek,.keep,none)
  | .copy, _, .inr (some b) => some (.copy,.keep,some (some b))
  | .copy, _, .inr none => some (.rest,.keep,none)
  | .rest, _, .inr (some _) => some (.ignore,.keep,none)
  | .rest, _, .inr none => some (.tail,.keep,some none)
  | .ignore, _, .inr (some _) => some (.ignore,.keep,none)
  | .ignore, _, .inr none => some (.rest,.keep,none)
  | .tail, _, .inr (some b) => some (.tail,.keep,some (some b))
  | _, _, _ => none

def act : Action → ℕ → ℕ
  | .keep, n => n | .inc, n => n+1 | .dec, n => n-1

def scan : Phase → ℕ → List Cell → Option Bits
  | .tail, _, [] => some []
  | _, _, [] => none
  | q, n, b::bs => do
      let (q',a,v) ← route q (decide (n=0)) b
      let rest ← scan q' (act a n) bs
      pure (v.toList ++ rest)

def render (saved : Bits) : Option Bits → Bits
  | none => [] | some bs => saved.reverse ++ bs

def output (bs : List Cell) : Bits := render [] (scan .count 0 bs)

theorem render_step (s : Bits) (v : Option (Option Bool)) (r : Option Bits) :
    render s (r.bind (fun xs => some (v.toList ++ xs))) = render (v.toList ++ s) r := by
  cases r <;> cases v <;> simp [render,List.reverse_cons,List.append_assoc]

theorem render_cons (s : Bits) (b : Option Bool) (r : Option Bits) :
    render s (r.bind (fun xs => some (b::xs))) = render (b::s) r := by
  cases r <;> simp [render,List.reverse_cons,List.append_assoc]

namespace Machine
inductive Label | scan (q : Phase) | reverse | rejectInput | rejectSaved | rejectCount
  deriving DecidableEq, Fintype
structure Cursor where
  label : Label
  input : List Cell
  count : ℕ
  saved : Bits
  out : Bits

def advance : Cursor → Sum Bits Cursor
  | ⟨.scan q,b::bs,n,s,o⟩ => match route q (decide (n=0)) b with
      | none => .inr ⟨.rejectInput,bs,n,s,o⟩
      | some (q',a,v) => .inr ⟨.scan q',bs,act a n,v.toList ++ s,o⟩
  | ⟨.scan .tail,[],n,s,o⟩ => .inr ⟨.reverse,[],n,s,o⟩
  | ⟨.scan _,[],n,s,o⟩ => .inr ⟨.rejectInput,[],n,s,o⟩
  | ⟨.reverse,bs,n,b::s,o⟩ => .inr ⟨.reverse,bs,n,s,b::o⟩
  | ⟨.reverse,_,_,[],o⟩ => .inl o
  | ⟨.rejectInput,_::bs,n,s,o⟩ => .inr ⟨.rejectInput,bs,n,s,o⟩
  | ⟨.rejectInput,[],n,s,o⟩ => .inr ⟨.rejectSaved,[],n,s,o⟩
  | ⟨.rejectSaved,bs,n,_::s,o⟩ => .inr ⟨.rejectSaved,bs,n,s,o⟩
  | ⟨.rejectSaved,bs,n,[],o⟩ => .inr ⟨.rejectCount,bs,n,[],o⟩
  | ⟨.rejectCount,bs,n+1,s,o⟩ => .inr ⟨.rejectCount,bs,n,s,o⟩
  | ⟨.rejectCount,_,0,_,_⟩ => .inl []

def phaseWeight : Label → ℕ
  | .scan _ => 5 | .reverse => 1 | .rejectInput => 4 | .rejectSaved => 3 | .rejectCount => 2

def weight (c : Cursor) : ℕ := 3*c.input.length+c.count+c.saved.length+phaseWeight c.label

def Ready (c : Cursor) : Prop :=
  (c.label = .reverse ∨ c.label = .rejectSaved ∨ c.label = .rejectCount → c.input = []) ∧
  (c.label = .rejectCount → c.saved = []) ∧
  (c.label ≠ .reverse → c.out = []) ∧
  (c.label = .scan .copy ∨ c.label = .scan .rest ∨ c.label = .scan .ignore ∨
    c.label = .scan .tail ∨ c.label = .reverse → c.count = 0)

def meaning (c : Cursor) : Bits := match c.label with
  | .scan q => render c.saved (scan q c.count c.input)
  | .reverse => c.saved.reverse ++ c.out
  | _ => []

theorem advance_decreases (c c' : Cursor) (h : advance c = .inr c') : weight c' < weight c := by
  rcases c with ⟨l,bs,n,s,o⟩
  cases l <;> cases bs <;> cases n <;> cases s
  all_goals try casesm* Phase
  all_goals try casesm* Cell
  all_goals try casesm* Option Bool
  all_goals try casesm* Bool
  all_goals simp only [advance,route,act, Nat.add_one_ne_zero,
    decide_true, decide_false, Nat.add_sub_cancel, reduceCtorEq] at h
  all_goals cases h
  all_goals simp [weight,phaseWeight]
  all_goals omega

theorem ready_advance (c c' : Cursor) (hc : Ready c) (h : advance c = .inr c') : Ready c' := by
  rcases c with ⟨l,bs,n,s,o⟩
  cases l <;> cases bs <;> cases n <;> cases s
  all_goals try casesm* Phase
  all_goals try casesm* Cell
  all_goals try casesm* Option Bool
  all_goals try casesm* Bool
  all_goals simp only [advance,route,act, Nat.add_one_ne_zero,
    decide_true, decide_false, Nat.add_sub_cancel, reduceCtorEq] at h
  all_goals cases h
  all_goals simp_all [Ready]

theorem meaning_advance (c : Cursor) (hc : Ready c) :
    meaning c = match advance c with | .inl bs => bs | .inr c' => meaning c' := by
  rcases c with ⟨l,bs,n,s,o⟩
  cases l <;> cases bs <;> cases n <;> cases s
  all_goals try casesm* Phase
  all_goals try casesm* Cell
  all_goals try casesm* Option Bool
  all_goals try casesm* Bool
  all_goals simp_all [Ready,meaning,advance,scan,route,act,render_cons,
    List.reverse_cons,List.append_assoc]
  all_goals simp [render]

inductive Stack | input | count | saved | output deriving DecidableEq, Fintype
abbrev State := Option Cell × Option Unit × Option (Option Bool)
def initial : State := (none,none,none)
def Alphabet : Stack → Type
  | .input => Cell | .count => Unit | _ => Option Bool

def go (l : Label) : TM2.Stmt Alphabet Label State := .load (fun _ => initial) (.goto fun _ => l)
def held (q : Phase) (s : State) := s.1.bind (route q s.2.1.isNone)
def next (q : Phase) (s : State) := (held q s).getD (.count,.keep,none)
-- The route is finite; choose its target before resetting the observations.
def finish (q : Phase) : TM2.Stmt Alphabet Label State :=
  .branch (fun s => (next q s).2.2.isSome)
    (.push .saved (fun s => (next q s).2.2.getD none)
      (.goto fun s => .scan (next q s).1))
    (.goto fun s => .scan (next q s).1)

def program : Label → TM2.Stmt Alphabet Label State
  | .scan q => .pop .input (fun s b => (b,s.2)) <|
      .peek .count (fun s b => (s.1,b,s.2.2)) <|
      .branch (fun s => s.1.isSome)
        (.branch (fun s => (held q s).isSome)
          (.branch (fun s => decide ((next q s).2.1 = .inc))
            (.push .count (fun _ => ()) (finish q))
            (.branch (fun s => decide ((next q s).2.1 = .dec))
              (.pop .count (fun s _ => s) (finish q)) (finish q)))
          (go .rejectInput))
        (go (if q = .tail then .reverse else .rejectInput))
  | .reverse => .pop .saved (fun s b => (s.1,s.2.1,b)) <|
      .branch (fun s => s.2.2.isSome)
        (.push .output (fun s => s.2.2.getD none) (go .reverse))
        (.load (fun _ => initial) .halt)
  | .rejectInput => .pop .input (fun s b => (b,s.2)) <|
      .branch (fun s => s.1.isSome) (go .rejectInput) (go .rejectSaved)
  | .rejectSaved => .pop .saved (fun s b => (s.1,s.2.1,b)) <|
      .branch (fun s => s.2.2.isSome) (go .rejectSaved) (go .rejectCount)
  | .rejectCount => .pop .count (fun s b => (s.1,b,s.2.2)) <|
      .branch (fun s => s.2.1.isSome) (go .rejectCount) (.load (fun _ => initial) .halt)

-- All reads overwrite transient observations; normalize after each scan jump.
def normalizedProgram (l : Label) : TM2.Stmt Alphabet Label State :=
  .load (fun _ => initial) (program l)

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .scan .count
  σ := State
  initialState := initial
  Γk₀Fin := inferInstanceAs (Fintype Cell)
  m := normalizedProgram

def contents (bs : List Cell) (n : ℕ) (s o : Bits) : (k : Stack) → List (Alphabet k)
  | .input => bs | .count => List.replicate n () | .saved => s | .output => o

-- Scan states may retain arbitrary observations; they are overwritten on entry.
def cfg (c : Cursor) (v : State) : computer.Cfg :=
  ⟨some c.label,v,contents c.input c.count c.saved c.out⟩

theorem step_cfg (c : Cursor) (v : State) (hc : Ready c) :
    ∃ v', computer.step (cfg c v) = some (match advance c with
      | .inl bs => haltList computer bs | .inr c' => cfg c' v') := by
  rcases c with ⟨l,bs,n,s,o⟩
  cases l <;> cases bs <;> cases n <;> cases s
  all_goals try casesm* Phase
  all_goals try casesm* Cell
  all_goals try casesm* Option Bool
  all_goals try casesm* Bool
  all_goals simp_all [Ready,advance,route,act,computer,FinTM2.step,cfg,normalizedProgram,
    program,held,next,finish,go,contents,initial,Function.update,haltList,List.replicate_succ]
  all_goals funext k; cases k <;> rfl

theorem run (c : Cursor) (v : State) (hc : Ready c) :
    ∃ t, t ≤ weight c ∧ (fun q => q.bind computer.step)^[t] (some (cfg c v)) =
      some (haltList computer (meaning c)) := by
  generalize hw : weight c = w
  induction w using Nat.strong_induction_on generalizing c v with
  | h w ih =>
      obtain ⟨v',hs⟩ := step_cfg c v hc
      have hm := meaning_advance c hc
      cases he : advance c with
      | inl bs =>
          refine ⟨1, ?_, ?_⟩
          · rw [← hw]; rcases c with ⟨l,bs,n,s,o⟩; cases l <;> simp [weight,phaseWeight]
          · simpa [he,Function.iterate_one,hm] using hs
      | inr c' =>
          have hlt := advance_decreases c c' he
          obtain ⟨t,ht,hr⟩ := ih (weight c') (by omega) c' v' (ready_advance c c' hc he) rfl
          refine ⟨t+1,by omega,?_⟩
          rw [Function.iterate_succ_apply,Option.bind_some,hs]
          simpa [he,hm] using hr

noncomputable def outputsInTime (bs : List Cell) :
    TM2OutputsInTime computer bs (some (output bs)) (3*bs.length+5) := by
  let c : Cursor := ⟨.scan .count,bs,0,[],[]⟩
  let h := run c initial (by simp [c,Ready])
  let t := Classical.choose h
  have ht := (Classical.choose_spec h).1
  have hr := (Classical.choose_spec h).2
  have hi : initList computer bs = cfg c initial := by
    unfold initList cfg computer; congr; funext k; cases k <;> rfl
  exact { steps := t, steps_le_m := ht, evals_in_steps := by simpa [hi,c,meaning,output,t] using! hr }
end Machine

/-- Exact physical input produced by the binary index and counted-list parsers. -/
def parsedEncoding : FinEncoding (Bits × Bits) :=
  PairEncoding.finEncoding RationalFractionPrefix.Machine.outputEncoding
    RationalFractionPrefix.Machine.outputEncoding

noncomputable def selectionComputableInPolyTime :
    TM2ComputableInPolyTime parsedEncoding RationalFractionPrefix.Machine.outputEncoding
      (fun x => output (parsedEncoding.encode x)) where
  tm := Machine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 3*Polynomial.X+5
  outputsFun x := by
    simpa [RationalFractionPrefix.Machine.outputEncoding,Equiv.refl] using!
      Machine.outputsInTime (parsedEncoding.encode x)

def select (bits : List Bool) : Bits := output (parsedEncoding.encode (RationalRecordPrefix.columns bits))

/-- Total polynomial time on arbitrary raw binary words, including the binary
index parser, bounded expansion, list parser, preservation and transfer costs. -/
noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime MachinePrimitives.RawBoolList.finEncoding
      RationalFractionPrefix.Machine.outputEncoding select :=
by
  exact compositionComputableInPolyTime _ _ _ RationalRecordPrefix.columns
    (fun x => output (parsedEncoding.encode x))
    RationalRecordPrefix.columnsComputableInPolyTime selectionComputableInPolyTime

abbrev right (bs : Bits) : List Cell := bs.map Sum.inr

theorem scan_tail (tail : List Bool) :
    scan .tail 0 (right (tail.map some)) = some (tail.map some) := by
  induction tail with
  | nil => rfl
  | cons b bs ih => simp_all [right,scan,route,act]

theorem scan_ignore (w : List Bool) (rest : Bits) :
    scan .ignore 0 (right (w.map some ++ none::rest)) = scan .rest 0 (right rest) := by
  induction w with
  | nil => simp [right,scan,route,act]
  | cons b bs ih => simpa [right,scan,route,act] using ih

theorem scan_rest (ws : List (List Bool)) (tail : List Bool)
    (hw : ∀ w ∈ ws, w ≠ []) :
    scan .rest 0 (right (RationalCountedFields.wire ws ++ none::tail.map some)) =
      some (none::tail.map some) := by
  induction ws with
  | nil => simpa [RationalCountedFields.wire,right,scan,route,act] using
      congrArg (fun r => r.bind (fun xs => some (none::xs))) (scan_tail tail)
  | cons w ws ih =>
      cases w with
      | nil => exact False.elim (hw [] (by simp) rfl)
      | cons b bs =>
          have h := scan_ignore bs (RationalCountedFields.wire ws ++ none::tail.map some)
          simp only [RationalCountedFields.wire,List.flatMap_cons,List.map_cons,
            List.cons_append,List.append_assoc] at *
          simpa [right,scan,route,act] using h.trans (ih (fun w h => hw w (by simp [h])))

theorem scan_copy (w : List Bool) (ws : List (List Bool)) (tail : List Bool)
    (hw : ∀ w ∈ ws, w ≠ []) :
    scan .copy 0 (right (w.map some ++ none ::
      (RationalCountedFields.wire ws ++ none::tail.map some))) =
        some (w.map some ++ none::tail.map some) := by
  induction w with
  | nil => simpa [right,scan,route,act] using scan_rest ws tail hw
  | cons b bs ih => simp_all [right,scan,route,act]

theorem scan_skip (w : List Bool) (n : ℕ) (rest : Bits) :
    scan .skip n (right (w.map some ++ none::rest)) = scan .seek n (right rest) := by
  induction w with
  | nil => simp [right,scan,route,act]
  | cons b bs ih => simpa [right,scan,route,act] using ih

theorem scan_seek (pre : List (List Bool)) (v : List Bool) (post : List (List Bool))
    (tail : List Bool) (hv : v ≠ []) (hp : ∀ w ∈ pre, w ≠ [])
    (ht : ∀ w ∈ post, w ≠ []) :
    scan .seek pre.length
      (right (RationalCountedFields.wire (pre ++ v::post) ++ none::tail.map some)) =
        some (v.map some ++ none::tail.map some) := by
  induction pre with
  | nil =>
      cases v with
      | nil => exact False.elim (hv rfl)
      | cons b bs =>
          simpa [right,RationalCountedFields.wire,scan,route,act,List.append_assoc] using
            congrArg (fun r => r.bind (fun xs => some (some b::xs))) (scan_copy bs post tail ht)
  | cons w pre ih =>
      cases w with
      | nil => exact False.elim (hp [] (by simp) rfl)
      | cons b bs =>
          have h := scan_skip bs pre.length
            (RationalCountedFields.wire (pre ++ v::post) ++ none::tail.map some)
          simpa [right,RationalCountedFields.wire,scan,route,act,List.append_assoc] using
            h.trans (ih (fun w h => hp w (by simp [h])))

theorem scan_count (i n : ℕ) (fs : Bits) :
    scan .count n ((countWord i).map Sum.inl ++ right fs) = scan .seek (n+i) (right fs) := by
  induction i generalizing n with
  | zero => simp [countWord,scan,route,act]
  | succ i ih =>
      simpa [countWord,List.replicate_succ,scan,route,act,Nat.add_assoc,
        Nat.add_left_comm,Nat.add_comm] using ih (n+1)

theorem output_selected (pre : List (List Bool)) (v : List Bool) (post : List (List Bool))
    (tail : List Bool) (hv : v ≠ []) (hp : ∀ w ∈ pre, w ≠ [])
    (ht : ∀ w ∈ post, w ≠ []) :
    output (parsedEncoding.encode (countWord pre.length,
      RationalCountedFields.wire (pre ++ v::post) ++ none::tail.map some)) =
        v.map some ++ none::tail.map some := by
  unfold output parsedEncoding PairEncoding.finEncoding RationalFractionPrefix.Machine.outputEncoding
  change render [] (scan .count 0 ((countWord pre.length).map Sum.inl ++
    right (RationalCountedFields.wire (pre ++ v::post) ++ none::tail.map some))) = _
  rw [scan_count, Nat.zero_add, scan_seek pre v post tail hv hp ht]
  rfl

/-- Retrieve an original canonical rational, in its original bit spelling,
and retain the raw suffix. No unary index or pre-parsed storage is assumed. -/
theorem select_encode (pre : List ℚ) (v : ℚ) (post : List ℚ) (tail : List Bool) :
    select (BinaryNatLists.encodeNat pre.length ++
      RationalWitnessEncoding.encodeRats (pre ++ v::post) ++ tail) =
        (RationalWitnessEncoding.encodeRat v).map some ++ none::tail.map some := by
  have hb : pre.length ≤ (RationalWitnessEncoding.encodeRats (pre ++ v::post) ++ tail).length := by
    have h := RationalWitnessEncoding.count_le_encodeRats (pre ++ v::post)
    simp only [List.length_append,List.length_cons] at *
    omega
  have ne (v : ℚ) : RationalWitnessEncoding.encodeRat v ≠ [] := by
    simp [RationalWitnessEncoding.encodeRat,
      SmithEncoding.encodeInt]
  simp only [select,RationalRecordPrefix.columns,List.append_assoc,
    splitCount_encode_append,hb,ite_true,RationalCountedList.output_encodeRats_append]
  simpa only [List.map_append,List.map_cons,List.length_map] using
    output_selected (pre.map RationalWitnessEncoding.encodeRat)
      (RationalWitnessEncoding.encodeRat v) (post.map RationalWitnessEncoding.encodeRat) tail
      (ne v) (by simpa using fun x _ => ne x) (by simpa using fun x _ => ne x)

/-- A valid list with an out-of-range coordinate returns the empty failure word. -/
theorem scan_seek_out_of_range (ws : List (List Bool)) (i : ℕ) (tail : List Bool)
    (hi : ws.length ≤ i) :
    scan .seek i (right (RationalCountedFields.wire ws ++ none::tail.map some)) = none := by
  induction ws generalizing i with
  | nil => simp [RationalCountedFields.wire,right,scan,route]
  | cons w ws ih =>
      cases i with
      | zero => simp at hi
      | succ i =>
          cases w with
          | nil => simp [RationalCountedFields.wire,right,scan,route]
          | cons b bs =>
              have h := scan_skip bs i (RationalCountedFields.wire ws ++ none::tail.map some)
              simpa [RationalCountedFields.wire,right,scan,route,act,List.append_assoc] using
                h.trans (ih i (by simpa using hi))

theorem select_out_of_range (xs : List ℚ) (i : ℕ) (tail : List Bool)
    (hi : xs.length ≤ i) :
    select (BinaryNatLists.encodeNat i ++ RationalWitnessEncoding.encodeRats xs ++ tail) = [] := by
  by_cases hb : i ≤ (RationalWitnessEncoding.encodeRats xs ++ tail).length
  · simp only [select,RationalRecordPrefix.columns,List.append_assoc,
      splitCount_encode_append,hb,ite_true,RationalCountedList.output_encodeRats_append]
    unfold output parsedEncoding PairEncoding.finEncoding RationalFractionPrefix.Machine.outputEncoding
    change render [] (scan .count 0 ((countWord i).map Sum.inl ++
      right (RationalCountedFields.wire (xs.map RationalWitnessEncoding.encodeRat) ++
        none::tail.map some))) = []
    rw [scan_count,Nat.zero_add,scan_seek_out_of_range _ i tail (by simpa using hi)]
    rfl
  · simp only [select,RationalRecordPrefix.columns,List.append_assoc,
      splitCount_encode_append,hb,ite_false]
    rfl

theorem scan_length (q : Phase) (n : ℕ) (bs : List Cell) (out : Bits)
    (h : scan q n bs = some out) : out.length ≤ bs.length := by
  induction bs generalizing q n out with
  | nil => cases q <;> simp_all [scan]
  | cons b bs ih =>
      cases hr : route q (decide (n=0)) b with
      | none => simp [scan,hr] at h
      | some t =>
          rcases t with ⟨q',a,v⟩
          cases hs : scan q' (act a n) bs with
          | none => simp [scan,hr,hs] at h
          | some rest =>
              have hh := ih _ _ _ hs
              cases v <;> simp [scan,hr,hs] at h <;> subst out <;> simp_all
              all_goals omega

theorem output_length (bs : List Cell) : (output bs).length ≤ bs.length := by
  cases h : scan .count 0 bs with
  | none => simp [output,h,render]
  | some out => simpa [output,h,render] using scan_length .count 0 bs out h

/-- Intermediate output size is charged to the original binary source. -/
theorem select_length (bits : List Bool) : (select bits).length ≤ 4*bits.length+3 := by
  have h := output_length (parsedEncoding.encode (RationalRecordPrefix.columns bits))
  have hc := RationalRecordPrefix.splitCount_length_le bits
  have hl := RationalCountedList.output_length_le (splitCount bits).2
  simp only [parsedEncoding,PairEncoding.finEncoding,RationalFractionPrefix.Machine.outputEncoding,
    RationalRecordPrefix.columns,List.length_append,List.length_map,id_eq] at h
  change (select bits).length ≤ _ at h
  omega

noncomputable def originalOutputsInTime (pre : List ℚ) (v : ℚ) (post : List ℚ)
    (tail : List Bool) :
    let bits := BinaryNatLists.encodeNat pre.length ++
      RationalWitnessEncoding.encodeRats (pre ++ v::post) ++ tail
    TM2OutputsInTime computableInPolyTime.tm
      (bits.map computableInPolyTime.inputAlphabet.symm)
      (some (((RationalWitnessEncoding.encodeRat v).map some ++ none::tail.map some).map
        computableInPolyTime.outputAlphabet.symm))
      (computableInPolyTime.time.eval bits.length) := by
  simpa only [select_encode,RationalFractionPrefix.Machine.outputEncoding] using!
    computableInPolyTime.outputsFun (BinaryNatLists.encodeNat pre.length ++
      RationalWitnessEncoding.encodeRats (pre ++ v::post) ++ tail)

#print axioms Machine.outputsInTime
#print axioms computableInPolyTime
#print axioms select_encode
#print axioms originalOutputsInTime
end PhdThesisLean.FiniteCoordinate
