import PhdThesisLean.RationalDenseSource

/-!
# Executed dense row traversal with retained source headers

Read three unary headers, retain them as Boolean unary fields, physically run
all prepared rows through the checked row converter, and concatenate their
canonical binary rational fields. The remaining target-record assembly is
separate: these headers are not yet the binary target headers.
-/
namespace PhdThesisLean.RationalDenseRows

open Computability hiding FinEncoding finEncodingNatBool finEncodingBoolBool
open Turing hiding TM2ComputableInPolyTime TM2Computable TM2ComputableInTime
open StateTransition RationalDenseQueries
open RationalDenseCoefficient (wire)
open LeanNPHardness
open LeanNPHardness.MachineComposition

set_option backward.isDefEq.respectTransparency false
noncomputable section

def body := RationalDenseRow.computableInPolyTime
def result (x : Query) : List Bool :=
  RationalDenseRow.bits x.1 x.2
abbrev Wire := Option Symbol
inductive External | input | saved | accumulated | output deriving DecidableEq, Fintype
abbrev Stack := body.tm.K ⊕ External
abbrev Alphabet : Stack → Type
  | .inl k => body.tm.Γ k
  | .inr .saved => Symbol
  | .inr .input => Wire
  | .inr .accumulated | .inr .output => Bool
inductive Control | header (index : Fin 3) | next | scan | fill | collect | finish deriving DecidableEq, Fintype
abbrev Label := body.tm.Λ ⊕ Control
abbrev State := body.tm.σ × (Option Wire × Option Bool)
instance : Fintype body.tm.K := body.tm.kFin
instance : Fintype body.tm.Λ := body.tm.ΛFin
instance : Fintype body.tm.σ := body.tm.σFin
def initialState : State := (body.tm.initialState, none, none)
private def observe (s : State) (cell : Option Wire) : State := (s.1, cell, s.2.2)
private def bit (s : State) : Symbol := (s.2.1.getD none).getD .mark
private def observeOut (s : State) (b : Option Bool) : State := (s.1, s.2.1, b)
private def outBit (s : State) : Bool := s.2.2.getD false
private def reset : TM2.Stmt Alphabet Label State → TM2.Stmt Alphabet Label State :=
  .load (fun _ => initialState)

def lift : TM2.Stmt body.tm.Γ body.tm.Λ body.tm.σ → TM2.Stmt Alphabet Label State
  | .push k write next => .push (.inl k) (fun s => write s.1) (lift next)
  | .peek k read next => .peek (.inl k) (fun s b => (read s.1 b, s.2)) (lift next)
  | .pop k read next => .pop (.inl k) (fun s b => (read s.1 b, s.2)) (lift next)
  | .load update next => .load (fun s => (update s.1, s.2)) (lift next)
  | .branch test yes no => .branch (fun s => test s.1) (lift yes) (lift no)
  | .goto next => .goto (fun s => .inl (next s.1))
  | .halt => .goto (fun _ => .inr .collect)

def program : Label → TM2.Stmt Alphabet Label State
  | .inl label => lift (body.tm.m label)
  | .inr (.header index) => .pop (.inr .input) observe <|
      .push (.inr .accumulated) (fun s => (s.2.1.getD none).isSome) <|
      .branch (fun s => (s.2.1.getD none).isSome)
        (reset <| .goto fun _ => .inr (.header index))
        (reset <| .goto fun _ => .inr (if h : index.val < 2 then .header ⟨index.val+1, by omega⟩ else .next))
  | .inr .next => .peek (.inr .input) observe <|
      .branch (fun s => s.2.1.isSome)
        (reset <| .goto fun _ => .inr .scan)
        (reset <| .goto fun _ => .inr .finish)
  | .inr .scan => .pop (.inr .input) observe <|
      .branch (fun s => (s.2.1.getD none).isSome)
        (.push (.inr .saved) bit <| reset <| .goto fun _ => .inr .scan)
        (reset <| .goto fun _ => .inr .fill)
  | .inr .fill => .pop (.inr .saved) (fun s b => observe s (b.map some)) <|
      .branch (fun s => s.2.1.isSome)
        (.push (.inl body.tm.k₀) (fun s => body.inputAlphabet.symm (bit s)) <|
          reset <| .goto fun _ => .inr .fill)
        (reset <| .goto fun _ => .inl body.tm.main)
  | .inr .collect => .pop (.inl body.tm.k₁)
      (fun s b => observeOut s (b.map body.outputAlphabet)) <|
      .branch (fun s => s.2.2.isSome)
        (.push (.inr .accumulated) outBit <| reset <| .goto fun _ => .inr .collect)
        (reset <| .goto fun _ => .inr .next)
  | .inr .finish => .pop (.inr .accumulated) observeOut <|
      .branch (fun s => s.2.2.isSome)
        (.push (.inr .output) outBit <| reset <| .goto fun _ => .inr .finish)
        (reset .halt)

def computer : FinTM2 where
  K := Stack
  k₀ := .inr .input
  k₁ := .inr .output
  Γ := Alphabet
  Λ := Label
  main := .inr (.header 0)
  σ := State
  initialState := initialState
  Γk₀Fin := inferInstance
  m := program

def stackContents (input : List Wire) (saved : List Symbol) (accumulated output : List Bool)
    (contents : (k : body.tm.K) → List (body.tm.Γ k)) : (k : Stack) → List (Alphabet k)
  | .inl k => contents k
  | .inr .input => input
  | .inr .saved => saved
  | .inr .accumulated => accumulated
  | .inr .output => output
def cfg (label : Option Label) (state : State) (input : List Wire) (saved : List Symbol)
    (accumulated output : List Bool)
    (contents : (k : body.tm.K) → List (body.tm.Γ k)) : computer.Cfg :=
  ⟨label, state, stackContents input saved accumulated output contents⟩
def empty : (k : body.tm.K) → List (body.tm.Γ k) := fun _ => []
def single (k : body.tm.K) (bits : List (body.tm.Γ k)) := Function.update empty k bits
def ready (xs : List Query) (acc : List Bool) : computer.Cfg :=
  cfg (some (.inr .next)) initialState (fields xs) [] acc [] empty
def done (bits : List Bool) : computer.Cfg := cfg none initialState [] [] [] bits empty
abbrev Run (a b : computer.Cfg) (time : ℕ) := EvalsToInTime computer.step a (some b) time
private def one {a b : computer.Cfg} (h : computer.step a = some b) : Run a b 1 :=
  { steps := 1, evals_in_steps := by simpa [Function.iterate_one] using! h, steps_le_m := le_rfl }
def seq {a b c : computer.Cfg} {m n : ℕ} (h : Run a b m) (h' : Run b c n) : Run a c (m + n) := by
  simpa [Nat.add_comm] using! EvalsToInTime.trans computer.step m n a b (some c) h h'

private def embed (tail : List Wire) (acc : List Bool) (config : body.tm.Cfg) : computer.Cfg :=
  cfg (some (config.l.elim (.inr .collect) Sum.inl)) (config.var, none, none) tail [] acc [] config.stk

private theorem stackContents_update (input : List Wire) (saved : List Symbol) (acc output : List Bool)
    (contents : (k : body.tm.K) → List (body.tm.Γ k)) (k : body.tm.K) (value : List (body.tm.Γ k)) :
    stackContents input saved acc output (Function.update contents k value) =
      Function.update (stackContents input saved acc output contents) (.inl k) value := by
  funext index
  cases index with
  | inr index => cases index <;> simp [stackContents]
  | inl index =>
      by_cases h : index = k
      · subst index; simp [stackContents]
      · simp [stackContents, Function.update, h]

private theorem lift_stepAux (tail : List Wire) (acc : List Bool) (stmt : TM2.Stmt body.tm.Γ body.tm.Λ body.tm.σ)
    (state : body.tm.σ) (contents : (k : body.tm.K) → List (body.tm.Γ k)) :
    TM2.stepAux (lift stmt) (state, none, none) (stackContents tail [] acc [] contents) =
      embed tail acc (TM2.stepAux stmt state contents) := by
  induction stmt generalizing state contents with
  | push k write next ih =>
      simp only [lift, TM2.stepAux]
      rw [← stackContents_update]
      exact ih _ _
  | peek k read next ih => simpa only [lift, TM2.stepAux, stackContents] using ih _ _
  | pop k read next ih =>
      simp only [lift, TM2.stepAux, stackContents]
      rw [← stackContents_update]
      exact ih _ _
  | load update next ih => simpa only [lift, TM2.stepAux] using ih _ _
  | branch test yes no iy ino =>
      cases h : test state <;> simp only [lift, TM2.stepAux, h, Bool.cond_false, Bool.cond_true]
      · exact ino _ _
      · exact iy _ _
  | goto next => rfl
  | halt => rfl

private theorem body_step (tail : List Wire) (acc : List Bool) (config : body.tm.Cfg) (h : config.l ≠ none) :
    computer.step (embed tail acc config) = (body.tm.step config).map (embed tail acc) := by
  rcases config with ⟨label, state, contents⟩
  cases label with
  | none => simp at h
  | some label =>
      simp only [computer, FinTM2.step, embed, cfg, program, Option.elim_some,
        TM2.step, Option.map_some]
      congr 1
      exact lift_stepAux tail acc (body.tm.m label) state contents

private theorem body_iterate (tail : List Wire) (acc : List Bool) (n : ℕ) (start finish : body.tm.Cfg)
    (h : (fun c => c.bind body.tm.step)^[n] (some start) = some finish) :
    (fun c => c.bind computer.step)^[n] (some (embed tail acc start)) = some (embed tail acc finish) := by
  induction n generalizing start with
  | zero => simpa using congrArg (Option.map (embed tail acc)) h
  | succ n ih =>
      have hn : (fun c => c.bind body.tm.step)^[n] none = none :=
        Function.iterate_fixed (by rfl) n
      rw [Function.iterate_succ_apply] at h ⊢
      change (fun c => c.bind body.tm.step)^[n] (body.tm.step start) = some finish at h
      change (fun c => c.bind computer.step)^[n] (computer.step (embed tail acc start)) = _
      have hl : start.l ≠ none := by
        intro hl
        have hs : body.tm.step start = none := by
          rcases start with ⟨label, state, contents⟩
          change label = none at hl
          subst label
          rfl
        rw [hs, hn] at h
        contradiction
      rw [body_step tail acc start hl]
      cases hs : body.tm.step start with
      | none => rw [hs, hn] at h; contradiction
      | some mid =>
          simp only [Option.map_some]
          exact ih mid (by rw [hs] at h; exact h)

private theorem single_eq (k : body.tm.K) (bits : List (body.tm.Γ k)) :
    single k bits = fun j => if h : j = k then (by rw [h]; exact bits) else [] := by
  funext j
  by_cases h : j = k
  · subst j; simp [single]
  · simp [single, empty, Function.update, h]


/-- The checked row machine runs with the unprocessed list untouched. -/
def body_run (x : Query) (tail : List Wire) (acc : List Bool) :
    Run (cfg (some (.inl body.tm.main)) initialState tail [] acc []
        (single body.tm.k₀ ((wire x.1 x.2).map body.inputAlphabet.symm)))
      (cfg (some (.inr .collect)) initialState tail [] acc []
        (single body.tm.k₁ ((result x).map body.outputAlphabet.symm)))
      (body.time.eval (wire x.1 x.2).length) where
  steps := (body.outputsFun x).steps
  evals_in_steps := by
    have h := body_iterate tail acc _ _ _ (body.outputsFun x).evals_in_steps
    simpa only [embed, initList, haltList, single_eq, initialState,
      Option.elim_some, Option.elim_none, RationalDenseCoefficient.inputEncoding, MachinePrimitives.RawBoolList.finEncoding, result] using! h
  steps_le_m := by simpa [RationalDenseCoefficient.inputEncoding] using
    (body.outputsFun x).steps_le_m

local macro "loop_step" : tactic => `(tactic|
  (simp [computer, FinTM2.step, cfg, program, stackContents, Alphabet, initialState,
    observe, observeOut, bit, outBit, reset, empty, Function.update, field, RationalDenseCoefficient.marks]
   <;> first | rfl | (funext k; cases k with
     | inl k => simp [Function.update, stackContents, empty] <;> (intro h; cases h; rfl)
     | inr k => cases k <;> rfl)))

def scan_run (bits saved : List Symbol) (tail : List Wire) (acc : List Bool) :
    Run (cfg (some (.inr .scan)) initialState
        (bits.map some ++ none :: tail) saved acc [] empty)
      (cfg (some (.inr .fill)) initialState
        tail (bits.reverse ++ saved) acc [] empty) (bits.length + 1) := by
  induction bits generalizing saved with
  | nil => exact one (by loop_step)
  | cons b bits ih =>
      have h : Run (cfg (some (.inr .scan)) initialState
            ((some b :: bits.map some) ++ none :: tail) saved acc [] empty)
          (cfg (some (.inr .scan)) initialState
            (bits.map some ++ none :: tail) (b :: saved) acc [] empty) 1 := one (by loop_step)
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using seq h (ih (b :: saved))

private theorem single_nil (k : body.tm.K) : single k [] = empty :=
  Function.update_eq_self k empty

def fill_run (saved : List Symbol) (tail : List Wire) (acc : List Bool) (bits : List (body.tm.Γ body.tm.k₀)) :
    Run (cfg (some (.inr .fill)) initialState tail saved acc [] (single body.tm.k₀ bits))
      (cfg (some (.inl body.tm.main)) initialState tail [] acc []
        (single body.tm.k₀ (saved.reverse.map body.inputAlphabet.symm ++ bits)))
      (saved.length + 1) := by
  induction saved generalizing bits with
  | nil => exact one (by loop_step)
  | cons b saved ih =>
      have h : Run (cfg (some (.inr .fill)) initialState tail (b :: saved) acc []
            (single body.tm.k₀ bits))
          (cfg (some (.inr .fill)) initialState tail saved acc []
            (single body.tm.k₀ (body.inputAlphabet.symm b :: bits))) 1 := by
        apply one
        simp only [computer, FinTM2.step, TM2.step, cfg, program, TM2.stepAux, stackContents,
          observe, bit, reset, initialState, List.head?_cons, List.tail_cons, Option.map_some,
          Option.isSome_some, Bool.cond_true, Option.getD_some]
        congr 2
        funext k
        cases k with
        | inl k =>
            by_cases hk : k = body.tm.k₀
            · subst k; simp [single, stackContents]
            · simp [single, stackContents, Function.update, hk]
        | inr k => cases k <;> simp [stackContents]
      simpa [List.reverse_cons, List.map_append, List.append_assoc, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using seq h (ih (body.inputAlphabet.symm b :: bits))

def collect_run (bits : List (body.tm.Γ body.tm.k₁)) (tail : List Wire) (acc : List Bool) :
    Run (cfg (some (.inr .collect)) initialState tail [] acc [] (single body.tm.k₁ bits))
      (cfg (some (.inr .next)) initialState tail []
        (List.append (α := Bool) (bits.reverse.map body.outputAlphabet) acc) [] empty)
      (bits.length + 1) := by
  induction bits generalizing acc with
  | nil => rw [single_nil]; exact one (by loop_step)
  | cons b bits ih =>
      have h : Run (cfg (some (.inr .collect)) initialState tail [] acc [] (single body.tm.k₁ (b :: bits)))
          (cfg (some (.inr .collect)) initialState tail [] (body.outputAlphabet b :: acc) []
            (single body.tm.k₁ bits)) 1 := by
        apply one
        simp only [computer, FinTM2.step, TM2.step, cfg, program, TM2.stepAux, stackContents,
          single, Function.update_self, List.head?_cons, List.tail_cons, Option.map_some,
          observeOut, outBit, reset, initialState, Option.isSome_some, Bool.cond_true, Option.getD_some]
        congr 2
        funext k
        cases k with
        | inl k =>
            by_cases hk : k = body.tm.k₁
            · subst k; simp [stackContents]
            · simp [stackContents, Function.update, hk]
        | inr k => cases k <;> simp [stackContents]
      simpa [List.reverse_cons, List.map_append, List.append_assoc, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using seq h (ih (body.outputAlphabet b :: acc))

def finish_run (acc output : List Bool) :
    Run (cfg (some (.inr .finish)) initialState [] [] acc output empty)
      (done (acc.reverse ++ output)) (acc.length + 1) := by
  induction acc generalizing output with
  | nil => apply one; simp only [done]; loop_step
  | cons b acc ih =>
      have h : Run (cfg (some (.inr .finish)) initialState [] [] (b :: acc) output empty)
          (cfg (some (.inr .finish)) initialState [] [] acc (b :: output) empty) 1 :=
        one (by loop_step)
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using seq h (ih (b :: output))

def enter_run (x : Query) (xs : List Query) (acc : List Bool) :
    Run (ready (x :: xs) acc)
      (cfg (some (.inl body.tm.main)) initialState (fields xs) [] acc []
        (single body.tm.k₀ ((wire x.1 x.2).map body.inputAlphabet.symm)))
      (2 * (wire x.1 x.2).length + 3) := by
  have hn : Run (ready (x :: xs) acc)
      (cfg (some (.inr .scan)) initialState (field x ++ fields xs) [] acc [] empty) 1 := by
    apply one
    simp only [ready, fields, List.flatMap_cons]
    loop_step
  have hs := scan_run (wire x.1 x.2) [] (fields xs) acc
  have hf := fill_run (wire x.1 x.2).reverse (fields xs) acc []
  simp only [single_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at hs hf
  simp only [field, List.append_assoc, List.singleton_append] at hn
  convert seq hn (seq hs hf) using 1; omega

def iteration_cycle (x : Query) (xs : List Query) (acc : List Bool) :
    Run (ready (x :: xs) acc) (ready xs ((result x).reverse ++ acc))
      (body.time.eval (wire x.1 x.2).length + 2 * (wire x.1 x.2).length + (result x).length + 4) := by
  have hc := collect_run ((result x).map body.outputAlphabet.symm) (fields xs) acc
  simp only [← List.map_reverse, List.map_map, Equiv.apply_symm_apply,
    Function.comp_def, List.length_map] at hc
  convert seq (enter_run x xs acc) (seq (body_run x (fields xs) acc) hc) using 1 <;>
    first | omega | simp [ready]

def exit_run (acc : List Bool) :
    Run (ready [] acc) (done acc.reverse) (acc.length + 2) := by
  have hn : Run (ready [] acc)
      (cfg (some (.inr .finish)) initialState [] [] acc [] empty) 1 := by
    apply one
    simp only [ready, fields, List.flatMap_nil]
    loop_step
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using seq hn (finish_run acc [])

theorem done_eq_haltList (bits : List Bool) : done bits = haltList computer bits := by
  simp only [done, haltList, computer, cfg]
  congr 1
  funext k
  cases k with
  | inl k => rfl
  | inr k => cases k <;> rfl

/-- Every row emits d+1 rational fields; their bit costs are charged to
its actual unary dimension/row input, including zeros and repeated literals. -/
theorem result_length (x : Query) : (result x).length ≤ 7*((wire x.1 x.2).length+1)^2 := by
  have hq := query_wire_le x.1 x.2
  have hd : x.1+1 ≤ (wire x.1 x.2).length+1 := by
    simp only [RationalDenseCoefficient.wire_eq,List.length_cons,List.length_append,
      RationalDenseCoefficient.marks,List.length_replicate]
    omega
  have hs : ∀ qs : List Query, (∀ q ∈ qs, (wire q.1 q.2).length ≤ (wire x.1 x.2).length) →
      (qs.flatMap RationalDenseTraversal.result).length ≤ qs.length*(2*(wire x.1 x.2).length+5) := by
    intro qs h
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have h₁ := RationalDenseTraversal.result_length q
      have h₂ := h q (by simp)
      have h₃ := ih (fun q hq => h q (by simp [hq]))
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      nlinarith
  have h := hs (queries x.1 x.2) hq
  rw [queries_length] at h
  have hm := Nat.mul_le_mul_right (2*(wire x.1 x.2).length+5) hd
  change (RationalDenseRow.bits x.1 x.2).length ≤ _
  dsimp [RationalDenseRow.bits]
  nlinarith

def passTime : Polynomial ℕ := body.time + 2*Polynomial.X + 14*(Polynomial.X+1)^2 + 4

theorem passTime_eval (s : ℕ) : passTime.eval s = body.time.eval s + 2*s + 14*(s+1)^2 + 4 := by
  simp [passTime]

/-- Uniform query lengths bound the full traversal. The retained prefix is
charged once, and every emitted bit is charged again for the final reversal. -/
def run_bounded (xs : List Query) (acc : List Bool) (s : ℕ)
    (h : ∀ x ∈ xs, (wire x.1 x.2).length ≤ s) :
    Run (ready xs acc) (done (acc.reverse ++ xs.flatMap result))
      ((xs.length+1)*passTime.eval s+acc.length) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.flatMap_nil,List.append_nil]
    apply MachinePrimitives.evalsToInTimeMono (exit_run acc)
    simp only [List.length_nil,zero_add,one_mul,passTime_eval]
    omega
  | cons x xs ih =>
    have hin := h x (by simp)
    have hout := (result_length x).trans (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) 2))
    have hcost := MachineRuntime.polynomial_eval_mono body.time hin
    have hrun := seq (iteration_cycle x xs acc)
      (ih ((result x).reverse ++ acc) (fun x hx => h x (by simp [hx])))
    simp only [List.reverse_append,List.reverse_reverse,List.flatMap_cons,List.append_assoc] at hrun ⊢
    apply MachinePrimitives.evalsToInTimeMono hrun
    simp only [List.length_cons,List.length_append,List.length_reverse,passTime_eval]
    nlinarith


/-- Boolean unary header: true marks and a false terminator. -/
def unaryHeader (n : ℕ) : List Bool := List.replicate n true ++ [false]
def headers (r d t : ℕ) : List Bool := unaryHeader r ++ unaryHeader d ++ unaryHeader t

def header_run (index : Fin 3) (n : ℕ) (tail : List Wire) (acc : List Bool) :
    Run (cfg (some (.inr (.header index))) initialState
        ((RationalDenseCoefficient.marks n).map some ++ none :: tail) [] acc [] empty)
      (cfg (some (.inr (if h : index.val < 2 then .header ⟨index.val+1, by omega⟩ else .next)))
        initialState tail [] ((unaryHeader n).reverse ++ acc) [] empty) (n+1) := by
  induction n generalizing acc with
  | zero => apply one; simp only [unaryHeader]; loop_step
  | succ n ih =>
    have h : Run (cfg (some (.inr (.header index))) initialState
          ((RationalDenseCoefficient.marks (n+1)).map some ++ none :: tail) [] acc [] empty)
        (cfg (some (.inr (.header index))) initialState
          ((RationalDenseCoefficient.marks n).map some ++ none :: tail) [] (true::acc) [] empty) 1 := by
      apply one
      simp only [RationalDenseCoefficient.marks,List.replicate_succ,List.map_cons,List.cons_append]
      loop_step
    simpa [unaryHeader,List.replicate_succ,List.reverse_cons,List.append_assoc,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using seq h (ih (true::acc))

def start_run (r d t : ℕ) (xs : List Query) :
    Run (initList computer (RationalDenseSource.header r d t ++ fields xs))
      (ready xs (headers r d t).reverse) (r+d+t+3) := by
  have h₁ := header_run 0 r
    ((RationalDenseCoefficient.marks d).map some ++ none ::
      ((RationalDenseCoefficient.marks t).map some ++ none :: fields xs)) []
  have h₂ := header_run 1 d ((RationalDenseCoefficient.marks t).map some ++ none :: fields xs)
      (unaryHeader r).reverse
  have h₃ := header_run 2 t (fields xs) ((unaryHeader d).reverse ++ (unaryHeader r).reverse)
  simp only [List.append_nil] at h₁
  have h := seq h₁ (seq h₂ h₃)
  have hi : cfg (some (.inr (.header 0))) initialState
      (RationalDenseSource.header r d t ++ fields xs) [] [] [] empty =
      initList computer (RationalDenseSource.header r d t ++ fields xs) := by
    simp only [cfg,initList,computer]; congr 1; funext k
    cases k with
    | inl k => rfl
    | inr k => cases k <;> rfl
  rw [← hi]
  simpa [RationalDenseSource.header,ready,headers,List.reverse_append,List.append_assoc,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using! h

/-- Every embedded row computation, loading, collection, and reversal is
executed while all three original headers survive in order. -/
def headers_run (r d t : ℕ) (xs : List Query) (s : ℕ)
    (h : ∀ x ∈ xs, (wire x.1 x.2).length ≤ s) :
    TM2OutputsInTime computer (RationalDenseSource.header r d t ++ fields xs)
      (some (headers r d t ++ xs.flatMap result))
      ((xs.length+1)*passTime.eval s+2*(r+d+t+3)) := by
  have hr := seq (start_run r d t xs) (run_bounded xs (headers r d t).reverse s h)
  simp only [List.reverse_reverse,done_eq_haltList] at hr
  have hc : r+d+t+3+((xs.length+1)*passTime.eval s+(headers r d t).reverse.length) =
      (xs.length+1)*passTime.eval s+2*(r+d+t+3) := by
    simp [headers,unaryHeader]
    ring
  rw [hc] at hr
  simpa [TM2OutputsInTime,Run,FinTM2.step] using! hr

#print axioms body_run
#print axioms iteration_cycle
#print axioms run_bounded
#print axioms headers_run

end
end PhdThesisLean.RationalDenseRows
