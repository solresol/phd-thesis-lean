import PhdThesisLean.RationalDenseRow

/-!
# Executed preparation of the original sparse regression source

The machine counts the complete unary source word, separates its final natural
threshold, and prepares every row for the already checked dense-row converter.
It retains original row order and multiplicity, padding only an empty row list.
Its output starts with unary row-count, dimension and threshold headers, followed
by delimited row/dimension queries. Binary header assembly remains separate.
-/
namespace PhdThesisLean.RationalDenseSource

open LeanNPHardness LeanNPHardness.CNF
open Computability hiding FinEncoding finEncodingNatBool finEncodingBoolBool
open Turing hiding TM2ComputableInPolyTime TM2Computable TM2ComputableInTime
open StateTransition
open RationalDenseCoefficient (marks wire)
open RationalDenseQueries (Symbol Query field fields)
open PadicRegressionLanguage (Row)
open RationalDenseReduction (sourceLength paddedRows)
set_option backward.isDefEq.respectTransparency false

def header (r d t : ℕ) : List (Option Symbol) :=
  (marks r).map some ++ none :: (marks d).map some ++ none :: (marks t).map some ++ [none]

def rowQueries (d : ℕ) (rows : List Row) : List Query := rows.map fun row => (d,row)

def prepared (x : List Row × ℕ) : List (Option Symbol) :=
  header (paddedRows x.1).length (sourceLength x) x.2 ++
    fields (rowQueries (sourceLength x) (paddedRows x.1))

def outputEncoding : FinEncoding (List (Option Symbol)) where
  Γ := Option Symbol
  encode := id
  decode := some
  decode_encode _ := rfl
  ΓFin := inferInstance

theorem source_word (rows : List Row) (t : ℕ) :
    PadicRegressionLanguage.unaryEncoding.encode (rows,t) =
      Unary.encode rows ++ .pos :: marks t ++ [.endClause] := by
  simp [PadicRegressionLanguage.unaryEncoding,PadicRegressionLanguage.instanceFormula,
    Unary.encode,Unary.encodeClause,Unary.encodeLiteral,marks]

theorem body_no_end (row : Row) :
    ∀ b ∈ row.flatMap Unary.encodeLiteral, b ≠ Unary.Sym.endClause := by
  intro b hb
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hb
  cases l <;> simp only [Unary.encodeLiteral,List.mem_cons] at hl
  all_goals rcases hl with rfl | hl
  all_goals first | decide | (simp only [List.mem_replicate] at hl; obtain ⟨_,rfl⟩ := hl; decide)

namespace Machine

inductive Stack | input | source | counter | scratch | threshold | rows | output
  deriving DecidableEq, Fintype
inductive Label | scan | dropEnd | threshold | first | next | body | copy | restore
  | emitThreshold | emitDimension | emitRows deriving DecidableEq, Fintype
abbrev State := Option Symbol
def Alphabet : Stack → Type | .output => Option Symbol | _ => Symbol
def reset (next : TM2.Stmt Alphabet Label State) : TM2.Stmt Alphabet Label State :=
  .load (fun _ => none) next
def cell (s : State) : Symbol := s.getD .mark

def program : Label → TM2.Stmt Alphabet Label State
  | .scan => .pop .input (fun _ b => b) <|
      .branch Option.isSome
        (.push .source cell <| .push .counter (fun _ => .mark) <| reset <| .goto fun _ => .scan)
        (reset <| .goto fun _ => .dropEnd)
  | .dropEnd => .pop .source (fun _ b => b) <| reset <| .goto fun _ => .threshold
  | .threshold => .pop .source (fun _ b => b) <|
      .branch (fun s => s == some .mark)
        (.push .threshold (fun _ => .mark) <| reset <| .goto fun _ => .threshold)
        (reset <| .goto fun _ => .first)
  | .first => .peek .source (fun _ b => b) <|
      .branch Option.isSome
        (reset <| .goto fun _ => .next)
        (.push .source (fun _ => .endClause) <| reset <| .goto fun _ => .next)
  | .next => .pop .source (fun _ b => b) <|
      .branch Option.isSome
        (.push .output (fun _ => none) <| .push .output (fun _ => some .endClause) <|
          .push .rows (fun _ => .mark) <| reset <| .goto fun _ => .body)
        (.push .output (fun _ => none) <| reset <| .goto fun _ => .emitThreshold)
  | .body => .peek .source (fun _ b => b) <|
      .branch (fun s => s.isSome && s != some .endClause)
        (.pop .source (fun _ b => b) <| .push .output (fun s => some (cell s)) <|
          reset <| .goto fun _ => .body)
        (.push .output (fun _ => some .endClause) <| reset <| .goto fun _ => .copy)
  | .copy => .pop .counter (fun _ b => b) <|
      .branch Option.isSome
        (.push .scratch (fun _ => .mark) <| .push .output (fun _ => some .mark) <|
          reset <| .goto fun _ => .copy)
        (reset <| .goto fun _ => .restore)
  | .restore => .pop .scratch (fun _ b => b) <|
      .branch Option.isSome
        (.push .counter (fun _ => .mark) <| reset <| .goto fun _ => .restore)
        (.push .output (fun _ => some .pos) <| reset <| .goto fun _ => .next)
  | .emitThreshold => .pop .threshold (fun _ b => b) <|
      .branch Option.isSome
        (.push .output (fun _ => some .mark) <| reset <| .goto fun _ => .emitThreshold)
        (.push .output (fun _ => none) <| reset <| .goto fun _ => .emitDimension)
  | .emitDimension => .pop .counter (fun _ b => b) <|
      .branch Option.isSome
        (.push .output (fun _ => some .mark) <| reset <| .goto fun _ => .emitDimension)
        (.push .output (fun _ => none) <| reset <| .goto fun _ => .emitRows)
  | .emitRows => .pop .rows (fun _ b => b) <|
      .branch Option.isSome
        (.push .output (fun _ => some .mark) <| reset <| .goto fun _ => .emitRows)
        (reset .halt)

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .scan
  σ := State
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Symbol)
  m := program

def contents (input source counter scratch threshold rows : List Symbol)
    (out : List (Option Symbol)) : (k : Stack) → List (Alphabet k)
  | .input => input | .source => source | .counter => counter | .scratch => scratch
  | .threshold => threshold | .rows => rows | .output => out
def cfg (label : Option Label) (input source counter scratch threshold rows : List Symbol)
    (out : List (Option Symbol)) : computer.Cfg :=
  ⟨label,none,contents input source counter scratch threshold rows out⟩
abbrev Run (a b : computer.Cfg) (t : ℕ) := EvalsToInTime computer.step a (some b) t
def one {a b : computer.Cfg} (h : computer.step a = some b) : Run a b 1 :=
  { steps := 1, evals_in_steps := by simpa using! h, steps_le_m := le_rfl }
def seq {a b c : computer.Cfg} {m n : ℕ} (h : Run a b m) (h' : Run b c n) : Run a c (m+n) := by
  simpa [Nat.add_comm] using! EvalsToInTime.trans computer.step m n a b (some c) h h'

local macro "machine_step" : tactic => `(tactic|
  (simp [computer,FinTM2.step,cfg,program,contents,Alphabet,reset,cell,Function.update]
    <;> first | rfl | (funext k; cases k <;> rfl)))

def scan_run (bs src : List Symbol) (d : ℕ) :
    Run (cfg (some .scan) bs src (marks d) [] [] [] [])
      (cfg (some .dropEnd) [] (bs.reverse ++ src) (marks (bs.length+d)) [] [] [] [])
      (bs.length+1) := by
  induction bs generalizing src d with
  | nil => apply one; simp only [List.reverse_nil,List.nil_append,List.length_nil,zero_add]; machine_step
  | cons b bs ih =>
    have h : Run (cfg (some .scan) (b::bs) src (marks d) [] [] [] [])
        (cfg (some .scan) bs (b::src) (marks (d+1)) [] [] [] []) 1 := by
      apply one; simp only [marks,List.replicate_succ]; machine_step
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using seq h (ih (b::src) (d+1))

def threshold_run (t a d : ℕ) (src : List Symbol) :
    Run (cfg (some .threshold) [] (marks t ++ .pos :: src) (marks d) [] (marks a) [] [])
      (cfg (some .first) [] src (marks d) [] (marks (t+a)) [] []) (t+1) := by
  induction t generalizing a with
  | zero => apply one; simp only [marks,List.replicate_zero,List.nil_append,zero_add]; machine_step
  | succ t ih =>
    have h : Run (cfg (some .threshold) [] (marks (t+1) ++ .pos :: src) (marks d) [] (marks a) [] [])
        (cfg (some .threshold) [] (marks t ++ .pos :: src) (marks d) [] (marks (a+1)) [] []) 1 := by
      apply one; simp only [marks,List.replicate_succ,List.cons_append]; machine_step
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using seq h (ih (a+1))

def body_run (bs src : List Symbol) (d t r : ℕ) (out : List (Option Symbol))
    (hb : ∀ b ∈ bs, b ≠ Unary.Sym.endClause)
    (hs : src = [] ∨ ∃ tail, src = .endClause :: tail) :
    Run (cfg (some .body) [] (bs ++ src) (marks d) [] (marks t) (marks r) out)
      (cfg (some .copy) [] src (marks d) [] (marks t) (marks r)
        (some .endClause :: bs.reverse.map some ++ out)) (bs.length+1) := by
  induction bs generalizing out with
  | nil =>
    apply one
    rcases hs with rfl | ⟨tail,rfl⟩ <;> machine_step
  | cons b bs ih =>
    have hne := hb b (by simp)
    have h : Run (cfg (some .body) [] ((b::bs) ++ src) (marks d) [] (marks t) (marks r) out)
        (cfg (some .body) [] (bs ++ src) (marks d) [] (marks t) (marks r) (some b::out)) 1 := by
      apply one
      cases b <;> simp_all [computer,FinTM2.step,cfg,program,contents,Alphabet,reset,cell,Function.update]
      all_goals (funext k; cases k <;> rfl)
    simpa [List.reverse_cons,List.map_append,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
      using seq h (ih (some b::out) (fun b h => hb b (by simp [h])))

def copy_run (d a t r : ℕ) (src : List Symbol) (out : List (Option Symbol)) :
    Run (cfg (some .copy) [] src (marks d) (marks a) (marks t) (marks r) out)
      (cfg (some .restore) [] src [] (marks (d+a)) (marks t) (marks r)
        ((marks d).map some ++ out)) (d+1) := by
  induction d generalizing a out with
  | zero => apply one; simp only [marks,List.replicate_zero,List.map_nil,List.nil_append,zero_add]; machine_step
  | succ d ih =>
    have h : Run (cfg (some .copy) [] src (marks (d+1)) (marks a) (marks t) (marks r) out)
        (cfg (some .copy) [] src (marks d) (marks (a+1)) (marks t) (marks r) (some .mark::out)) 1 := by
      apply one; simp only [marks,List.replicate_succ]; machine_step
    have he : (marks d).map some ++ [some .mark] = (marks (d+1)).map some := by
      simp only [marks,List.map_replicate]; exact List.replicate_succ'.symm
    have h' := seq h (ih (a+1) (some .mark::out))
    rw [← List.singleton_append,← List.append_assoc,he] at h'
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h'

def restore_run (a d t r : ℕ) (src : List Symbol) (out : List (Option Symbol)) :
    Run (cfg (some .restore) [] src (marks d) (marks a) (marks t) (marks r) out)
      (cfg (some .next) [] src (marks (a+d)) [] (marks t) (marks r) (some .pos::out)) (a+1) := by
  induction a generalizing d with
  | zero => apply one; simp only [marks,List.replicate_zero,zero_add]; machine_step
  | succ a ih =>
    have h : Run (cfg (some .restore) [] src (marks d) (marks (a+1)) (marks t) (marks r) out)
        (cfg (some .restore) [] src (marks (d+1)) (marks a) (marks t) (marks r) out) 1 := by
      apply one; simp only [marks,List.replicate_succ]; machine_step
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using seq h (ih (d+1))

theorem source_boundary (rows : List Row) :
    (Unary.encode rows).reverse = [] ∨
      ∃ tail, (Unary.encode rows).reverse = .endClause :: tail := by
  induction rows using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton rows row _ =>
    right
    simp [Unary.encode,Unary.encodeClause,List.reverse_append]

def row_run (row : Row) (src : List Symbol) (d t r : ℕ) (out : List (Option Symbol))
    (hs : src = [] ∨ ∃ tail, src = .endClause :: tail) :
    Run (cfg (some .next) [] ((Unary.encodeClause row).reverse ++ src)
        (marks d) [] (marks t) (marks r) out)
      (cfg (some .next) [] src (marks d) [] (marks t) (marks (r+1)) (field (d,row) ++ out))
      ((Unary.encodeClause row).length+2*d+3) := by
  let bs := row.flatMap Unary.encodeLiteral
  have h₁ : Run (cfg (some .next) [] ((Unary.encodeClause row).reverse ++ src)
        (marks d) [] (marks t) (marks r) out)
      (cfg (some .body) [] (bs.reverse ++ src) (marks d) [] (marks t) (marks (r+1))
        (some .endClause :: none :: out)) 1 := by
    apply one
    simp only [Unary.encodeClause,List.reverse_append,List.reverse_singleton,
      List.cons_append,marks,List.replicate_succ]
    machine_step
  have h₂ := body_run bs.reverse src d t (r+1) (some .endClause :: none :: out)
    (fun b hb => body_no_end row b (List.mem_reverse.mp hb)) hs
  have h₃ := copy_run d 0 t (r+1) src
    (some .endClause :: bs.map some ++ some .endClause :: none :: out)
  have h₄ := restore_run d 0 t (r+1) src
    ((marks d).map some ++ some .endClause :: bs.map some ++ some .endClause :: none :: out)
  simp only [List.reverse_reverse,List.length_reverse,Nat.add_zero,marks,List.replicate_zero,List.append_assoc,List.cons_append] at h₂ h₃ h₄
  convert seq h₁ (seq h₂ (seq h₃ h₄)) using 1
  · simp [field,RationalDenseCoefficient.wire_eq,Unary.encodeClause,marks,bs,
      List.map_append,List.append_assoc]
  · simp only [Unary.encodeClause,List.length_append,List.length_singleton]
    dsimp [bs]
    omega

/-- The machine visits the rows backwards and prepends complete queries,
so the resulting query list has the original order and multiplicities. -/
def rows_run (rows : List Row) (d t r : ℕ) (out : List (Option Symbol)) :
    Run (cfg (some .next) [] (Unary.encode rows).reverse (marks d) [] (marks t) (marks r) out)
      (cfg (some .next) [] [] (marks d) [] (marks t) (marks (rows.length+r))
        (fields (rowQueries d rows) ++ out))
      ((Unary.encode rows).length+rows.length*(2*d+3)) := by
  induction rows using List.reverseRecOn generalizing r out with
  | nil =>
    exact { steps := 0, evals_in_steps := by simp [Unary.encode,rowQueries,fields], steps_le_m := by simp [Unary.encode] }
  | append_singleton rows row ih =>
    have h := seq (row_run row (Unary.encode rows).reverse d t r out (source_boundary rows))
      (ih (r+1) (field (d,row) ++ out))
    convert h using 1
    · simp [Unary.encode,List.reverse_append]
    · simp [rowQueries,fields,List.append_assoc]; congr 2; omega
    · simp [Unary.encode,List.length_append]; ring

def emitRows_run (r : ℕ) (out : List (Option Symbol)) :
    Run (cfg (some .emitRows) [] [] [] [] [] (marks r) out)
      (cfg none [] [] [] [] [] [] ((marks r).map some ++ out)) (r+1) := by
  induction r generalizing out with
  | zero => apply one; simp only [marks,List.replicate_zero,List.map_nil,List.nil_append]; machine_step
  | succ r ih =>
    have h : Run (cfg (some .emitRows) [] [] [] [] [] (marks (r+1)) out)
        (cfg (some .emitRows) [] [] [] [] [] (marks r) (some .mark::out)) 1 := by
      apply one; simp only [marks,List.replicate_succ]; machine_step
    have he : (marks r).map some ++ [some .mark] = (marks (r+1)).map some := by
      simp only [marks,List.map_replicate]; exact List.replicate_succ'.symm
    have h' := seq h (ih (some .mark::out))
    rw [← List.singleton_append,← List.append_assoc,he] at h'
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h'

def emitDimension_run (d r : ℕ) (out : List (Option Symbol)) :
    Run (cfg (some .emitDimension) [] [] (marks d) [] [] (marks r) out)
      (cfg (some .emitRows) [] [] [] [] [] (marks r) (none :: (marks d).map some ++ out)) (d+1) := by
  induction d generalizing out with
  | zero => apply one; simp only [marks,List.replicate_zero,List.map_nil]; machine_step
  | succ d ih =>
    have h : Run (cfg (some .emitDimension) [] [] (marks (d+1)) [] [] (marks r) out)
        (cfg (some .emitDimension) [] [] (marks d) [] [] (marks r) (some .mark::out)) 1 := by
      apply one; simp only [marks,List.replicate_succ]; machine_step
    have he : (marks d).map some ++ [some .mark] = (marks (d+1)).map some := by
      simp only [marks,List.map_replicate]; exact List.replicate_succ'.symm
    have h' := seq h (ih (some .mark::out))
    have he' : (marks d).map some ++ some .mark :: out = (marks (d+1)).map some ++ out := by
      rw [← List.singleton_append,← List.append_assoc,he]
    simp only [List.cons_append,he'] at h'
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h'

def emitThreshold_run (t d r : ℕ) (out : List (Option Symbol)) :
    Run (cfg (some .emitThreshold) [] [] (marks d) [] (marks t) (marks r) out)
      (cfg (some .emitDimension) [] [] (marks d) [] [] (marks r)
        (none :: (marks t).map some ++ out)) (t+1) := by
  induction t generalizing out with
  | zero => apply one; simp only [marks,List.replicate_zero,List.map_nil]; machine_step
  | succ t ih =>
    have h : Run (cfg (some .emitThreshold) [] [] (marks d) [] (marks (t+1)) (marks r) out)
        (cfg (some .emitThreshold) [] [] (marks d) [] (marks t) (marks r) (some .mark::out)) 1 := by
      apply one; simp only [marks,List.replicate_succ]; machine_step
    have he : (marks t).map some ++ [some .mark] = (marks (t+1)).map some := by
      simp only [marks,List.map_replicate]; exact List.replicate_succ'.symm
    have h' := seq h (ih (some .mark::out))
    have he' : (marks t).map some ++ some .mark :: out = (marks (t+1)).map some ++ out := by
      rw [← List.singleton_append,← List.append_assoc,he]
    simp only [List.cons_append,he'] at h'
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h'

def finish_run (d t r : ℕ) (out : List (Option Symbol)) :
    Run (cfg (some .next) [] [] (marks d) [] (marks t) (marks r) out)
      (cfg none [] [] [] [] [] [] (header r d t ++ out)) (t+d+r+4) := by
  have h₁ : Run (cfg (some .next) [] [] (marks d) [] (marks t) (marks r) out)
      (cfg (some .emitThreshold) [] [] (marks d) [] (marks t) (marks r) (none::out)) 1 := one (by machine_step)
  have h₂ := emitThreshold_run t d r (none::out)
  have h₃ := emitDimension_run d r (none :: (marks t).map some ++ none::out)
  have h₄ := emitRows_run r (none :: (marks d).map some ++ none :: (marks t).map some ++ none::out)
  simp only [List.cons_append,List.append_assoc] at h₂ h₃ h₄
  simpa [header,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    using seq h₁ (seq h₂ (seq h₃ h₄))

def first_run (rows : List Row) (d t : ℕ) :
    Run (cfg (some .first) [] (Unary.encode rows).reverse (marks d) [] (marks t) [] [])
      (cfg (some .next) [] (Unary.encode (paddedRows rows)).reverse (marks d) [] (marks t) [] []) 1 := by
  apply one
  cases rows with
  | nil => simp only [paddedRows,Unary.encode,Unary.encodeClause,List.flatMap_nil,List.nil_append,
      List.flatMap_cons,List.append_nil,List.reverse_nil,List.reverse_singleton]; machine_step
  | cons row rows =>
    have hne : (Unary.encode (row::rows)).reverse ≠ [] := by
      have := RationalDenseReduction.rows_length_le (row::rows)
      intro h
      have := congrArg List.length h
      simp only [List.length_reverse,List.length_nil,List.length_cons] at *
      omega
    cases he : (Unary.encode (row::rows)).reverse with
    | nil => exact (hne he).elim
    | cons b bs => simp only [paddedRows,he]; machine_step

/-- Full original-source preparation, with a quadratic transition clock.
The halting configuration resets control and empties every private stack. -/
def outputsInTime (x : List Row × ℕ) :
    TM2OutputsInTime computer (PadicRegressionLanguage.unaryEncoding.encode x)
      (some (prepared x)) (10*(sourceLength x+1)^2) := by
  obtain ⟨rows,t⟩ := x
  let d := sourceLength (rows,t)
  let rs := paddedRows rows
  let input := PadicRegressionLanguage.unaryEncoding.encode (rows,t)
  have h₁ := scan_run input [] 0
  have h₂ : Run (cfg (some .dropEnd) [] input.reverse (marks d) [] [] [] [])
      (cfg (some .threshold) [] (marks t ++ .pos :: (Unary.encode rows).reverse)
        (marks d) [] [] [] []) 1 := by
    apply one
    simp only [input,source_word,List.reverse_append,List.reverse_cons,
      marks,List.reverse_replicate,List.append_assoc,List.cons_append,List.nil_append]
    machine_step
  have h₃ := threshold_run t 0 d (Unary.encode rows).reverse
  have h₄ := first_run rows d t
  have h₅ := rows_run rs d t 0 []
  have h₆ := finish_run d t rs.length (fields (rowQueries d rs))
  simp only [Nat.add_zero,List.append_nil,marks,List.replicate_zero] at h₁ h₃ h₅
  have h := seq h₁ (seq h₂ (seq h₃ (seq h₄ (seq h₅ h₆))))
  have hi : cfg (some .scan) input [] [] [] [] [] [] = initList computer input := by
    simp only [cfg,initList,computer]; congr 1; funext k; cases k <;> rfl
  have ho : cfg none [] [] [] [] [] [] (prepared (rows,t)) = haltList computer (prepared (rows,t)) := by
    simp only [cfg,haltList,computer]; congr 1; funext k; cases k <;> rfl
  change Run (cfg (some .scan) input [] [] [] [] [] [])
    (cfg none [] [] [] [] [] [] (prepared (rows,t))) _ at h
  rw [hi,ho] at h
  apply MachinePrimitives.evalsToInTimeMono h
  have hb := RationalDenseReduction.source_bounds (rows,t)
  have hd := RationalDenseReduction.sourceLength_pos (rows,t)
  have hw : (Unary.encode rs).length ≤ d := by
    dsimp [rs,d]
    rw [RationalDenseReduction.sourceLength_eq]
    cases rows <;> simp [paddedRows,Unary.encode,Unary.encodeClause]; omega
  change input.length+1+(1+(t+1+(1+((Unary.encode rs).length+rs.length*(2*d+3)+(t+d+rs.length+4))))) ≤ _
  have hil : input.length = d := rfl
  rw [hil]
  have hr : rs.length ≤ d := hb.1
  have ht : t ≤ d := hb.2
  have hm := Nat.mul_le_mul_right (2*d+3) hr
  change _ ≤ 10*(d+1)^2
  nlinarith

end Machine

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime PadicRegressionLanguage.unaryEncoding outputEncoding prepared where
  tm := Machine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 10*(Polynomial.X+1)^2
  outputsFun x := by
    simpa [outputEncoding,sourceLength,Equiv.refl] using! Machine.outputsInTime x

/-- Every emitted query has the exact source-length dimension and is charged
to the complete original word, including its final threshold. -/
theorem prepared_query_bound (x : List Row × ℕ) (q : Query)
    (hq : q ∈ rowQueries (sourceLength x) (paddedRows x.1)) :
    (wire q.1 q.2).length ≤ 2*sourceLength x+2 := by
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hq
  exact RationalDenseCoefficient.query_length x row hr _ le_rfl

theorem prepared_length (x : List Row × ℕ) :
    (prepared x).length ≤ 5*(sourceLength x+1)^2 := by
  have h := RationalDenseQueries.fields_length_le
    (rowQueries (sourceLength x) (paddedRows x.1)) (2*sourceLength x+2)
    (prepared_query_bound x)
  have hb := RationalDenseReduction.source_bounds x
  have hlen : (rowQueries (sourceLength x) (paddedRows x.1)).length = (paddedRows x.1).length := by
    simp [rowQueries]
  rw [hlen] at h
  have hm := Nat.mul_le_mul_right (2*sourceLength x+2+1) hb.1
  simp only [prepared,header,List.length_append,List.length_cons,List.length_nil,
    List.length_map,marks,List.length_replicate]
  nlinarith

#print axioms Machine.rows_run
#print axioms Machine.outputsInTime
#print axioms computableInPolyTime
#print axioms prepared_length

end PhdThesisLean.RationalDenseSource
