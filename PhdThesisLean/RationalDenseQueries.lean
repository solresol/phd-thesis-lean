import PhdThesisLean.RationalDenseCoefficientBinary

/-!
# Executed generation of all dense coordinates of a sparse row

The input is the existing unary coordinate/row word, now with the coordinate
interpreted as the dense dimension. A finite machine copies the row for every
coordinate from zero through that dimension, including absent coordinates.
The queries are delimited for the subsequent coefficient-machine traversal.
-/
namespace PhdThesisLean.RationalDenseQueries

open LeanNPHardness LeanNPHardness.CNF
open Computability hiding FinEncoding finEncodingNatBool finEncodingBoolBool
open Turing hiding TM2ComputableInPolyTime TM2Computable TM2ComputableInTime
open StateTransition
open RationalDenseCoefficient (wire marks)
set_option backward.isDefEq.respectTransparency false

abbrev Symbol := Unary.Sym
abbrev Query := ℕ × PadicRegressionLanguage.Row

def field (x : Query) : List (Option Symbol) := (wire x.1 x.2).map some ++ [none]
def fields (xs : List Query) : List (Option Symbol) := xs.flatMap field

def readQueries : List (Option Symbol) → List Symbol → Option (List Query)
  | [], [] => some []
  | [], _ :: _ => none
  | some b :: bs, acc => readQueries bs (b :: acc)
  | none :: bs, acc => do
      let x ← RationalDenseCoefficient.inputEncoding.decode acc.reverse
      let xs ← readQueries bs []
      pure (x :: xs)

theorem readQueries_bits (bits : List Symbol) (tail : List (Option Symbol)) (acc : List Symbol) :
    readQueries (bits.map some ++ tail) acc = readQueries tail (bits.reverse ++ acc) := by
  induction bits generalizing acc with
  | nil => rfl
  | cons b bits ih => simpa [readQueries,List.reverse_cons,List.append_assoc] using ih (b :: acc)

@[simp] theorem readQueries_fields (xs : List Query) : readQueries (fields xs) [] = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [fields] at ih ⊢
    simp [field,List.append_assoc,readQueries_bits,readQueries,ih,
      RationalDenseCoefficient.inputEncoding,wire,Unary.decode_encode]

def encoding : FinEncoding (List Query) where
  Γ := Option Symbol
  encode := fields
  decode bs := readQueries bs []
  decode_encode := readQueries_fields
  ΓFin := inferInstance

def queries (d : ℕ) (r : PadicRegressionLanguage.Row) : List Query :=
  (List.range (d+1)).map (fun k => (k,r))

theorem queries_zero (r : PadicRegressionLanguage.Row) : queries 0 r = [(0,r)] := rfl
theorem queries_succ (d : ℕ) (r : PadicRegressionLanguage.Row) :
    queries (d+1) r = queries d r ++ [(d+1,r)] := by
  simp [queries,List.range_succ]

theorem fields_append (xs ys : List Query) : fields (xs ++ ys) = fields xs ++ fields ys := by
  simp [fields]

theorem count_le_length (xs : List Query) : xs.length ≤ (fields xs).length := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih =>
    simp only [fields,List.flatMap_cons,field,List.length_append,List.length_map,
      List.length_cons,List.length_nil] at *
    omega

namespace Machine

inductive Stack | input | counter | row | saved | output deriving DecidableEq, Fintype
inductive Label | start | load | readRow | next | copyRow | restoreRow | copyCount | restoreCount
  | advance | clear deriving DecidableEq, Fintype
abbrev State := Option Symbol
def Alphabet : Stack → Type | .output => Option Symbol | _ => Symbol
def reset (next : TM2.Stmt Alphabet Label State) : TM2.Stmt Alphabet Label State :=
  .load (fun _ => none) next
def cell (s : State) : Symbol := s.getD .mark

def program : Label → TM2.Stmt Alphabet Label State
  | .start => .pop .input (fun _ b => b) <| reset <| .goto fun _ => .load
  | .load => .pop .input (fun _ b => b) <|
      .branch (fun s => s == some .mark)
        (.push .counter (fun _ => .mark) <| reset <| .goto fun _ => .load)
        (reset <| .goto fun _ => .readRow)
  | .readRow => .pop .input (fun _ b => b) <|
      .branch Option.isSome
        (.push .row cell <| reset <| .goto fun _ => .readRow)
        (reset <| .goto fun _ => .next)
  | .next => .push .output (fun _ => none) <| reset <| .goto fun _ => .copyRow
  | .copyRow => .pop .row (fun _ b => b) <|
      .branch Option.isSome
        (.push .saved cell <| .push .output (fun s => some (cell s)) <|
          reset <| .goto fun _ => .copyRow)
        (reset <| .goto fun _ => .restoreRow)
  | .restoreRow => .pop .saved (fun _ b => b) <|
      .branch Option.isSome
        (.push .row cell <| reset <| .goto fun _ => .restoreRow)
        (.push .output (fun _ => some .endClause) <| reset <| .goto fun _ => .copyCount)
  | .copyCount => .pop .counter (fun _ b => b) <|
      .branch Option.isSome
        (.push .saved cell <| .push .output (fun s => some (cell s)) <|
          reset <| .goto fun _ => .copyCount)
        (reset <| .goto fun _ => .restoreCount)
  | .restoreCount => .pop .saved (fun _ b => b) <|
      .branch Option.isSome
        (.push .counter cell <| reset <| .goto fun _ => .restoreCount)
        (.push .output (fun _ => some .pos) <| reset <| .goto fun _ => .advance)
  | .advance => .pop .counter (fun _ b => b) <|
      .branch Option.isSome (reset <| .goto fun _ => .next) (reset <| .goto fun _ => .clear)
  | .clear => .pop .row (fun _ b => b) <|
      .branch Option.isSome (reset <| .goto fun _ => .clear) (reset .halt)

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .start
  σ := State
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Symbol)
  m := program

def contents (input counter row saved : List Symbol) (out : List (Option Symbol)) :
    (k : Stack) → List (Alphabet k)
  | .input => input | .counter => counter | .row => row | .saved => saved | .output => out
def cfg (label : Option Label) (input counter row saved : List Symbol)
    (out : List (Option Symbol)) : computer.Cfg := ⟨label,none,contents input counter row saved out⟩
abbrev Run (a b : computer.Cfg) (t : ℕ) := EvalsToInTime computer.step a (some b) t
def one {a b : computer.Cfg} (h : computer.step a = some b) : Run a b 1 :=
  { steps := 1, evals_in_steps := by simpa using! h, steps_le_m := le_rfl }
def seq {a b c : computer.Cfg} {m n : ℕ} (h : Run a b m) (h' : Run b c n) : Run a c (m+n) := by
  simpa [Nat.add_comm] using! EvalsToInTime.trans computer.step m n a b (some c) h h'

local macro "machine_step" : tactic => `(tactic|
  (simp [computer,FinTM2.step,cfg,program,contents,Alphabet,reset,cell,Function.update]
    <;> first | rfl | (funext k; cases k <;> rfl)))

def load_run (d c : ℕ) (bs : List Symbol) :
    Run (cfg (some .load) (marks d ++ .endClause :: bs) (marks c) [] [] [])
      (cfg (some .readRow) bs (marks (d+c)) [] [] []) (d+1) := by
  induction d generalizing c with
  | zero => apply one; simp only [marks,List.replicate_zero,List.nil_append,zero_add]; machine_step
  | succ d ih =>
    have h : Run (cfg (some .load) (marks (d+1) ++ .endClause :: bs) (marks c) [] [] [])
        (cfg (some .load) (marks d ++ .endClause :: bs) (marks (c+1)) [] [] []) 1 := by
      apply one; simp only [marks,List.replicate_succ,List.cons_append]; machine_step
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using seq h (ih (c+1))

def read_run (bs row : List Symbol) (c : ℕ) :
    Run (cfg (some .readRow) bs (marks c) row [] [])
      (cfg (some .next) [] (marks c) (bs.reverse ++ row) [] []) (bs.length+1) := by
  induction bs generalizing row with
  | nil => exact one (by machine_step)
  | cons b bs ih =>
    have h : Run (cfg (some .readRow) (b::bs) (marks c) row [] [])
        (cfg (some .readRow) bs (marks c) (b::row) [] []) 1 := one (by machine_step)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
      using seq h (ih (b::row))

def copyRow_run (row saved : List Symbol) (c : ℕ) (out : List (Option Symbol)) :
    Run (cfg (some .copyRow) [] (marks c) row saved out)
      (cfg (some .restoreRow) [] (marks c) [] (row.reverse ++ saved)
        (row.reverse.map some ++ out)) (row.length+1) := by
  induction row generalizing saved out with
  | nil => exact one (by machine_step)
  | cons b row ih =>
    have h : Run (cfg (some .copyRow) [] (marks c) (b::row) saved out)
        (cfg (some .copyRow) [] (marks c) row (b::saved) (some b::out)) 1 := one (by machine_step)
    simpa [List.reverse_cons,List.map_append,List.append_assoc,Nat.add_comm,Nat.add_left_comm,
      Nat.add_assoc] using seq h (ih (b::saved) (some b::out))

def restoreRow_run (saved row : List Symbol) (c : ℕ) (out : List (Option Symbol)) :
    Run (cfg (some .restoreRow) [] (marks c) row saved out)
      (cfg (some .copyCount) [] (marks c) (saved.reverse ++ row) []
        (some .endClause :: out)) (saved.length+1) := by
  induction saved generalizing row with
  | nil => exact one (by machine_step)
  | cons b saved ih =>
    have h : Run (cfg (some .restoreRow) [] (marks c) row (b::saved) out)
        (cfg (some .restoreRow) [] (marks c) (b::row) saved out) 1 := one (by machine_step)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
      using seq h (ih (b::row))

def copyCount_run (c s : ℕ) (row : List Symbol) (out : List (Option Symbol)) :
    Run (cfg (some .copyCount) [] (marks c) row (marks s) out)
      (cfg (some .restoreCount) [] [] row (marks (c+s)) ((marks c).map some ++ out)) (c+1) := by
  induction c generalizing s out with
  | zero => apply one; simp only [marks,List.replicate_zero,List.map_nil,List.nil_append,zero_add]; machine_step
  | succ c ih =>
    have h : Run (cfg (some .copyCount) [] (marks (c+1)) row (marks s) out)
        (cfg (some .copyCount) [] (marks c) row (marks (s+1)) (some .mark::out)) 1 := by
      apply one; simp only [marks,List.replicate_succ]; machine_step
    have he : (marks c).map some ++ [some .mark] = (marks (c+1)).map some := by
      simp only [marks,List.map_replicate]
      exact List.replicate_succ'.symm
    have h' := seq h (ih (s+1) (some .mark::out))
    rw [← List.singleton_append,← List.append_assoc,he] at h'
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h'

def restoreCount_run (s c : ℕ) (row : List Symbol) (out : List (Option Symbol)) :
    Run (cfg (some .restoreCount) [] (marks c) row (marks s) out)
      (cfg (some .advance) [] (marks (s+c)) row [] (some .pos::out)) (s+1) := by
  induction s generalizing c with
  | zero => apply one; simp only [marks,List.replicate_zero,zero_add]; machine_step
  | succ s ih =>
    have h : Run (cfg (some .restoreCount) [] (marks c) row (marks (s+1)) out)
        (cfg (some .restoreCount) [] (marks (c+1)) row (marks s) out) 1 := by
      apply one; simp only [marks,List.replicate_succ]; machine_step
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using seq h (ih (c+1))

def cycle (d : ℕ) (r : PadicRegressionLanguage.Row) (out : List (Option Symbol)) :
    Run (cfg (some .next) [] (marks d) (Unary.encodeClause r).reverse [] out)
      (cfg (some .advance) [] (marks d) (Unary.encodeClause r).reverse [] (field (d,r) ++ out))
      (2*(Unary.encodeClause r).length+2*d+5) := by
  have h₁ : Run (cfg (some .next) [] (marks d) (Unary.encodeClause r).reverse [] out)
      (cfg (some .copyRow) [] (marks d) (Unary.encodeClause r).reverse [] (none::out)) 1 :=
    one (by machine_step)
  have h₂ := copyRow_run (Unary.encodeClause r).reverse [] d (none::out)
  have h₃ := restoreRow_run (Unary.encodeClause r) [] d ((Unary.encodeClause r).map some ++ none::out)
  have h₄ := copyCount_run d 0 (Unary.encodeClause r).reverse
    (some .endClause :: (Unary.encodeClause r).map some ++ none::out)
  have h₅ := restoreCount_run d 0 (Unary.encodeClause r).reverse
    ((marks d).map some ++ some .endClause :: (Unary.encodeClause r).map some ++ none::out)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,Nat.add_zero,marks,
    List.replicate_zero,List.cons_append,List.append_assoc] at h₂ h₃ h₄ h₅
  convert seq h₁ (seq h₂ (seq h₃ (seq h₄ h₅))) using 1
  · simp [field,RationalDenseCoefficient.wire_eq,marks,List.map_append,List.append_assoc]
  · omega

def clear_run (row : List Symbol) (out : List (Option Symbol)) :
    Run (cfg (some .clear) [] [] row [] out) (cfg none [] [] [] [] out) (row.length+1) := by
  induction row with
  | nil => exact one (by machine_step)
  | cons b row ih =>
    have h : Run (cfg (some .clear) [] [] (b::row) [] out)
      (cfg (some .clear) [] [] row [] out) 1 := one (by machine_step)
    simpa [Nat.add_comm,Nat.add_assoc] using seq h ih

/-- All coordinates are generated, in increasing order, by descending through
the unary counter and prepending each complete field. Every copy is charged. -/
def all_run (d : ℕ) (r : PadicRegressionLanguage.Row) (out : List (Option Symbol)) :
    Run (cfg (some .next) [] (marks d) (Unary.encodeClause r).reverse [] out)
      (cfg none [] [] [] [] (fields (queries d r) ++ out))
      ((d+1)*(2*(Unary.encodeClause r).length+2*d+6)+(Unary.encodeClause r).length+1) := by
  induction d generalizing out with
  | zero =>
    have ha : Run (cfg (some .advance) [] (marks 0) (Unary.encodeClause r).reverse [] (field (0,r)++out))
        (cfg (some .clear) [] [] (Unary.encodeClause r).reverse [] (field (0,r)++out)) 1 := by
      apply one; simp only [marks,List.replicate_zero]; machine_step
    have h := seq (cycle 0 r out) (seq ha (clear_run (Unary.encodeClause r).reverse (field (0,r)++out)))
    simp only [queries_zero,fields,List.flatMap_cons,List.flatMap_nil,List.append_nil] at ⊢
    apply MachinePrimitives.evalsToInTimeMono h
    simp only [List.length_reverse]
    omega
  | succ d ih =>
    have ha : Run (cfg (some .advance) [] (marks (d+1)) (Unary.encodeClause r).reverse [] (field (d+1,r)++out))
        (cfg (some .next) [] (marks d) (Unary.encodeClause r).reverse [] (field (d+1,r)++out)) 1 := by
      apply one; simp only [marks,List.replicate_succ]; machine_step
    have h := seq (cycle (d+1) r out) (seq ha (ih (field (d+1,r)++out)))
    simp only [queries_succ,fields,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc] at h ⊢
    exact MachinePrimitives.evalsToInTimeMono h (by nlinarith)

def outputsInTime (d : ℕ) (r : PadicRegressionLanguage.Row) :
    TM2OutputsInTime computer (wire d r) (some (fields (queries d r)))
      (10*((wire d r).length+1)^2) := by
  have h₁ : Run (cfg (some .start) (wire d r) [] [] [] [])
      (cfg (some .load) (marks d ++ .endClause :: Unary.encodeClause r) (marks 0) [] [] []) 1 := by
    apply one; simp only [RationalDenseCoefficient.wire_eq,marks,List.replicate_zero]; machine_step
  have h₂ := load_run d 0 (Unary.encodeClause r)
  have h₃ := read_run (Unary.encodeClause r) [] d
  have h₄ := all_run d r []
  simp only [Nat.add_zero,List.append_nil] at h₂ h₃ h₄
  have h := seq h₁ (seq h₂ (seq h₃ h₄))
  have hi : cfg (some .start) (wire d r) [] [] [] [] = initList computer (wire d r) := by
    simp only [cfg,initList,computer]
    congr 1; funext k; cases k <;> rfl
  have ho : cfg none [] [] [] [] (fields (queries d r)) = haltList computer (fields (queries d r)) := by
    simp only [cfg,haltList,computer]
    congr 1; funext k; cases k <;> rfl
  rw [hi,ho] at h
  apply MachinePrimitives.evalsToInTimeMono h
  simp only [RationalDenseCoefficient.wire_eq,List.length_cons,List.length_append,marks,List.length_replicate]
  nlinarith

end Machine

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime RationalDenseCoefficient.inputEncoding encoding
      (fun x => queries x.1 x.2) where
  tm := Machine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 10*(Polynomial.X+1)^2
  outputsFun x := by
    simpa [RationalDenseCoefficient.inputEncoding,encoding,Equiv.refl] using! Machine.outputsInTime x.1 x.2

theorem query_wire_le (d : ℕ) (r : PadicRegressionLanguage.Row) (x : Query)
    (hx : x ∈ queries d r) : (wire x.1 x.2).length ≤ (wire d r).length := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  have hk' := List.mem_range.mp hk
  simp only [RationalDenseCoefficient.wire_eq,List.length_cons,List.length_append,
    marks,List.length_replicate]
  omega

theorem fields_length_le (xs : List Query) (s : ℕ)
    (h : ∀ x ∈ xs, (wire x.1 x.2).length ≤ s) :
    (fields xs).length ≤ xs.length*(s+1) := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [fields,List.flatMap_cons,field,List.length_append,List.length_map,
      List.length_cons,List.length_nil] at *
    nlinarith

theorem queries_length (d : ℕ) (r : PadicRegressionLanguage.Row) :
    (queries d r).length = d+1 := by simp [queries]

theorem queries_wire_length (d : ℕ) (r : PadicRegressionLanguage.Row) :
    (fields (queries d r)).length ≤ ((wire d r).length+1)^2 := by
  have h := fields_length_le (queries d r) (wire d r).length (query_wire_le d r)
  rw [queries_length] at h
  have hd : d+1 ≤ (wire d r).length+1 := by
    simp only [RationalDenseCoefficient.wire_eq,List.length_cons,List.length_append,
      marks,List.length_replicate]
    omega
  nlinarith

#print axioms Machine.all_run
#print axioms Machine.outputsInTime
#print axioms computableInPolyTime

end PhdThesisLean.RationalDenseQueries
