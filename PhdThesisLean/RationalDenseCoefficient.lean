import PhdThesisLean.RationalDenseReduction

/-!
# Executed sparse-row coefficient extraction

A runtime unary coordinate and one signed sparse row are read from the existing
unary CNF alphabet. The finite machine compares labels by moving query marks
to a temporary stack and restoring them, counts matching positive and negative
occurrences, cancels those counts, and emits the canonical signed unary integer.
Every transition, including restoration and private-stack cleanup, is charged.
This is a component of the dense hardness conversion, not its binary serializer.
-/
namespace PhdThesisLean.RationalDenseCoefficient

open LeanNPHardness LeanNPHardness.CNF
open Computability hiding FinEncoding finEncodingNatBool finEncodingBoolBool
open Turing hiding TM2ComputableInPolyTime TM2Computable TM2ComputableInTime
open Unary (encodeLiteral encodeClause)
abbrev Symbol := Unary.Sym
open RationalDenseReduction (rowEntry literalEntry label)
set_option backward.isDefEq.respectTransparency false

def marks (n : ℕ) : List Symbol := List.replicate n .mark
def sign (negative : Bool) : Symbol := if negative then .neg else .pos
def literal (negative : Bool) (v : ℕ) : Literal ℕ :=
  if negative then .negative v else .positive v
def intLiteral (z : ℤ) : Literal ℕ := literal (decide (z < 0)) z.natAbs
def encodeInt (z : ℤ) : List Symbol := Unary.encode [[intLiteral z]]
def wire (k : ℕ) (r : PadicRegressionLanguage.Row) : List Symbol :=
  Unary.encode [[.positive k],r]

theorem wire_eq (k : ℕ) (r : PadicRegressionLanguage.Row) :
    wire k r = .pos :: marks k ++ .endClause :: encodeClause r := by
  simp [wire,Unary.encode,encodeClause,encodeLiteral,marks]

theorem encodeInt_nonneg (n : ℕ) :
    encodeInt (n : ℤ) = .pos :: marks n ++ [.endClause] := by
  simp [encodeInt,intLiteral,literal,Unary.encode,encodeClause,encodeLiteral,marks,show ¬(n : ℤ) < 0 by omega]

theorem encodeInt_neg (n : ℕ) (hn : 0 < n) :
    encodeInt (-(n : ℤ)) = .neg :: marks n ++ [.endClause] := by
  simp [encodeInt,intLiteral,literal,Unary.encode,encodeClause,encodeLiteral,marks,hn]

def inputEncoding : FinEncoding (ℕ × PadicRegressionLanguage.Row) where
  Γ := Symbol
  encode x := wire x.1 x.2
  decode bs := (Unary.decode bs).bind fun f => match f with
    | [[.positive k],r] => some (k,r)
    | _ => none
  decode_encode x := by simp [wire,Unary.decode_encode]
  ΓFin := inferInstance

def outputEncoding : FinEncoding ℤ where
  Γ := Symbol
  encode := encodeInt
  decode bs := (Unary.decode bs).bind fun f => match f with
    | [[.positive n]] => some (n : ℤ)
    | [[.negative n]] => some (-(n : ℤ))
    | _ => none
  decode_encode z := by
    simp only [encodeInt,Unary.decode_encode,Option.bind_some]
    cases z with
    | ofNat n => simp [intLiteral,literal,show ¬(n : ℤ) < 0 by omega]
    | negSucc n =>
      have hn : Int.negSucc n < 0 := by omega
      simp [intLiteral,literal,hn]
      omega
  ΓFin := inferInstance

/-- Two separate physical counters, before cancellation. -/
def counts (k : ℕ) : PadicRegressionLanguage.Row → ℕ × ℕ
  | [] => (0,0)
  | .positive v :: r =>
      let c := counts k r
      (c.1 + if v = k then 1 else 0,c.2)
  | .negative v :: r =>
      let c := counts k r
      (c.1,c.2 + if v = k then 1 else 0)

theorem counts_value (k : ℕ) (r : PadicRegressionLanguage.Row) :
    (counts k r).1 - ((counts k r).2 : ℤ) = rowEntry r k := by
  induction r with
  | nil => simp [counts,rowEntry]
  | cons l r ih =>
    cases l <;> simp only [counts,rowEntry,List.map_cons,List.sum_cons,literalEntry] at *
    all_goals split <;> simp_all
    all_goals omega

theorem counts_le (k : ℕ) (r : PadicRegressionLanguage.Row) :
    (counts k r).1 + (counts k r).2 ≤ r.length := by
  induction r with
  | nil => simp [counts]
  | cons l r ih => cases l <;> simp only [counts,List.length_cons] <;> split <;> omega

namespace Machine
inductive Label
  | start | load | next | scan (negative overflow : Bool)
  | restore (negative equal : Bool) (following : Symbol)
  | clear | cancel | positive | negative
  deriving DecidableEq, Fintype
inductive Stack | input | query | saved | pos | neg | output
  deriving DecidableEq, Fintype
abbrev State := Option Symbol × Option Symbol
def initial : State := (none,none)
def Alphabet (_ : Stack) := Symbol
def go (l : Label) : TM2.Stmt Alphabet Label State :=
  .load (fun _ => initial) (.goto fun _ => l)
def observe (s : State) (b : Option Symbol) : State := (b,s.2)
def observeQuery (s : State) (b : Option Symbol) : State := (s.1,b)
def route (s : Symbol) : Label :=
  match s with | .pos => .scan false false | .neg => .scan true false | _ => .clear
def program : Label → TM2.Stmt Alphabet Label State
  | .start => .pop .input observe (.push .output (fun _ => .endClause) (go .load))
  | .load => .pop .input observe <| .branch (fun s => decide (s.1 = some .mark))
      (.push .query (fun _ => .mark) (go .load)) (go .next)
  | .next => .pop .input observe <|
      .branch (fun s => decide (s.1 = some .pos)) (go (.scan false false))
        (.branch (fun s => decide (s.1 = some .neg)) (go (.scan true false)) (go .clear))
  | .scan neg overflow => .pop .input observe <| .branch (fun s => decide (s.1 = some .mark))
      (.pop .query observeQuery <| .branch (fun s => s.2.isSome)
        (.push .saved (fun _ => .mark) (go (.scan neg overflow)))
        (go (.scan neg true)))
      (.peek .query observeQuery <|
        .load (fun s => s) (.goto fun s =>
          .restore neg (!overflow && s.2.isNone) (s.1.getD .endClause)))
  | .restore neg eq following => .pop .saved observeQuery <| .branch (fun s => s.2.isSome)
      (.push .query (fun _ => .mark) (go (.restore neg eq following)))
      (if eq then .push (if neg then .neg else .pos) (fun _ => .mark) (go (route following))
       else go (route following))
  | .clear => .pop .query observeQuery <| .branch (fun s => s.2.isSome)
      (go .clear) (go .cancel)
  | .cancel => .pop .pos observe <| .pop .neg observeQuery <|
      .branch (fun s => s.1.isSome)
        (.branch (fun s => s.2.isSome) (go .cancel)
          (.push .output (fun _ => .mark) (go .positive)))
        (.branch (fun s => s.2.isSome)
          (.push .output (fun _ => .mark) (go .negative))
          (.push .output (fun _ => .pos) (.load (fun _ => initial) .halt)))
  | .positive => .pop .pos observe <| .branch (fun s => s.1.isSome)
      (.push .output (fun _ => .mark) (go .positive))
      (.push .output (fun _ => .pos) (.load (fun _ => initial) .halt))
  | .negative => .pop .neg observe <| .branch (fun s => s.1.isSome)
      (.push .output (fun _ => .mark) (go .negative))
      (.push .output (fun _ => .neg) (.load (fun _ => initial) .halt))

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .start
  σ := State
  initialState := initial
  Γk₀Fin := inferInstanceAs (Fintype Symbol)
  m := program
def contents (bs : List Symbol) (q s a b : ℕ) (out : List Symbol) :
    (k : Stack) → List (Alphabet k)
  | .input => bs | .query => marks q | .saved => marks s
  | .pos => marks a | .neg => marks b | .output => out
def cfg (l : Label) (state : State) (bs : List Symbol) (q s a b : ℕ)
    (out : List Symbol) : computer.Cfg := ⟨some l,state,contents bs q s a b out⟩
def tick := fun q : Option computer.Cfg => q.bind computer.step

theorem load_run (k q a b : ℕ) (bs out : List Symbol) :
    tick^[k+1] (some (cfg .load initial (marks k ++ .endClause :: bs) q 0 a b out)) =
      some (cfg .next initial bs (q+k) 0 a b out) := by
  induction k generalizing q with
  | zero =>
    simp [tick,cfg,computer,FinTM2.step,program,observe,go,initial,contents,marks,Function.update]
    funext j; cases j <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hs : tick (some (cfg .load initial (marks (k+1) ++ .endClause :: bs) q 0 a b out)) =
        some (cfg .load initial (marks k ++ .endClause :: bs) (q+1) 0 a b out) := by
      simp [tick,cfg,computer,FinTM2.step,program,observe,go,initial,contents,marks,
        List.replicate_succ,Function.update]
      funext j; cases j <;> rfl
    rw [hs,ih]
    congr 2; omega

theorem scan_marks (v q s a b : ℕ) (neg overflow : Bool) (bs out : List Symbol) :
    tick^[v] (some (cfg (.scan neg overflow) initial (marks v ++ bs) q s a b out)) =
      some (cfg (.scan neg (overflow || decide (q < v))) initial bs
        (q-v) (s+min q v) a b out) := by
  induction v generalizing q s overflow with
  | zero => simp [marks]
  | succ v ih =>
    rw [Function.iterate_succ_apply]
    cases q with
    | zero =>
      have hs : tick (some (cfg (.scan neg overflow) initial (marks (v+1) ++ bs) 0 s a b out)) =
          some (cfg (.scan neg true) initial (marks v ++ bs) 0 s a b out) := by
        simp [tick,cfg,computer,FinTM2.step,program,observe,observeQuery,go,initial,
          contents,marks,List.replicate_succ,Function.update]
        funext j; cases j <;> rfl
      rw [hs,ih]
      simp
    | succ q =>
      have hs : tick (some (cfg (.scan neg overflow) initial (marks (v+1) ++ bs) (q+1) s a b out)) =
          some (cfg (.scan neg overflow) initial (marks v ++ bs) q (s+1) a b out) := by
        simp [tick,cfg,computer,FinTM2.step,program,observe,observeQuery,go,initial,
          contents,marks,List.replicate_succ,Function.update]
        funext j; cases j <;> rfl
      rw [hs,ih]
      simp [Nat.add_comm,Nat.add_left_comm]

theorem restore_run (s q a b : ℕ) (neg eq : Bool) (following : Symbol)
    (state : State) (bs out : List Symbol) :
    tick^[s+1] (some (cfg (.restore neg eq following) state bs q s a b out)) =
      some (cfg (route following) initial bs (q+s) 0
        (a + if eq && !neg then 1 else 0) (b + if eq && neg then 1 else 0) out) := by
  induction s generalizing q state with
  | zero =>
    cases neg <;> cases eq <;>
      simp [tick,cfg,computer,FinTM2.step,program,observeQuery,go,initial,contents,marks,
        Function.update]
    all_goals funext j; cases j <;> rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    have hs : tick (some (cfg (.restore neg eq following) state bs q (s+1) a b out)) =
        some (cfg (.restore neg eq following) initial bs (q+1) s a b out) := by
      simp [tick,cfg,computer,FinTM2.step,program,observeQuery,go,initial,contents,marks,
        Function.update,List.replicate_succ]
      funext j; cases j <;> rfl
    rw [hs,ih]
    congr 2; omega

/-- The delimiter is retained in finite control while the query is restored. -/
theorem literal_run (k v a b : ℕ) (neg : Bool) (following : Symbol)
    (h : following ≠ .mark) (bs out : List Symbol) :
    tick^[v+1+(min k v+1)]
      (some (cfg (.scan neg false) initial (marks v ++ following :: bs) k 0 a b out)) =
      some (cfg (route following) initial bs k 0
        (a + if v = k ∧ neg = false then 1 else 0)
        (b + if v = k ∧ neg = true then 1 else 0) out) := by
  rw [show v+1+(min k v+1) = (min k v+1)+1+v by omega,
    Function.iterate_add_apply,scan_marks]
  simp only [Bool.false_or,Nat.zero_add]
  rw [Function.iterate_add_apply,Function.iterate_one]
  have hs : tick (some (cfg (.scan neg (decide (k < v))) initial
      (following::bs) (k-v) (min k v) a b out)) =
      some (cfg (.restore neg (decide (v=k)) following)
        (some following,(marks (k-v)).head?) bs (k-v) (min k v) a b out) := by
    have he : (!decide (k < v) && (marks (k-v)).head?.isNone) = decide (v=k) := by
      by_cases heq : v = k
      · subst v; simp [marks]
      · by_cases hlt : k < v
        · simp [hlt,heq]
        · have hp : 0 < k-v := by omega
          obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
          simp [hq,marks,heq,List.replicate_succ]
    simp [tick,cfg,computer,FinTM2.step,program,observe,observeQuery,initial,contents,h,he]
    funext j; cases j <;> rfl
  rw [hs,restore_run]
  have hk : k-v+min k v = k := by omega
  cases neg <;> simp [hk]

def first : PadicRegressionLanguage.Row → Symbol
  | [] => .endClause | .positive _ :: _ => .pos | .negative _ :: _ => .neg
def rest : PadicRegressionLanguage.Row → List Symbol
  | [] => [] | .positive v :: r | .negative v :: r => marks v ++ encodeClause r
theorem first_ne (r : PadicRegressionLanguage.Row) : first r ≠ .mark := by
  cases r with | nil => decide | cons l r => cases l <;> simp [first]
theorem clause_split (r : PadicRegressionLanguage.Row) :
    encodeClause r = first r :: rest r := by
  cases r with
  | nil => rfl
  | cons l r => cases l <;> simp [encodeClause,encodeLiteral,first,rest,marks]

def rowTime (k : ℕ) (r : PadicRegressionLanguage.Row) : ℕ :=
  (r.map fun l => label l + 1 + (min k (label l)+1)).sum

theorem row_run (k a b : ℕ) (r : PadicRegressionLanguage.Row) (out : List Symbol) :
    tick^[rowTime k r] (some (cfg (route (first r)) initial (rest r) k 0 a b out)) =
      some (cfg .clear initial [] k 0 (a+(counts k r).1) (b+(counts k r).2) out) := by
  induction r generalizing a b with
  | nil => rfl
  | cons l r ih =>
    cases l with
    | positive v =>
      simp only [rowTime,List.map_cons,List.sum_cons,label]
      rw [Nat.add_comm,Function.iterate_add_apply]
      have hs := literal_run k v a b false (first r) (first_ne r) (rest r) out
      rw [← clause_split] at hs
      simp only [first,route,rest]
      rw [hs]
      simp only [Bool.false_eq_true,and_true,and_false,ite_false,Nat.add_zero]
      change tick^[rowTime k r] _ = _
      rw [ih]
      simp [counts,Nat.add_assoc,Nat.add_comm]
    | negative v =>
      simp only [rowTime,List.map_cons,List.sum_cons,label]
      rw [Nat.add_comm,Function.iterate_add_apply]
      have hs := literal_run k v a b true (first r) (first_ne r) (rest r) out
      rw [← clause_split] at hs
      simp only [first,route,rest]
      rw [hs]
      simp only [Bool.true_eq_false,and_true,and_false,ite_false,Nat.add_zero]
      change tick^[rowTime k r] _ = _
      rw [ih]
      simp [counts,Nat.add_assoc,Nat.add_comm]

theorem rowTime_le (k : ℕ) (r : PadicRegressionLanguage.Row) :
    rowTime k r ≤ 2*(encodeClause r).length := by
  have h : rowTime k r ≤ 2*(r.flatMap encodeLiteral).length := by
    induction r with
    | nil => simp [rowTime]
    | cons l r ih =>
      simp only [rowTime,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
        RationalDenseReduction.literal_length] at *
      have := Nat.min_le_right k (label l)
      omega
  simp only [encodeClause,List.length_append,List.length_singleton]
  omega

theorem clear_run (k a b : ℕ) (out : List Symbol) :
    tick^[k+1] (some (cfg .clear initial [] k 0 a b out)) =
      some (cfg .cancel initial [] 0 0 a b out) := by
  induction k with
  | zero =>
    simp [tick,cfg,computer,FinTM2.step,program,observeQuery,go,initial,contents,marks]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hs : tick (some (cfg .clear initial [] (k+1) 0 a b out)) =
        some (cfg .clear initial [] k 0 a b out) := by
      simp [tick,cfg,computer,FinTM2.step,program,observeQuery,go,initial,contents,marks,
        List.replicate_succ]
      funext j; cases j <;> rfl
    rw [hs,ih]

theorem positive_run (a m : ℕ) :
    tick^[a+1] (some (cfg .positive initial [] 0 0 a 0 (marks m ++ [.endClause]))) =
      some (haltList computer (.pos :: marks (a+m) ++ [.endClause])) := by
  induction a generalizing m with
  | zero =>
    simp [tick,cfg,computer,FinTM2.step,program,observe,initial,contents,marks,
      haltList,Function.update]
    funext j; cases j <;> rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    have hs : tick (some (cfg .positive initial [] 0 0 (a+1) 0 (marks m ++ [.endClause]))) =
        some (cfg .positive initial [] 0 0 a 0 (marks (m+1) ++ [.endClause])) := by
      simp [tick,cfg,computer,FinTM2.step,program,observe,go,initial,contents,marks,
        List.replicate_succ,Function.update]
      funext j; cases j <;> rfl
    rw [hs,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem negative_run (b m : ℕ) :
    tick^[b+1] (some (cfg .negative initial [] 0 0 0 b (marks m ++ [.endClause]))) =
      some (haltList computer (.neg :: marks (b+m) ++ [.endClause])) := by
  induction b generalizing m with
  | zero =>
    simp [tick,cfg,computer,FinTM2.step,program,observe,initial,contents,marks,
      haltList,Function.update]
    funext j; cases j <;> rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply]
    have hs : tick (some (cfg .negative initial [] 0 0 0 (b+1) (marks m ++ [.endClause]))) =
        some (cfg .negative initial [] 0 0 0 b (marks (m+1) ++ [.endClause])) := by
      simp [tick,cfg,computer,FinTM2.step,program,observe,go,initial,contents,marks,
        List.replicate_succ,Function.update]
      funext j; cases j <;> rfl
    rw [hs,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem cancel_run (a b : ℕ) :
    tick^[max a b+1] (some (cfg .cancel initial [] 0 0 a b [.endClause])) =
      some (haltList computer (encodeInt ((a : ℤ)-b))) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      simp [tick,cfg,computer,FinTM2.step,program,observe,observeQuery,initial,contents,
        marks,haltList,Function.update]
      funext j; cases j <;> rfl
    | succ b =>
      simp only [Nat.zero_max,Nat.cast_zero,zero_sub]
      rw [Function.iterate_succ_apply]
      have hs : tick (some (cfg .cancel initial [] 0 0 0 (b+1) [.endClause])) =
          some (cfg .negative initial [] 0 0 0 b (marks 1 ++ [.endClause])) := by
        simp [tick,cfg,computer,FinTM2.step,program,observe,observeQuery,go,initial,
          contents,marks,List.replicate_succ,Function.update]
        funext j; cases j <;> rfl
      rw [hs,negative_run,encodeInt_neg (b+1) (by omega)]
  | succ a ih =>
    cases b with
    | zero =>
      simp only [Nat.max_zero,Nat.cast_zero,sub_zero]
      rw [Function.iterate_succ_apply]
      have hs : tick (some (cfg .cancel initial [] 0 0 (a+1) 0 [.endClause])) =
          some (cfg .positive initial [] 0 0 a 0 (marks 1 ++ [.endClause])) := by
        simp [tick,cfg,computer,FinTM2.step,program,observe,observeQuery,go,initial,
          contents,marks,List.replicate_succ,Function.update]
        funext j; cases j <;> rfl
      rw [hs,positive_run,encodeInt_nonneg]
    | succ b =>
      rw [show max (a+1) (b+1)+1 = (max a b+1)+1 by omega,Function.iterate_succ_apply]
      have hs : tick (some (cfg .cancel initial [] 0 0 (a+1) (b+1) [.endClause])) =
          some (cfg .cancel initial [] 0 0 a b [.endClause]) := by
        simp [tick,cfg,computer,FinTM2.step,program,observe,observeQuery,go,initial,
          contents,marks,List.replicate_succ,Function.update]
        funext j; cases j <;> rfl
      rw [hs,ih]
      congr 3
      omega

def time (k : ℕ) (r : PadicRegressionLanguage.Row) : ℕ :=
  1+(k+1)+1+rowTime k r+(k+1)+(max (counts k r).1 (counts k r).2+1)

theorem time_le (k : ℕ) (r : PadicRegressionLanguage.Row) :
    time k r ≤ 3*(wire k r).length := by
  have hr := rowTime_le k r
  have hc := counts_le k r
  have hl := RationalDenseReduction.row_length_le r
  have hm : max (counts k r).1 (counts k r).2 ≤ r.length := by omega
  simp only [wire_eq,List.length_cons,List.length_append,marks,List.length_replicate]
  unfold time
  omega

/-- The complete coefficient scan ends with reset control and every private
stack empty, not just the right integer on its output stack. -/
theorem run (k : ℕ) (r : PadicRegressionLanguage.Row) :
    tick^[time k r] (some (initList computer (wire k r))) =
      some (haltList computer (encodeInt (rowEntry r k))) := by
  have hi : initList computer (wire k r) = cfg .start initial (wire k r) 0 0 0 0 [] := by
    unfold initList cfg computer
    congr
    funext j; cases j <;> rfl
  have hs : tick (some (cfg .start initial (wire k r) 0 0 0 0 [])) =
      some (cfg .load initial (marks k ++ .endClause :: encodeClause r) 0 0 0 0 [.endClause]) := by
    simp [wire_eq,tick,cfg,computer,FinTM2.step,program,observe,go,initial,contents,marks,
      Function.update]
    funext j; cases j <;> rfl
  have hn : tick (some (cfg .next initial (encodeClause r) k 0 0 0 [.endClause])) =
      some (cfg (route (first r)) initial (rest r) k 0 0 0 [.endClause]) := by
    rw [clause_split]
    cases r with
    | nil =>
      simp [first,rest,route,tick,cfg,computer,FinTM2.step,program,observe,go,initial,contents]
      funext j; cases j <;> rfl
    | cons l r =>
      cases l <;> simp [first,rest,route,tick,cfg,computer,FinTM2.step,program,observe,go,
        initial,contents]
      all_goals funext j; cases j <;> rfl
  rw [hi]
  unfold time
  rw [show 1+(k+1)+1+rowTime k r+(k+1)+(max (counts k r).1 (counts k r).2+1) =
    (max (counts k r).1 (counts k r).2+1)+(k+1)+rowTime k r+1+(k+1)+1 by omega]
  rw [Function.iterate_succ_apply,hs,Function.iterate_add_apply,load_run]
  simp only [Nat.zero_add]
  rw [Function.iterate_succ_apply,hn,Function.iterate_add_apply,row_run]
  simp only [Nat.zero_add]
  rw [Function.iterate_add_apply,clear_run,cancel_run,counts_value]

def outputsInTime (k : ℕ) (r : PadicRegressionLanguage.Row) :
    TM2OutputsInTime computer (wire k r) (some (encodeInt (rowEntry r k)))
      (3*(wire k r).length) where
  steps := time k r
  steps_le_m := time_le k r
  evals_in_steps := run k r

end Machine

/-- A finite machine with a clock in the actual query/row encoded length. -/
noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime inputEncoding outputEncoding
      (fun x => rowEntry x.2 x.1) where
  tm := Machine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 3*Polynomial.X
  outputsFun x := by
    simpa [inputEncoding,outputEncoding,Equiv.refl] using! Machine.outputsInTime x.1 x.2

/-- A query used by the dense reduction has length at most `2L+2`, where `L`
is the complete original unary instance length. -/
theorem query_length (x : List PadicRegressionLanguage.Row × ℕ)
    (r : PadicRegressionLanguage.Row) (hr : r ∈ RationalDenseReduction.paddedRows x.1)
    (k : ℕ) (hk : k ≤ RationalDenseReduction.sourceLength x) :
    (wire k r).length ≤ 2*RationalDenseReduction.sourceLength x+2 := by
  have hl : (encodeClause r).length ≤ RationalDenseReduction.sourceLength x := by
    rcases RationalDenseReduction.paddedRows_member hr with hz | hmem
    · subst r
      have := RationalDenseReduction.sourceLength_pos x
      simp only [encodeClause,List.flatMap_nil,List.nil_append,List.length_singleton]
      omega
    · have := RationalDenseReduction.row_wire_le hmem
      have he := RationalDenseReduction.sourceLength_eq x.1 x.2
      change RationalDenseReduction.sourceLength x = _ at he
      omega
  simp only [wire_eq,List.length_cons,List.length_append,marks,List.length_replicate]
  omega

#print axioms Machine.run
#print axioms Machine.time_le
#print axioms computableInPolyTime
#print axioms query_length

end PhdThesisLean.RationalDenseCoefficient
