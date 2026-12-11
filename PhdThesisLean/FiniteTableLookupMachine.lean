import PhdThesisLean.FiniteObjectiveInput
import LeanNPHardness.MachineRun

/-!
Finite-machine lookup in explicit tables of canonical rational tuples. The
internal storage separates Boolean words with a third symbol. This module
charges loading, comparisons, query restoration, traversal and cleanup. Preparing
this storage from `FiniteObjectiveInput.Input.encode` remains separate.
-/
namespace PhdThesisLean.FiniteTableLookup
open Computability Turing StateTransition LeanNPHardness
open RationalWitnessEncoding CircuitBinaryCNF
set_option backward.isDefEq.respectTransparency false

abbrev Word := List Bool

def rows : List Word → List (Option Bool)
  | [] => []
  | r :: rs => r.map some ++ none :: rows rs

def encode (q : Word) (rs : List Word) : List (Option Bool) :=
  q.map some ++ none :: rows rs

inductive Stack | input | query | scratch | output
  deriving DecidableEq, Fintype
inductive Label | load | restore | scan | clear
  deriving DecidableEq, Fintype
structure State where
  found : Bool
  equal : Bool
  cell : Option (Option Bool)
  bit : Option Bool
  deriving DecidableEq, Fintype

def state (f e : Bool) : State := ⟨f,e,none,none⟩
def Alphabet : Stack → Type
  | .input => Option Bool
  | _ => Bool

def go (l : Label) : TM2.Stmt Alphabet Label State :=
  .load (fun s => state s.found s.equal) (.goto fun _ => l)

def same (a b : Option Bool) : Bool := decide (a = b)

def program : Label → TM2.Stmt Alphabet Label State
  | .load => .pop .input (fun s b => {s with cell := b}) <|
      .branch (fun s => (s.cell.getD none).isSome)
        (.push .scratch (fun s => (s.cell.getD none).getD false) (go .load))
        (go .restore)
  | .restore => .pop .scratch (fun s b => {s with bit := b}) <|
      .branch (fun s => s.bit.isSome)
        (.push .query (fun s => s.bit.getD false) (go .restore))
        (.load (fun s => state s.found true) (.goto fun _ => .scan))
  | .scan => .pop .input (fun s b => {s with cell := b}) <|
      .branch (fun s => s.cell.isSome)
        (.branch (fun s => (s.cell.getD none).isSome)
          (.pop .query (fun s b => {s with bit := b, equal := s.equal && same b (s.cell.getD none)}) <|
            .branch (fun s => s.bit.isSome)
              (.push .scratch (fun s => s.bit.getD false) (go .scan)) (go .scan))
          (.peek .query (fun s b => {s with found := s.found || (s.equal && b.isNone)})
            (go .restore)))
        (go .clear)
  | .clear => .pop .query (fun s b => {s with bit := b}) <|
      .branch (fun s => s.bit.isSome) (go .clear)
        (.push .output (fun s => s.found) (.load (fun _ => state false true) .halt))

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .load
  σ := State
  initialState := state false true
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  m := program

def contents (i : List (Option Bool)) (q s o : Word) : (k : Stack) → List (Alphabet k)
  | .input => i | .query => q | .scratch => s | .output => o

def cfg (l : Option Label) (f e : Bool) (i : List (Option Bool)) (q s o : Word) :
    computer.Cfg := ⟨l, state f e, contents i q s o⟩

abbrev Run (a b : computer.Cfg) (t : ℕ) := EvalsToInTime computer.step a (some b) t

def one {a b : computer.Cfg} (h : computer.step a = some b) : Run a b 1 :=
  { steps := 1, evals_in_steps := by simpa [Function.iterate_one] using! h, steps_le_m := le_rfl }
def seq {a b c : computer.Cfg} {m n : ℕ} (h : Run a b m) (h' : Run b c n) :
    Run a c (m+n) := by
  simpa [Nat.add_comm] using! EvalsToInTime.trans computer.step m n a b (some c) h h'
def mono {a b : computer.Cfg} {m n : ℕ} (h : Run a b m) (hm : m ≤ n) : Run a b n :=
  MachinePrimitives.evalsToInTimeMono h hm

local macro "machine_step" : tactic => `(tactic|
  (simp [computer, FinTM2.step, cfg, program, contents, Alphabet, go, state,
    Function.update, same]
   <;> first | rfl | (funext k; cases k <;> rfl)))

noncomputable def load_run (q s : Word) (i : List (Option Bool)) :
    Run (cfg (some .load) false true (q.map some ++ none :: i) [] s [])
      (cfg (some .restore) false true i [] (q.reverse ++ s) []) (q.length+1) := by
  induction q generalizing s with
  | nil => apply one; machine_step
  | cons b bs ih =>
      have h : Run (cfg (some .load) false true ((b::bs).map some ++ none :: i) [] s [])
          (cfg (some .load) false true (bs.map some ++ none :: i) [] (b::s) []) 1 :=
        one (by machine_step)
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using seq h (ih (b::s))

noncomputable def restore_run (q s o : Word) (i : List (Option Bool)) (f e : Bool) :
    Run (cfg (some .restore) f e i q s o)
      (cfg (some .scan) f true i (s.reverse ++ q) [] o) (s.length+1) := by
  induction s generalizing q with
  | nil => apply one; machine_step
  | cons b bs ih =>
      have h : Run (cfg (some .restore) f e i q (b::bs) o)
          (cfg (some .restore) f e i (b::q) bs o) 1 := one (by machine_step)
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using seq h (ih (b::q))

/-- One row is compared in full; short and long rows both fail equality. -/
noncomputable def row_run (r q s o : Word) (i : List (Option Bool)) (f e : Bool) :
    Run (cfg (some .scan) f e (r.map some ++ none :: i) q s o)
      (cfg (some .restore) (f || (e && decide (q = r)))
        (e && decide (q.take r.length = r)) i (q.drop r.length)
        ((q.take r.length).reverse ++ s) o) (r.length+1) := by
  induction r generalizing q s e with
  | nil =>
      cases q <;> apply one <;> machine_step
  | cons b bs ih =>
      cases q with
      | nil =>
          have h : Run (cfg (some .scan) f e ((b::bs).map some ++ none :: i) [] s o)
              (cfg (some .scan) f false (bs.map some ++ none :: i) [] s o) 1 :=
            one (by machine_step)
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using seq h (ih [] s false)
      | cons c cs =>
          have h : Run (cfg (some .scan) f e ((b::bs).map some ++ none :: i) (c::cs) s o)
              (cfg (some .scan) f (e && decide (c=b)) (bs.map some ++ none :: i) cs (c::s) o) 1 :=
            one (by machine_step)
          simpa [List.reverse_cons, List.append_assoc, Bool.and_assoc, Nat.add_comm,
            Nat.add_left_comm, Nat.add_assoc] using seq h (ih cs (c::s) (e && decide (c=b)))

/-- Restoring the query after each row is included in the step budget. -/
noncomputable def row_restored (r q o : Word) (i : List (Option Bool)) (f : Bool) :
    Run (cfg (some .scan) f true (r.map some ++ none :: i) q [] o)
      (cfg (some .scan) (f || decide (q=r)) true i q [] o)
      (r.length+q.length+2) := by
  have h := seq (row_run r q [] o i f true)
    (restore_run (q.drop r.length) ((q.take r.length).reverse ++ []) o i
      (f || (true && decide (q=r))) (true && decide (q.take r.length = r)))
  simp only [List.append_nil, List.reverse_reverse, List.take_append_drop,
    Bool.true_and, List.length_reverse, List.length_take] at h
  apply mono h
  omega

noncomputable def clear_run (q o : Word) (f : Bool) :
    Run (cfg (some .clear) f true [] q [] o)
      (cfg none false true [] [] [] (f::o)) (q.length+1) := by
  induction q with
  | nil => apply one; machine_step
  | cons b bs ih =>
      have h : Run (cfg (some .clear) f true [] (b::bs) [] o)
          (cfg (some .clear) f true [] bs [] o) 1 := one (by machine_step)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using seq h ih

def loopTime (q : Word) (rs : List Word) : ℕ :=
  (rs.map List.length).sum + rs.length*(q.length+2) + q.length+2

/-- Table traversal uses disjunction, so duplicate table rows do not multiply
answers. Empty rows are distinct from an empty table. -/
noncomputable def table_run (rs : List Word) (q o : Word) (f : Bool) :
    Run (cfg (some .scan) f true (rows rs) q [] o)
      (cfg none false true [] [] [] ((f || decide (q ∈ rs))::o)) (loopTime q rs) := by
  induction rs generalizing f with
  | nil =>
      have h : Run (cfg (some .scan) f true [] q [] o)
          (cfg (some .clear) f true [] q [] o) 1 := one (by machine_step)
      simpa [rows, loopTime, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
        using seq h (clear_run q o f)
  | cons r rs ih =>
      simpa [rows, loopTime, Nat.add_mul, Bool.or_assoc, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using
        seq (row_restored r q o (rows rs) f) (ih (f || decide (q=r)))

@[simp] theorem rows_length (rs : List Word) :
    (rows rs).length = (rs.map List.length).sum + rs.length := by
  induction rs <;> simp_all [rows]; omega

@[simp] theorem encode_length (q : Word) (rs : List Word) :
    (encode q rs).length = q.length+1+(rs.map List.length).sum+rs.length := by
  simp [encode]; omega

/-- Complete initial-to-halted execution, with all workspace cleared. -/
noncomputable def outputsInTime (q : Word) (rs : List Word) :
    TM2OutputsInTime computer (encode q rs) (some [decide (q ∈ rs)])
      (3*((encode q rs).length+1)^2) := by
  have hl := seq (load_run q [] (rows rs))
    (restore_run [] (q.reverse ++ []) [] (rows rs) false true)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hl
  have h := seq hl (table_run rs q [] false)
  simp only [Bool.false_or] at h
  have hi : initList computer (encode q rs) =
      cfg (some .load) false true (q.map some ++ none :: rows rs) [] [] [] := by
    unfold initList cfg encode computer
    congr; funext k; cases k <;> rfl
  have ho : haltList computer [decide (q ∈ rs)] =
      cfg none false true [] [] [] [decide (q ∈ rs)] := by
    unfold haltList cfg computer
    congr; funext k; cases k <;> rfl
  refine { steps := h.steps, evals_in_steps := ?_, steps_le_m := ?_ }
  · simpa only [Option.map_some, hi, ho] using h.evals_in_steps
  · have hs := h.steps_le_m
    let L := (encode q rs).length
    have hL := encode_length q rs
    have hq : q.length ≤ L := by dsimp [L]; omega
    have hr : rs.length ≤ L := by dsimp [L]; omega
    have ht : (rs.map List.length).sum ≤ L := by dsimp [L]; omega
    have hp := Nat.mul_le_mul hr (Nat.add_le_add_right hq 2)
    have hpos : 1 ≤ L := by dsimp [L]; omega
    dsimp [loopTime] at hs
    change h.steps ≤ 3*(L+1)^2
    have hbound : h.steps ≤ L*(L+2)+4*L+4 := by omega
    nlinarith

/-- Canonical rational tuple encodings turn word equality into exact rational
value equality, including signs, tuple lengths and reduced denominators. -/
theorem tuple_membership (q : List ℚ) (rs : List (List ℚ)) :
    decide (encodeRats q ∈ rs.map encodeRats) = decide (q ∈ rs) := by
  simp only [List.mem_map, encodeRats_injective.eq_iff]
  simp

/-- The emitted bit is exactly the supplied finite predicate value. -/
noncomputable def predicateOutputsInTime {n : ℕ} (p : FiniteObjectiveInput.Predicate n)
    (x : Fin n → ℚ) :
    let w := encode (encodeRats (p.coordinates.map x)) (p.trueRows.map encodeRats)
    TM2OutputsInTime computer w (some [p.toCost.value x]) (3*(w.length+1)^2) := by
  have h := outputsInTime (encodeRats (p.coordinates.map x)) (p.trueRows.map encodeRats)
  rw [tuple_membership] at h
  exact h

/-- Storage size is linear in the original finite-table data and the supplied
query. This bound does not assert a machine for constructing that storage. -/
theorem predicate_storage_le {n : ℕ} (p : FiniteObjectiveInput.Predicate n) (q : List ℚ) :
    (encode (encodeRats q) (p.trueRows.map encodeRats)).length ≤
      (encodeRats q).length+1+2*p.encode.length := by
  have hc := FiniteObjectiveInput.list_count_le encodeRats p.trueRows (by
    intro r _; rw [encodeRats_length]; omega)
  rw [FiniteObjectiveInput.list_length] at hc
  rw [encode_length]
  simp only [List.length_map, List.map_map, Function.comp_def]
  have hp : (encodeList encodeRats p.trueRows).length ≤ p.encode.length := by
    simp only [FiniteObjectiveInput.Predicate.encode, List.length_append]; omega
  rw [FiniteObjectiveInput.list_length] at hp
  omega

/-- Lookup time measured in the canonical query and original predicate bit
lengths. The initial configuration still uses the internal delimited storage;
this is not the missing input-preparation machine. -/
noncomputable def predicateBitBound {n : ℕ} (p : FiniteObjectiveInput.Predicate n)
    (x : Fin n → ℚ) :
    TM2OutputsInTime computer
      (encode (encodeRats (p.coordinates.map x)) (p.trueRows.map encodeRats))
      (some [p.toCost.value x])
      (12*((encodeRats (p.coordinates.map x)).length+p.encode.length+2)^2) := by
  have h := predicateOutputsInTime p x
  have hs := predicate_storage_le p (p.coordinates.map x)
  refine { toEvalsTo := h.toEvalsTo, steps_le_m := h.steps_le_m.trans ?_ }
  have hm := Nat.mul_self_le_mul_self (show
    (encode (encodeRats (p.coordinates.map x)) (p.trueRows.map encodeRats)).length+1 ≤
    2*((encodeRats (p.coordinates.map x)).length+p.encode.length+2) by omega)
  nlinarith

#print axioms outputsInTime
#print axioms predicateOutputsInTime
#print axioms predicate_storage_le
#print axioms predicateBitBound
end PhdThesisLean.FiniteTableLookup
