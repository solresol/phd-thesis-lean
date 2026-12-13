import PhdThesisLean.FiniteCoordinateMachine
import PhdThesisLean.FiniteTableLookupMachine

/-!
Repeated coordinate selection from one stored assignment. The finite machine
restores the scanned prefix after every query and preserves coordinate order and
multiplicity. Its source is delimited assignment fields and unary coordinates;
preparation from the binary objective input is a separate obligation.
-/
namespace PhdThesisLean.FiniteTuple
open Computability Turing StateTransition LeanNPHardness
set_option backward.isDefEq.respectTransparency false

abbrev Wire := Option Bool
abbrev Source := Sum Wire Bool
abbrev Word := List Bool
def field (w : Word) : List Wire := w.map some ++ [none]
def fields (ws : List Word) : List Wire := ws.flatMap field
@[simp] theorem fields_cons (w : Word) (ws : List Word) : fields (w::ws) = field w ++ fields ws := rfl
@[simp] theorem fields_append (xs ys : List Word) : fields (xs++ys) = fields xs ++ fields ys := by
  simp only [fields,List.flatMap_append]
def index (i : ℕ) : List Bool := List.replicate i true ++ [false]
def indices (is : List ℕ) : List Bool := is.flatMap index
def input (ws : List Word) (is : List ℕ) : List Source :=
  (fields ws).map Sum.inl ++ (indices is).map Sum.inr

inductive Stack | input | certificate | saved | accumulated | output deriving DecidableEq, Fintype
inductive Label | load | restore | next | consume (emit : Bool) | clear | finish
  deriving DecidableEq, Fintype
structure State where
  source : Option Source := none
  wire : Option Wire := none
  deriving DecidableEq, Fintype

def initial : State := ⟨none, none⟩
def Alphabet : Stack → Type
  | .input => Source | _ => Wire
def reset (next : TM2.Stmt Alphabet Label State) : TM2.Stmt Alphabet Label State :=
  .load (fun _ => initial) next
def program : Label → TM2.Stmt Alphabet Label State
  | .load => .peek .input (fun s b => {s with source := b}) <|
      .branch (fun s => s.source.any Sum.isLeft)
        (.pop .input (fun s _ => s) <|
          .push .saved (fun s => (s.source.getD (.inl none)).elim id (fun _ => none)) <|
          reset <| .goto fun _ => .load)
        (reset <| .goto fun _ => .restore)
  | .restore => .pop .saved (fun s b => {s with wire := b}) <|
      .branch (fun s => s.wire.isSome)
        (.push .certificate (fun s => s.wire.getD none) <| reset <| .goto fun _ => .restore)
        (reset <| .goto fun _ => .next)
  | .next => .pop .input (fun s b => {s with source := b}) <|
      .branch (fun s => s.source.isSome)
        (.branch (fun s => (s.source.getD (.inr false)).elim (fun _ => false) id)
          (reset <| .goto fun _ => .consume false)
          (reset <| .goto fun _ => .consume true))
        (reset <| .goto fun _ => .clear)
  | .consume emit => .pop .certificate (fun s b => {s with wire := b}) <|
      .push .saved (fun s => s.wire.getD none) <|
      (if emit then .push .accumulated (fun s => s.wire.getD none) else id) <|
      .branch (fun s => (s.wire.getD none).isSome)
        (reset <| .goto fun _ => .consume emit)
        (reset <| .goto fun _ => if emit then .restore else .next)
  | .clear => .pop .certificate (fun s b => {s with wire := b}) <|
      .branch (fun s => s.wire.isSome) (reset <| .goto fun _ => .clear)
        (reset <| .goto fun _ => .finish)
  | .finish => .pop .accumulated (fun s b => {s with wire := b}) <|
      .branch (fun s => s.wire.isSome)
        (.push .output (fun s => s.wire.getD none) <| reset <| .goto fun _ => .finish)
        (reset .halt)

-- Normalize observations at entry; the next phase retains only its finite label.
def normalized (l : Label) : TM2.Stmt Alphabet Label State := reset (program l)
def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .load
  σ := State
  initialState := initial
  Γk₀Fin := inferInstanceAs (Fintype Source)
  m := normalized

def contents (i : List Source) (cert saved acc out : List Wire) : (k : Stack) → List (Alphabet k)
  | .input => i | .certificate => cert | .saved => saved | .accumulated => acc | .output => out
def cfg (label : Option Label) (i : List Source) (cert saved acc out : List Wire) : computer.Cfg :=
  ⟨label, initial, contents i cert saved acc out⟩
abbrev Run (a b : computer.Cfg) (t : ℕ) := EvalsToInTime computer.step a (some b) t
def one {a b : computer.Cfg} (h : computer.step a = some b) : Run a b 1 :=
  { steps := 1, evals_in_steps := by simpa [Function.iterate_one] using! h, steps_le_m := le_rfl }
def seq {a b c : computer.Cfg} {m n : ℕ} (h : Run a b m) (h' : Run b c n) : Run a c (m+n) := by
  simpa [Nat.add_comm] using! EvalsToInTime.trans computer.step m n a b (some c) h h'
local macro "machine_step" : tactic => `(tactic|
  (simp [computer, FinTM2.step, cfg, normalized, program, contents, Alphabet, initial, reset,
    Function.update]
   <;> first | rfl | (funext k; cases k <;> rfl)))

def load_run (cert saved : List Wire) (tail : List Bool) :
    Run (cfg (some .load) (cert.map Sum.inl ++ tail.map Sum.inr) [] saved [] [])
      (cfg (some .restore) (tail.map Sum.inr) [] (cert.reverse ++ saved) [] [])
      (cert.length+1) := by
  induction cert generalizing saved with
  | nil => apply one; cases tail <;> machine_step
  | cons b cert ih =>
      have h : Run (cfg (some .load) ((b::cert).map Sum.inl ++ tail.map Sum.inr) [] saved [] [])
          (cfg (some .load) (cert.map Sum.inl ++ tail.map Sum.inr) [] (b::saved) [] []) 1 :=
        one (by machine_step)
      simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using seq h (ih (b::saved))

def restore_run (saved cert : List Wire) (tail : List Source) (acc : List Wire) :
    Run (cfg (some .restore) tail cert saved acc [])
      (cfg (some .next) tail (saved.reverse ++ cert) [] acc []) (saved.length+1) := by
  induction saved generalizing cert with
  | nil => apply one; machine_step
  | cons b saved ih =>
      have h : Run (cfg (some .restore) tail cert (b::saved) acc [])
          (cfg (some .restore) tail (b::cert) saved acc []) 1 := one (by machine_step)
      simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using seq h (ih (b::cert))

/-- Consume exactly one field; the original field is retained for restoration. -/
def consume_run (emit : Bool) (w : Word) (rest saved acc : List Wire) (tail : List Source) :
    Run (cfg (some (.consume emit)) tail (field w ++ rest) saved acc [])
      (cfg (some (if emit then .restore else .next)) tail rest
        ((field w).reverse ++ saved) (if emit then (field w).reverse ++ acc else acc) [])
      ((field w).length) := by
  induction w generalizing saved acc with
  | nil => apply one; cases emit <;> simp only [field] <;> machine_step
  | cons b w ih =>
      have h : Run (cfg (some (.consume emit)) tail (field (b::w) ++ rest) saved acc [])
          (cfg (some (.consume emit)) tail (field w ++ rest) (some b::saved)
            (if emit then some b::acc else acc) []) 1 := by
        apply one; cases emit <;> simp only [field] <;> machine_step
      have hh := seq h (ih (some b::saved) (if emit then some b::acc else acc))
      cases emit <;> simpa [field,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using hh

/-- Each unary tick skips one full field, retaining its bits. -/
def skip_run (pre : List Word) (rest saved acc : List Wire) (tail : List Source) :
    Run (cfg (some .next) ((List.replicate pre.length true).map Sum.inr ++ tail)
        (fields pre ++ rest) saved acc [])
      (cfg (some .next) tail rest ((fields pre).reverse ++ saved) acc [])
      (pre.length + (fields pre).length) := by
  induction pre generalizing saved with
  | nil => exact { steps := 0, steps_le_m := by simp [fields], evals_in_steps := by simp [fields] }
  | cons w pre ih =>
      have hn : Run (cfg (some .next)
          ((List.replicate (w::pre).length true).map Sum.inr ++ tail)
          (fields (w::pre) ++ rest) saved acc [])
          (cfg (some (.consume false))
            ((List.replicate pre.length true).map Sum.inr ++ tail)
            (field w ++ (fields pre ++ rest)) saved acc []) 1 := by
        apply one
        simp only [fields,List.flatMap_cons,List.length_cons,List.replicate_succ,
          List.map_cons,List.cons_append,List.append_assoc]
        machine_step
      have h := seq hn (seq (consume_run false w (fields pre ++ rest) saved acc _)
        (ih ((field w).reverse ++ saved)))
      simpa [fields,List.reverse_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using h

/-- One complete query restores the assignment before the next query starts. -/
def cycle (pre : List Word) (v : Word) (post : List Word) (tail : List Source) (acc : List Wire) :
    Run (cfg (some .next) ((index pre.length).map Sum.inr ++ tail)
        (fields (pre ++ v::post)) [] acc [])
      (cfg (some .next) tail (fields (pre ++ v::post)) [] ((field v).reverse ++ acc) [])
      (pre.length + 2*((fields pre).length+(field v).length)+2) := by
  have hn : Run (cfg (some .next) (.inr false::tail) (field v ++ fields post)
      (fields pre).reverse acc [])
      (cfg (some (.consume true)) tail (field v ++ fields post) (fields pre).reverse acc []) 1 :=
    one (by machine_step)
  have hs := skip_run pre (field v ++ fields post) [] acc (.inr false::tail)
  simp only [List.append_nil] at hs
  have h := seq hs
    (seq hn (seq (consume_run true v (fields post) (fields pre).reverse acc tail)
      (restore_run ((field v).reverse ++ (fields pre).reverse) (fields post) tail
        ((field v).reverse ++ acc))))
  convert h using 1
  · simp [index,fields,List.flatMap_append,List.map_append,List.append_assoc]
  · simp [fields,List.flatMap_append,List.reverse_append,List.append_assoc]
  · simp only [List.length_append,List.length_reverse]
    omega


def clear_run (cert : List Wire) (acc : List Wire) :
    Run (cfg (some .clear) [] cert [] acc [])
      (cfg (some .finish) [] [] [] acc []) (cert.length + 1) := by
  induction cert with
  | nil => exact one (by machine_step)
  | cons b cert ih =>
      have h : Run (cfg (some .clear) [] (b :: cert) [] acc [])
          (cfg (some .clear) [] cert [] acc []) 1 := one (by machine_step)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using seq h ih

def finish_run (acc out : List Wire) :
    Run (cfg (some .finish) [] [] [] acc out)
      (cfg none [] [] [] [] (acc.reverse ++ out)) (acc.length + 1) := by
  induction acc generalizing out with
  | nil => exact one (by machine_step)
  | cons b acc ih =>
      have h : Run (cfg (some .finish) [] [] [] (b :: acc) out)
          (cfg (some .finish) [] [] [] acc (b :: out)) 1 := one (by machine_step)
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using seq h (ih (b :: out))

/-- The final certificate is cleared, along with every temporary stack. -/
def exit_run (cert : List Wire) (acc : List Wire) :
    Run (cfg (some .next) [] cert [] acc [])
      (cfg none [] [] [] [] acc.reverse) (cert.length + acc.length + 3) := by
  have hn : Run (cfg (some .next) [] cert [] acc [])
      (cfg (some .clear) [] cert [] acc []) 1 := one (by machine_step)
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    seq hn (seq (clear_run cert acc) (finish_run acc []))


/-- An index split used only in the semantic proof, not in machine control. -/
theorem split_at (ws : List Word) (i : Fin ws.length) :
    ws = ws.take i.val ++ ws[i.val] :: ws.drop (i.val+1) := by
  rw [← List.drop_eq_getElem_cons i.isLt, List.take_append_drop]

def selected (ws : List Word) (is : List (Fin ws.length)) : List Word :=
  is.map fun i => ws[i.val]

/-- Complete repeated traversal. The assignment is stored once. -/
def queries_run (ws : List Word) (is : List (Fin ws.length)) (acc : List Wire) :
    Run (cfg (some .next) ((indices (is.map Fin.val)).map Sum.inr) (fields ws) [] acc [])
      (cfg none [] [] [] [] (acc.reverse ++ fields (selected ws is)))
      ((indices (is.map Fin.val)).length + is.length*(3*(fields ws).length+2) +
        (fields ws).length + acc.length + 3) := by
  induction is generalizing acc with
  | nil => simpa [indices,selected,fields] using exit_run (fields ws) acc
  | cons i is ih =>
      let pre := ws.take i.val
      let v := ws[i.val]
      let post := ws.drop (i.val+1)
      have hs : ws = pre ++ v::post := split_at ws i
      have hl : pre.length = i.val := List.length_take_of_le (Nat.le_of_lt i.isLt)
      have hc := cycle pre v post ((indices (is.map Fin.val)).map Sum.inr) acc
      rw [← hs,hl] at hc
      have hr := seq hc (ih ((field v).reverse ++ acc))
      have hlen : (fields pre).length+(field v).length ≤ (fields ws).length := by
        rw [hs]; simp only [fields_append,fields_cons,List.length_append]; omega
      have hf : (field v).length ≤ (fields ws).length := by omega
      apply MachinePrimitives.evalsToInTimeMono (by
        simpa only [indices,selected,List.map_cons,List.flatMap_cons,List.map_append,
          fields_cons,List.reverse_append,List.reverse_reverse,List.append_assoc] using hr)
      change i.val + 2*((fields pre).length+(field v).length)+2 +
        ((indices (is.map Fin.val)).length + is.length*(3*(fields ws).length+2)+
          (fields ws).length+((field v).reverse++acc).length+3) ≤ _
      simp only [indices,List.map_cons,List.flatMap_cons,List.length_append,index,
        List.length_replicate,List.length_cons,List.length_nil,List.length_reverse] at *
      nlinarith

@[simp] theorem indices_length (is : List ℕ) :
    (indices is).length = is.sum + is.length := by
  induction is <;> simp_all [indices,index]; omega

/-- Every loop iteration and final reversal is charged in the full storage size. -/
noncomputable def outputsInTime (ws : List Word) (is : List (Fin ws.length)) :
    TM2OutputsInTime computer (input ws (is.map Fin.val))
      (some (fields (selected ws is)))
      (3*(input ws (is.map Fin.val)).length^2+8*(input ws (is.map Fin.val)).length+5) := by
  have hl := load_run (fields ws) [] (indices (is.map Fin.val))
  have hr := restore_run (fields ws).reverse [] ((indices (is.map Fin.val)).map Sum.inr) []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at hl hr
  have h := seq hl (seq hr (queries_run ws is []))
  have hi : initList computer (input ws (is.map Fin.val)) =
      cfg (some .load) (input ws (is.map Fin.val)) [] [] [] [] := by
    unfold initList cfg; congr; funext k; cases k <;> rfl
  have ho : haltList computer (fields (selected ws is)) =
      cfg none [] [] [] [] (fields (selected ws is)) := by
    unfold haltList cfg; congr; funext k; cases k <;> rfl
  refine { steps := h.steps, evals_in_steps := ?_, steps_le_m := h.steps_le_m.trans ?_ }
  · simp only [Option.map_some]
    rw [hi,ho]
    simpa only [input,List.reverse_nil,List.nil_append,List.append_nil] using! h.evals_in_steps
  · have hk : is.length ≤ (indices (is.map Fin.val)).length := by simp
    have hm := Nat.mul_le_mul_right (3*(fields ws).length+2) hk
    simp only [input,List.length_append,List.length_map,List.length_nil]
    nlinarith

theorem fields_length (ws : List Word) :
    (fields ws).length = (ws.map List.length).sum + ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [fields_cons,List.length_append,field,List.length_append,List.length_map,
        List.length_nil,List.map_cons,List.sum_cons,List.length_cons,ih]
      omega

/-- Source construction is a size bound only; it does not claim a parser. -/
theorem source_length_le (xs : List ℚ) (is : List (Fin xs.length)) :
    (input (xs.map RationalWitnessEncoding.encodeRat) (is.map Fin.val)).length ≤
      2*(RationalWitnessEncoding.encodeRats xs).length +
        is.length*((RationalWitnessEncoding.encodeRats xs).length+1) := by
  have hc := RationalWitnessEncoding.count_le_encodeRats xs
  have hfields : (fields (xs.map RationalWitnessEncoding.encodeRat)).length ≤
      2*(RationalWitnessEncoding.encodeRats xs).length := by
    have he : (fields (xs.map RationalWitnessEncoding.encodeRat)).length =
        (xs.flatMap RationalWitnessEncoding.encodeRat).length+xs.length := by
      simp [fields_length,List.length_flatMap,List.map_map,Function.comp_def]
    rw [he]
    simp only [RationalWitnessEncoding.encodeRats,List.length_append] at hc ⊢
    omega
  have hs : (is.map Fin.val).sum ≤ is.length*xs.length := by
    induction is with
    | nil => simp
    | cons i is ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; have := i.isLt; nlinarith
  simp only [input,List.length_append,List.length_map,indices_length]
  nlinarith [Nat.mul_le_mul_left is.length hc]

/-- Original rational values and repeated coordinates are retained exactly. -/
noncomputable def rationalOutputsInTime (xs : List ℚ) (is : List (Fin xs.length)) :
    let ws := xs.map RationalWitnessEncoding.encodeRat
    let src := input ws (is.map Fin.val)
    TM2OutputsInTime computer src
      (some (fields ((is.map fun i => xs[i.val]).map RationalWitnessEncoding.encodeRat)))
      (3*src.length^2+8*src.length+5) := by
  let js : List (Fin (xs.map RationalWitnessEncoding.encodeRat).length) :=
    is.map fun i => ⟨i.val,by simp [i.isLt]⟩
  have h := outputsInTime (xs.map RationalWitnessEncoding.encodeRat) js
  simpa [js,selected,List.map_map,Function.comp_def] using! h

/-- Time on the prepared source bounded by the original binary assignment and
coordinate-list sizes. Preparation itself is not included in this statement. -/
noncomputable def binarySizeBound (xs : List ℚ) (is : List (Fin xs.length)) :
    let S := (RationalWitnessEncoding.encodeRats xs).length +
      (BinaryNatLists.encodeNatList (is.map Fin.val)).length
    TM2OutputsInTime computer
      (input (xs.map RationalWitnessEncoding.encodeRat) (is.map Fin.val))
      (some (fields ((is.map fun i => xs[i.val]).map RationalWitnessEncoding.encodeRat)))
      (3*(S^2+3*S)^2+8*(S^2+3*S)+5) := by
  dsimp only
  have h := rationalOutputsInTime xs is
  have hs := source_length_le xs is
  have hk := BinaryNatLists.length_le_listWireSize (is.map Fin.val)
  rw [← BinaryNatLists.encodeNatList_length] at hk
  simp only [List.length_map] at hk
  let S := (RationalWitnessEncoding.encodeRats xs).length +
    (BinaryNatLists.encodeNatList (is.map Fin.val)).length
  have hx : (RationalWitnessEncoding.encodeRats xs).length ≤ S := by dsimp [S]; omega
  have hi : is.length ≤ S := by dsimp [S]; omega
  have hm := Nat.mul_le_mul hi (Nat.add_le_add_right hx 1)
  have hb : (input (xs.map RationalWitnessEncoding.encodeRat) (is.map Fin.val)).length ≤ S^2+3*S := by
    nlinarith
  refine { toEvalsTo := h.toEvalsTo, steps_le_m := h.steps_le_m.trans ?_ }
  have hp := Nat.mul_self_le_mul_self hb
  change _ ≤ 3*(S^2+3*S)^2+8*(S^2+3*S)+5
  nlinarith

#print axioms outputsInTime
#print axioms rationalOutputsInTime
#print axioms source_length_le
end PhdThesisLean.FiniteTuple
