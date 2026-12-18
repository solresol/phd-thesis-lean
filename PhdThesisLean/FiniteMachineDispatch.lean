import PhdThesisLean.FiniteArityHeader

/-! Finite dispatch executes a selected member of a fixed family of machines.
The selector is an input symbol; the family is part of the finite program.
Loading, execution, output transfer and reset are charged explicitly. -/
namespace PhdThesisLean.FiniteMachineDispatch
open Computability Turing StateTransition LeanNPHardness
open LeanNPHardness.MachineComposition
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Inhabited ι]
variable (body : ι → TM2ComputableAux Bool Bool)
local instance (i : ι) : Fintype (body i).tm.K := (body i).tm.kFin
local instance (i : ι) : DecidableEq (body i).tm.K := (body i).tm.kDecidableEq
local instance (i : ι) : Fintype (body i).tm.Λ := (body i).tm.ΛFin
local instance (i : ι) : Fintype (body i).tm.σ := (body i).tm.σFin
inductive External | input | saved | output deriving Fintype, DecidableEq
abbrev Wire := Sum ι Bool
abbrev Stack := (Σ i, (body i).tm.K) ⊕ External
abbrev Alphabet : Stack body → Type
  | .inl ⟨i,k⟩ => (body i).tm.Γ k
  | .inr .input => Wire (ι := ι)
  | .inr .saved | .inr .output => Bool
inductive Control (ι : Type) | choose | scan (i : ι) | fill (i : ι) | collect (i : ι) | finish
  deriving Fintype, DecidableEq
abbrev Label := (Σ i, (body i).tm.Λ) ⊕ Control ι
abbrev State := (∀ i, (body i).tm.σ) × Option (Wire (ι := ι)) × Option Bool
def initial : State body := (fun i => (body i).tm.initialState,none,none)
def go (l : Label body) : TM2.Stmt (Alphabet body) (Label body) (State body) :=
  .load (fun _ => initial body) (.goto fun _ => l)
def lift (i : ι) : TM2.Stmt (body i).tm.Γ (body i).tm.Λ (body i).tm.σ →
    TM2.Stmt (Alphabet body) (Label body) (State body)
  | .push k f s => .push (.inl ⟨i,k⟩) (fun v => f (v.1 i)) (lift i s)
  | .peek k f s => .peek (.inl ⟨i,k⟩) (fun v b => (Function.update v.1 i (f (v.1 i) b),v.2)) (lift i s)
  | .pop k f s => .pop (.inl ⟨i,k⟩) (fun v b => (Function.update v.1 i (f (v.1 i) b),v.2)) (lift i s)
  | .load f s => .load (fun v => (Function.update v.1 i (f (v.1 i)),v.2)) (lift i s)
  | .branch f s t => .branch (fun v => f (v.1 i)) (lift i s) (lift i t)
  | .goto f => .goto (fun v => .inl ⟨i,f (v.1 i)⟩)
  | .halt => go body (.inr (.collect i))
def program : Label body → TM2.Stmt (Alphabet body) (Label body) (State body)
  | .inl ⟨i,l⟩ => lift body i ((body i).tm.m l)
  | .inr .choose => .pop (.inr .input) (fun v b => (v.1,b,v.2.2))
      (.goto fun v => .inr (.scan (((v.2.1.getD (.inl default)).getLeft?).getD default)))
  | .inr (.scan i) => .pop (.inr .input) (fun v b => (v.1,b,v.2.2)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (.inr .saved) (fun v => ((v.2.1.getD (.inr false)).getRight?).getD false)
          (go body (.inr (.scan i)))) (go body (.inr (.fill i)))
  | .inr (.fill i) => .pop (.inr .saved) (fun v b => (v.1,v.2.1,b)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (.inl ⟨i,(body i).tm.k₀⟩) (fun v => (body i).inputAlphabet.symm (v.2.2.getD false))
          (go body (.inr (.fill i)))) (go body (.inl ⟨i,(body i).tm.main⟩))
  | .inr (.collect i) => .pop (.inl ⟨i,(body i).tm.k₁⟩)
      (fun v b => (v.1,v.2.1,b.map (body i).outputAlphabet)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (.inr .saved) (fun v => v.2.2.getD false) (go body (.inr (.collect i))))
        (go body (.inr .finish))
  | .inr .finish => .pop (.inr .saved) (fun v b => (v.1,v.2.1,b)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (.inr .output) (fun v => v.2.2.getD false) (go body (.inr .finish)))
        (.load (fun _ => initial body) .halt)
def computer : FinTM2 where
  K := Stack body
  k₀ := .inr .input
  k₁ := .inr .output
  Γ := Alphabet body
  Λ := Label body
  main := .inr .choose
  σ := State body
  initialState := initial body
  Γk₀Fin := inferInstance
  m := program body

def contents (bs : List (Wire (ι := ι))) (saved out : List Bool)
    (cs : (k : Σ i, (body i).tm.K) → List ((body k.1).tm.Γ k.2)) :
    (k : Stack body) → List (Alphabet body k)
  | .inl k => cs k
  | .inr .input => bs | .inr .saved => saved | .inr .output => out
def cfg (l : Option (Label body)) (s : State body) (bs : List (Wire (ι := ι)))
    (saved out : List Bool) (cs : (k : Σ i, (body i).tm.K) → List ((body k.1).tm.Γ k.2)) :
    (computer body).Cfg := ⟨l,s,contents body bs saved out cs⟩
def empty : (k : Σ i, (body i).tm.K) → List ((body k.1).tm.Γ k.2) := fun _ => []
def embedStacks (i : ι) (cs : (k : (body i).tm.K) → List ((body i).tm.Γ k)) :
    (k : Σ i, (body i).tm.K) → List ((body k.1).tm.Γ k.2) :=
  fun ⟨j,k⟩ => if h : j = i then by subst j; exact cs k else []
def embed (i : ι) (c : (body i).tm.Cfg) : (computer body).Cfg :=
  cfg body (some (c.l.elim (.inr (.collect i)) (fun l => .inl ⟨i,l⟩)))
    (if c.l.isSome then (Function.update (initial body).1 i c.var,none,none) else initial body)
    [] [] [] (embedStacks body i c.stk)

omit [Fintype ι] [Inhabited ι] in
theorem stacks_update (i : ι) (cs : (k : (body i).tm.K) → List ((body i).tm.Γ k))
    (k : (body i).tm.K) (v : List ((body i).tm.Γ k)) :
    contents body [] [] [] (embedStacks body i (Function.update cs k v)) =
    Function.update (contents body [] [] [] (embedStacks body i cs)) (.inl ⟨i,k⟩) v := by
  funext j
  cases j with
  | inr j => cases j <;> simp [contents]
  | inl j =>
    rcases j with ⟨j,l⟩
    by_cases h : j = i
    · subst j
      by_cases h : l = k
      · subst l; simp [contents,embedStacks]
      · simp [contents,embedStacks,Function.update,h]
    · simp [contents,embedStacks,Function.update,h]

theorem lift_stepAux (i : ι) (s : TM2.Stmt (body i).tm.Γ (body i).tm.Λ (body i).tm.σ)
    (v : (body i).tm.σ) (cs : (k : (body i).tm.K) → List ((body i).tm.Γ k)) :
    TM2.stepAux (lift body i s) (Function.update (initial body).1 i v,none,none)
      (contents body [] [] [] (embedStacks body i cs)) =
      embed body i (TM2.stepAux s v cs) := by
  induction s generalizing v cs with
  | push k f s ih =>
    simp only [lift,TM2.stepAux,Function.update_self]; rw [← stacks_update]; simpa only [contents,embedStacks,dite_true] using ih _ _
  | peek k f s ih => simpa [lift,TM2.stepAux,contents,embedStacks] using ih (f v (cs k).head?) cs
  | pop k f s ih =>
    simp only [lift,TM2.stepAux,contents,embedStacks,Function.update_self,Function.update_idem]
    rw [← stacks_update]; exact ih _ _
  | load f s ih => simpa [lift,TM2.stepAux] using ih (f v) cs
  | branch f s t ih it => cases h : f v <;> simp [lift,TM2.stepAux,h,ih,it]
  | goto f => simp [lift,TM2.stepAux,embed,cfg]
  | halt => rfl

theorem body_step (i : ι) (c : (body i).tm.Cfg) (h : c.l ≠ none) :
    (computer body).step (embed body i c) = ((body i).tm.step c).map (embed body i) := by
  rcases c with ⟨l,v,cs⟩
  cases l with
  | none => simp at h
  | some l =>
    simp only [computer,FinTM2.step,embed,cfg,program,Option.elim_some,
      Option.isSome_some,↓reduceIte,TM2.step,Option.map_some]
    congr 1
    exact lift_stepAux body i ((body i).tm.m l) v cs

theorem body_iterate (i : ι) (n : ℕ) (s t : (body i).tm.Cfg)
    (h : (fun c => c.bind (body i).tm.step)^[n] (some s) = some t) :
    (fun c => c.bind (computer body).step)^[n] (some (embed body i s)) = some (embed body i t) := by
  induction n generalizing s with
  | zero => simpa using congrArg (Option.map (embed body i)) h
  | succ n ih =>
    have hn : (fun c => c.bind (body i).tm.step)^[n] none = none := Function.iterate_fixed rfl n
    rw [Function.iterate_succ_apply] at h ⊢
    change (fun c => c.bind (body i).tm.step)^[n] ((body i).tm.step s) = some t at h
    change (fun c => c.bind (computer body).step)^[n] ((computer body).step (embed body i s)) = _
    have hl : s.l ≠ none := by
      intro hl
      have hs : (body i).tm.step s = none := by cases s; simp_all [FinTM2.step,TM2.step]
      rw [hs,hn] at h; contradiction
    rw [body_step body i s hl]
    cases hs : (body i).tm.step s with
    | none => rw [hs,hn] at h; contradiction
    | some mid => simp only [Option.map_some]; exact ih mid (by rw [hs] at h; exact h)

def single (i : ι) (k : (body i).tm.K) (bs : List ((body i).tm.Γ k)) :=
  Function.update (empty body) ⟨i,k⟩ bs

theorem scan_run (i : ι) (bs saved : List Bool) (obs : Option (Wire (ι := ι))) :
    (fun c => c.bind (computer body).step)^[bs.length+1]
      (some (cfg body (some (.inr (.scan i))) ((initial body).1,obs,none)
        (bs.map Sum.inr) saved [] (empty body))) =
    some (cfg body (some (.inr (.fill i))) (initial body) []
      (bs.reverse++saved) [] (empty body)) := by
  induction bs generalizing saved obs with
  | nil =>
    simp [computer,FinTM2.step,cfg,program,contents,go,initial,Function.update]
  | cons b bs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hs : (computer body).step
        (cfg body (some (.inr (.scan i))) ((initial body).1,obs,none)
          ((b::bs).map Sum.inr) saved [] (empty body)) =
        some (cfg body (some (.inr (.scan i))) (initial body)
          (bs.map Sum.inr) (b::saved) [] (empty body)) := by
      simp [computer,FinTM2.step,cfg,program,contents,go,initial,Function.update]
      funext k; cases k with
      | inl k => rfl
      | inr k => cases k <;> rfl
    rw [Option.bind_some,hs]
    simpa [initial,List.reverse_cons,List.append_assoc] using ih (b::saved) none

theorem fill_run (i : ι) (saved : List Bool) (bs : List ((body i).tm.Γ (body i).tm.k₀)) :
    (fun c => c.bind (computer body).step)^[saved.length+1]
      (some (cfg body (some (.inr (.fill i))) (initial body) [] saved []
        (single body i (body i).tm.k₀ bs))) =
    some (cfg body (some (.inl ⟨i,(body i).tm.main⟩)) (initial body) [] [] []
      (single body i (body i).tm.k₀
        (saved.reverse.map (body i).inputAlphabet.symm ++ bs))) := by
  induction saved generalizing bs with
  | nil => simp [computer,FinTM2.step,cfg,program,contents,go,initial,Function.update]
  | cons b saved ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hs : (computer body).step
        (cfg body (some (.inr (.fill i))) (initial body) [] (b::saved) []
          (single body i (body i).tm.k₀ bs)) =
        some (cfg body (some (.inr (.fill i))) (initial body) [] saved []
          (single body i (body i).tm.k₀ ((body i).inputAlphabet.symm b::bs))) := by
      simp [computer,FinTM2.step,cfg,program,contents,go,initial,single,Function.update]
      funext k; cases k with
      | inl k =>
        by_cases h : k = ⟨i,(body i).tm.k₀⟩
        · subst k; simp [contents]
        · simp [contents,Function.update,h]
      | inr k => cases k <;> rfl
    rw [Option.bind_some,hs,ih]
    simp [List.reverse_cons,List.map_append,List.append_assoc]

theorem collect_run (i : ι) (bs : List ((body i).tm.Γ (body i).tm.k₁)) (saved : List Bool) :
    (fun c => c.bind (computer body).step)^[bs.length+1]
      (some (cfg body (some (.inr (.collect i))) (initial body) [] saved []
        (single body i (body i).tm.k₁ bs))) =
    some (cfg body (some (.inr .finish)) (initial body) []
      ((bs.map (body i).outputAlphabet).reverse++saved) [] (empty body)) := by
  induction bs generalizing saved with
  | nil =>
    simp [computer,FinTM2.step,cfg,program,contents,go,initial,single,Function.update]
    funext k; cases k with
    | inl k =>
      by_cases h : k = ⟨i,(body i).tm.k₁⟩
      · subst k; simp [contents,empty]
      · simp [contents,empty,Function.update,h]
    | inr k => cases k <;> rfl
  | cons b bs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hs : (computer body).step
        (cfg body (some (.inr (.collect i))) (initial body) [] saved []
          (single body i (body i).tm.k₁ (b::bs))) =
        some (cfg body (some (.inr (.collect i))) (initial body) []
          ((body i).outputAlphabet b::saved) [] (single body i (body i).tm.k₁ bs)) := by
      simp [computer,FinTM2.step,cfg,program,contents,go,initial,single,Function.update]
      funext k; cases k with
      | inl k =>
        by_cases h : k = ⟨i,(body i).tm.k₁⟩
        · subst k; simp [contents]
        · simp [contents,Function.update,h]
      | inr k => cases k <;> rfl
    rw [Option.bind_some,hs,ih]
    simp [List.reverse_cons,List.append_assoc]

theorem finish_run (saved out : List Bool) :
    (fun c => c.bind (computer body).step)^[saved.length+1]
      (some (cfg body (some (.inr .finish)) (initial body) [] saved out (empty body))) =
    some (haltList (computer body) (saved.reverse++out)) := by
  induction saved generalizing out with
  | nil =>
    simp [computer,FinTM2.step,cfg,program,contents,initial,haltList,Function.update]
    funext k; cases k with
    | inl k => rfl
    | inr k => cases k <;> rfl
  | cons b bs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hs : (computer body).step
        (cfg body (some (.inr .finish)) (initial body) [] (b::bs) out (empty body)) =
        some (cfg body (some (.inr .finish)) (initial body) [] bs (b::out) (empty body)) := by
      simp [computer,FinTM2.step,cfg,program,contents,go,initial,Function.update]
      funext k; cases k with
      | inl k => rfl
      | inr k => cases k <;> rfl
    rw [Option.bind_some,hs,ih]
    simp [List.reverse_cons,List.append_assoc]

omit [Fintype ι] [Inhabited ι] in
theorem embedStacks_single (i : ι) (k : (body i).tm.K) (bs : List ((body i).tm.Γ k)) :
    embedStacks body i (fun j => if h : j = k then (by rw [h]; exact bs) else []) = single body i k bs := by
  funext ⟨j,l⟩
  by_cases h : j = i
  · subst j; by_cases h : l = k
    · subst l; simp [embedStacks,single]
    · simp [embedStacks,single,empty,Function.update,h]
  · simp [embedStacks,single,empty,Function.update,h]

/-- Dispatch overhead is exactly two passes over each input/output plus five
control transitions. The component execution is preserved transition for transition. -/
def outputsInTime (i : ι) (bs out : List Bool) (t : ℕ)
    (h : TM2OutputsInTime (body i).tm (bs.map (body i).inputAlphabet.symm)
      (some (out.map (body i).outputAlphabet.symm)) t) :
    TM2OutputsInTime (computer body) (.inl i :: bs.map Sum.inr)
      (some out) (t+2*bs.length+2*out.length+5) := by
  have choose : (computer body).step (initList (computer body) (.inl i::bs.map Sum.inr)) =
      some (cfg body (some (.inr (.scan i))) ((initial body).1,some (.inl i),none)
        (bs.map Sum.inr) [] [] (empty body)) := by
    simp [computer,FinTM2.step,initList,cfg,program,initial]
    funext k; cases k with
    | inl k => rfl
    | inr k => cases k <;> rfl
  have start : embed body i (initList (body i).tm (bs.map (body i).inputAlphabet.symm)) =
      cfg body (some (.inl ⟨i,(body i).tm.main⟩)) (initial body) [] [] []
        (single body i (body i).tm.k₀ (bs.map (body i).inputAlphabet.symm)) := by
    simp [embed,initList,initial]
    congr 1
    funext ⟨j,k⟩
    by_cases hj : j = i
    · subst j
      by_cases hk : k = (body i).tm.k₀
      · subst k; simp [embedStacks,single]
      · simp [embedStacks,single,empty,Function.update,hk]
    · simp [embedStacks,single,empty,Function.update,hj]
  have done : embed body i (haltList (body i).tm (out.map (body i).outputAlphabet.symm)) =
      cfg body (some (.inr (.collect i))) (initial body) [] [] []
        (single body i (body i).tm.k₁ (out.map (body i).outputAlphabet.symm)) := by
    simp [embed,haltList]
    congr 1
    funext ⟨j,k⟩
    by_cases hj : j = i
    · subst j
      by_cases hk : k = (body i).tm.k₁
      · subst k; simp [embedStacks,single]
      · simp [embedStacks,single,empty,Function.update,hk]
    · simp [embedStacks,single,empty,Function.update,hj]
  have run := body_iterate body i h.steps _ _ h.evals_in_steps
  rw [start,done] at run
  have e : single body i (body i).tm.k₀ [] = empty body := by
    funext k; by_cases hk : k = ⟨i,(body i).tm.k₀⟩
    · subst k; simp [single,empty]
    · simp [single,empty,Function.update,hk]
  refine { steps := (out.length+1)+(out.length+1)+h.steps+(bs.length+1)+(bs.length+1)+1
           steps_le_m := by have := h.steps_le_m; omega
           evals_in_steps := ?_ }
  change (fun c => c.bind (computer body).step)^[_] (some (initList _ _)) = _
  rw [Function.iterate_add_apply,Function.iterate_one,Option.bind_some,choose]
  rw [Function.iterate_add_apply,scan_run,List.append_nil]
  have hf := fill_run body i bs.reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hf
  rw [Function.iterate_add_apply,← e,hf]
  rw [Function.iterate_add_apply,run]
  have hc := collect_run body i (out.map (body i).outputAlphabet.symm) []
  simp only [List.length_map,List.map_map,Equiv.apply_symm_apply,Function.comp_def,List.append_nil] at hc
  rw [Function.iterate_add_apply,hc]
  simpa using finish_run body out.reverse []

#print axioms outputsInTime
end
end PhdThesisLean.FiniteMachineDispatch
