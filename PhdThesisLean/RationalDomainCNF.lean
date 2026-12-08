import PhdThesisLean.LocalPredicateCircuit

/-!
The representation bridge from explicitly listed rational domains and local
coordinate predicates to parsimonious threshold 3-CNF. A q-bit indicator code
suffices for a fixed alphabet of size at most q. This intentionally does not
claim a binary compiler machine bound or invoke an external counting theorem.
-/
namespace PhdThesisLean.RationalDomainCNF
open CountingCircuitCNF LocalPredicateCircuit
set_option backward.isDefEq.respectTransparency false

/-- Deduplicate values, not assignments or predicate occurrences. -/
def alphabet {n : ℕ} (D : Fin n → List ℚ) : List ℚ :=
  (List.ofFn D).flatten.dedup

@[simp] theorem mem_alphabet {n : ℕ} (D : Fin n → List ℚ) (v : ℚ) :
    v ∈ alphabet D ↔ ∃ i, v ∈ D i := by
  simp [alphabet]

/-- The length hypothesis is exactly the cardinality of the union of domains. -/
theorem alphabet_length {n : ℕ} (D : Fin n → List ℚ) :
    (alphabet D).length = (Finset.univ.biUnion fun i => (D i).toFinset).card := by
  have h : (alphabet D).toFinset = Finset.univ.biUnion (fun i => (D i).toFinset) := by
    ext v
    simp
  rw [← h]
  exact (List.toFinset_card_of_nodup (show (alphabet D).Nodup from List.nodup_dedup _)).symm

/-- At most q listed alphabet positions: each value has its own indicator code.
Codes outside a variable's domain are rejected by the existing domain guard. -/
def code (palette : List ℚ) (q : ℕ) (v : ℚ) : Fin q → Bool :=
  fun j => decide (palette[j.val]? = some v)

theorem code_injective (palette : List ℚ) (q : ℕ) (hq : palette.length ≤ q)
    {v w : ℚ} (hv : v ∈ palette) (h : code palette q v = code palette q w) : v = w := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
  have he' : palette[i]? = some v := List.getElem?_eq_some_iff.mpr ⟨hi, he⟩
  have hh := congrFun h ⟨i, lt_of_lt_of_le hi hq⟩
  simp only [code, he', decide_true] at hh
  exact Option.some.inj (of_decide_eq_true hh.symm)

/-- Total executable decoder; invalid words may decode to zero, but are guarded. -/
def decode (palette : List ℚ) (q : ℕ) (word : Fin q → Bool) : ℚ :=
  (palette.find? fun v => decide (code palette q v = word)).getD 0

private theorem find_unique (xs : List ℚ) (p : ℚ → Bool) (v : ℚ)
    (hv : v ∈ xs) (hp : ∀ w ∈ xs, p w = true ↔ w = v) : xs.find? p = some v := by
  induction xs with
  | nil => simp at hv
  | cons w xs ih =>
    by_cases h : w = v
    · subst w
      simp [(hp v (by simp)).mpr rfl]
    · have hf : p w = false := Bool.eq_false_iff.mpr (by
        intro ht
        exact h ((hp w (by simp)).mp ht))
      simp only [List.find?_cons, hf]
      apply ih
      · rcases List.mem_cons.mp hv with hh | hh
        · exact (h hh.symm).elim
        · exact hh
      · exact fun u hu => hp u (by simp [hu])

theorem decode_code (palette : List ℚ) (q : ℕ) (hq : palette.length ≤ q)
    {v : ℚ} (hv : v ∈ palette) : decode palette q (code palette q v) = v := by
  unfold decode
  rw [find_unique palette _ v hv (by
    intro w hw
    simp only [decide_eq_true_eq]
    exact ⟨fun h => code_injective palette q hq hw h, fun h => h ▸ rfl⟩)]
  rfl

abbrev Assignment {n : ℕ} (D : Fin n → List ℚ) := (i : Fin n) → {v : ℚ // v ∈ D i}

def allowed {n : ℕ} (D : Fin n → List ℚ) (q : ℕ) : Fin n → List (Fin q → Bool) :=
  fun i => (D i).map (code (alphabet D) q)

/-- Explicit value-level inverse; duplicate list entries are not separate choices. -/
def valueEquiv {n : ℕ} (D : Fin n → List ℚ) (q : ℕ)
    (hq : (alphabet D).length ≤ q) (i : Fin n) :
    {v : ℚ // v ∈ D i} ≃ {c : Fin q → Bool // c ∈ allowed D q i} where
  toFun v := ⟨code (alphabet D) q v.val, List.mem_map.mpr ⟨v.val, v.property, rfl⟩⟩
  invFun c := ⟨decode (alphabet D) q c.val, by
    obtain ⟨v, hv, he⟩ := List.mem_map.mp c.property
    rw [← he, decode_code _ _ hq ((mem_alphabet D v).mpr ⟨i, hv⟩)]
    exact hv⟩
  left_inv v := by
    apply Subtype.ext
    exact decode_code _ _ hq ((mem_alphabet D v.val).mpr ⟨i, v.property⟩)
  right_inv c := by
    apply Subtype.ext
    change code (alphabet D) q (decode (alphabet D) q c.val) = c.val
    obtain ⟨v, hv, he⟩ := List.mem_map.mp c.property
    rw [← he, decode_code _ _ hq ((mem_alphabet D v).mpr ⟨i, hv⟩)]

/-- Bijection on the original product of rational value domains. -/
def domainEquiv {n : ℕ} (D : Fin n → List ℚ) (q : ℕ)
    (hq : (alphabet D).length ≤ q) : Assignment D ≃ LocalPredicateCircuit.Assignment (allowed D q) :=
  Equiv.piCongrRight (valueEquiv D q hq)

/-- A supplied predicate on an ordered list of coordinates. Repetitions are legal. -/
structure Cost (n : ℕ) where
  coordinates : List (Fin n)
  table : List ℚ → Bool

def Cost.value {n : ℕ} (p : Cost n) (x : Fin n → ℚ) : Bool :=
  p.table (p.coordinates.map x)

/-- Read a block with false padding on malformed/short lists. -/
def readCode (q : ℕ) (bs : List Bool) : Fin q → Bool := fun j => bs[j.val]?.getD false

@[simp] theorem readCode_ofFn {q : ℕ} (c : Fin q → Bool) : readCode q (List.ofFn c) = c := by
  funext j
  simp [readCode]

/-- Decode exactly k coordinate blocks, including width zero. -/
def decodeBlocks (palette : List ℚ) (q : ℕ) : ℕ → List Bool → List ℚ
  | 0, _ => []
  | k+1, bs => decode palette q (readCode q (bs.take q)) :: decodeBlocks palette q k (bs.drop q)

/-- Expand coordinate occurrences into q Boolean wire occurrences each. -/
def wires {n : ℕ} (q : ℕ) (xs : List (Fin n)) : List (Fin n × Fin q) :=
  xs.flatMap fun i => List.ofFn fun j => (i,j)

@[simp] theorem wires_length {n : ℕ} (q : ℕ) (xs : List (Fin n)) :
    (wires q xs).length = xs.length*q := by
  induction xs with
  | nil => simp [wires]
  | cons i xs ih =>
    simp only [wires, List.flatMap_cons, List.length_append, List.length_ofFn,
      List.length_cons, Nat.add_mul, Nat.one_mul] at *
    omega

def Cost.compile {n : ℕ} (p : Cost n) (palette : List ℚ) (q : ℕ) :
    Predicate (Fin n × Fin q) :=
  ⟨wires q p.coordinates, fun bs => p.table (decodeBlocks palette q p.coordinates.length bs)⟩

@[simp] theorem Cost.compile_arity {n : ℕ} (p : Cost n) (palette : List ℚ) (q : ℕ) :
    (p.compile palette q).inputs.length = p.coordinates.length*q := wires_length _ _

theorem decodeBlocks_wires {n : ℕ} (palette : List ℚ) (q : ℕ)
    (hq : palette.length ≤ q) (xs : List (Fin n)) (x : Fin n → ℚ)
    (hx : ∀ i, x i ∈ palette) :
    decodeBlocks palette q xs.length ((wires q xs).map fun ij => code palette q (x ij.1) ij.2) =
      xs.map x := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [wires, List.flatMap_cons, List.map_append, List.map_ofFn, List.length_cons,
      decodeBlocks, List.map_cons]
    rw [List.take_append_of_le_length (by simp), List.drop_append_of_le_length (by simp)]
    have ht := List.take_length (l := List.ofFn (code palette q (x i)))
    have hd := List.drop_length (l := List.ofFn (code palette q (x i)))
    simp only [List.length_ofFn] at ht hd
    simp only [Function.comp_def, ht, hd, List.nil_append, readCode_ofFn,
      decode_code palette q hq (hx i)]
    exact congrArg (x i :: ·) ih

theorem Cost.compile_correct {n : ℕ} (p : Cost n) (D : Fin n → List ℚ) (q : ℕ)
    (hq : (alphabet D).length ≤ q) (x : Assignment D) :
    (p.compile (alphabet D) q).value (flatten (domainEquiv D q hq x)) =
      p.value (fun i => (x i).val) := by
  change p.table (decodeBlocks _ _ _ ((wires _ _).map
    (fun ij => code (alphabet D) q (x ij.1).val ij.2))) = _
  rw [decodeBlocks_wires _ _ hq _ _ (fun i => (mem_alphabet D _).mpr ⟨i, (x i).property⟩)]
  rfl

/-- Retain every cost occurrence in its original order. -/
def costs {n : ℕ} (D : Fin n → List ℚ) (q : ℕ) (ps : List (Cost n)) :
    List (Predicate (Fin n × Fin q)) := ps.map fun p => p.compile (alphabet D) q

def cost {n : ℕ} (ps : List (Cost n)) (x : Fin n → ℚ) : ℕ :=
  (ps.map fun p => (p.value x).toNat).sum

theorem costs_correct {n : ℕ} (D : Fin n → List ℚ) (q : ℕ)
    (hq : (alphabet D).length ≤ q) (ps : List (Cost n)) (x : Assignment D) :
    ((costs D q ps).map fun p => (p.value (flatten (domainEquiv D q hq x))).toNat).sum =
      cost ps (fun i => (x i).val) := by
  simp [costs, cost, Function.comp_def, Cost.compile_correct]

/-- Compile the original rational finite-domain threshold problem. -/
def encoding {n : ℕ} (D : Fin n → List ℚ) (q : ℕ) (ps : List (Cost n)) (t : ℕ) :
    PopulationThreshold.Test (Fin n × Fin q) :=
  constrained (domains (allowed D q)) (costs D q ps) t

theorem encoding_correct {n : ℕ} (D : Fin n → List ℚ) (q : ℕ)
    (hq : (alphabet D).length ≤ q) (ps : List (Cost n)) (t : ℕ) (x : Assignment D) :
    (encoding D q ps t).result (flatten (domainEquiv D q hq x)) = true ↔
      cost ps (fun i => (x i).val) ≤ t := by
  rw [encoding, constrained_correct, costs_correct D q hq ps x]
  have hv : ∀ p ∈ domains (allowed D q), p.value (flatten (domainEquiv D q hq x)) = true :=
    (domains_correct _ _).mpr (fun i => (domainEquiv D q hq x i).property)
  exact and_iff_right hv

/-- Every accepted rational assignment has exactly one accepting gate extension. -/
theorem encoding_unique_extension {n : ℕ} (D : Fin n → List ℚ) (q : ℕ)
    (hq : (alphabet D).length ≤ q) (ps : List (Cost n)) (t : ℕ) (x : Assignment D) :
    (∃! w, Satisfies ((encoding D q ps t).circuit.accepting (encoding D q ps t).output) w ∧
      w ∘ (encoding D q ps t).circuit.input = flatten (domainEquiv D q hq x)) ↔
      cost ps (fun i => (x i).val) ≤ t := by
  rw [encoding, constrained_unique_extension, ← constrained_correct]
  exact encoding_correct D q hq ps t x

/-- Restrict the rational/code bijection by the exact objective threshold. -/
def thresholdEquiv {n : ℕ} (D : Fin n → List ℚ) (q : ℕ)
    (hq : (alphabet D).length ≤ q) (ps : List (Cost n)) (t : ℕ) :
    {x : Assignment D // cost ps (fun i => (x i).val) ≤ t} ≃
    {x : LocalPredicateCircuit.Assignment (allowed D q) //
      ((costs D q ps).map fun p => (p.value (flatten x)).toNat).sum ≤ t} :=
  (domainEquiv D q hq).subtypeEquiv (fun x => by rw [costs_correct])

/-- Parsimonious threshold 3-CNF for the thesis's explicitly listed rational
domains and coordinate predicates. q and a are fixed parameters. There are
at most nq+(4*2^max(q,aq)+23)(n+m)+11 variables and four times that gate bound
plus one clauses. No runtime or counter hypothesis is hidden in this result. -/
theorem rational_cnf {n : ℕ} (D : Fin n → List ℚ) (q a : ℕ)
    (hq : (Finset.univ.biUnion fun i => (D i).toFinset).card ≤ q)
    (ps : List (Cost n)) (ha : ∀ p ∈ ps, p.coordinates.length ≤ a) (t : ℕ) :
    Fintype.card (encoding D q ps t).circuit.Wires ≤
      n*q + (4*2^(max q (a*q))+23)*(n+ps.length)+11 ∧
    ((encoding D q ps t).circuit.indexed (encoding D q ps t).output).length ≤
      4*((4*2^(max q (a*q))+23)*(n+ps.length)+11)+1 ∧
    (∀ cl ∈ (encoding D q ps t).circuit.indexed (encoding D q ps t).output, cl.length ≤ 3) ∧
    Nat.card {w : Fin (Fintype.card (encoding D q ps t).circuit.Wires) → Bool //
      Satisfies ((encoding D q ps t).circuit.indexed (encoding D q ps t).output) w} =
      Nat.card {x : Assignment D // cost ps (fun i => (x i).val) ≤ t} := by
  have hlen : (alphabet D).length ≤ q := (alphabet_length D).trans_le hq
  have h := domains_cnf (allowed D q) (costs D q ps) t (a*q) (by
    intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    exact (Cost.compile_arity c _ q).trans_le (Nat.mul_le_mul_right q (ha c hc)))
  simp only [costs, List.length_map] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans ?_⟩
  exact Nat.card_congr (thresholdEquiv D q hlen ps t).symm

end PhdThesisLean.RationalDomainCNF
