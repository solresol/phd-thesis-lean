# Daily all-different CSP formalisation log

## 2026-07-26 05:21 AEST

- Starting repository commit: `1ad90ac0515abedd03eb510daf039e06de3266cb`
  on `main`; the working tree was clean, and local `HEAD`, `origin/main`, and
  the live `refs/heads/main` all agreed.
- Active thesis claim reviewed:
  `../phd-thesis/sudoku-via-padic-regression/body.tex`,
  `cor:all-different-csp`, especially the proof's explicit domain-value
  relabelling, prime choice, deduplicated primal graph, and appeal to
  `thm:all-different`.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` at `9193996`. It currently
  provides `FinEncoding`/`TM2ComputableInPolyTime` reduction wrappers and
  checked identity/composition adapters, but no reusable concrete CSP syntax,
  encoding, primal-graph construction, or primality-search implementation.
- Chosen increment: explicit finite-domain all-different syntax,
  well-formedness, deduplicated primal-graph construction, and its discrete
  semantic bridge.
- Declarations added in `PhdThesisLean/AllDifferentCSP.lean`:
  `ExplicitSystem`, `WellFormed`, `domainValues`, `primalEdges`,
  `satisfies_iff_isProper`, `conflictCount_eq_zero_iff`,
  `satisfies_iff_inDomain_and_conflictCount_eq_zero`, and
  `minimizesConflicts_iff_satisfies_of_satisfiable`, with supporting
  definitions and endpoint lemmas. `PhdThesisLean.lean` now imports the module.
- Semantics and edge handling: variables are `Fin n`; domains and scopes are
  `Finset`s; shared natural-number domain symbols retain equality across
  domains; primal edges are increasing endpoint pairs in a `Finset`, so
  repeated scopes and co-occurrences produce one conflict edge.
- Verification: `lake env lean PhdThesisLean/AllDifferentCSP.lean` and
  `lake build` succeeded. The new `#print axioms` audits report only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Failed proof-shape attempts resolved during the increment: a subtype endpoint
  equality did not simplify automatically in `conflictCount_eq_zero_iff`, and
  this mathlib revision has no
  `Finset.eq_empty_iff_forall_not_mem.mpr`/`Finset.not_mem_empty` constants.
  Explicit endpoint unfolding plus `Finset.nonempty_iff_ne_empty` gave a
  checked proof.
- Status/README: `cor:all-different-csp` remains **Partial**. No encoder,
  bit-size, prime-selection, or polynomial-time claim is inferred from this
  semantic layer.
- Ending state: one verified source/documentation/log increment ready for a
  normal commit and push; no unrelated user work was present.
- Best next step: define canonical rank relabelling of `domainValues` and prove
  that membership and equality across every variable domain are preserved,
  including the zero- and one-symbol cases needed before prime selection.

## 2026-07-27 05:26 AEST

- Starting repository commit:
  `b5ea80c90a8674553cd98a37c74c195ce2d529d1` on `main`. The working tree was
  clean; after fetching, local `HEAD` and `origin/main` had no divergence.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` (thesis checkout
  `480b4fe5389777cfb70c8c360afac35fc8ee1f42`). The chosen increment is the
  proof's canonical relabelling of the shared domain-value union onto
  `{1, ..., q}`.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` at
  `0869697c5e61a9198fd8978b38d90281826ba2a2`. Its new work embeds a finite
  machine into combined stacks, but it still has no reusable CSP encoder,
  finite-set rank compiler, or prime-search implementation.
- `PhdThesisLean/AllDifferentCSP.lean` now defines the executable
  `symbolCount`, `relabelValue`, `relabeledValues`, `relabeledDomain`,
  `relabeled`, and `relabelAssignment`. `symbolCount_le_sum_domain_card` proves
  the thesis bound \(q\leq\sum_i |D_i|\), and
  `relabeledValues_eq_Icc` proves that the rank image is exactly
  `{1, ..., q}`.
- The relabelling preserves shared-symbol equality across different variable
  domains. `domainValues_relabeled_eq_Icc`,
  `relabeled_satisfies_relabelAssignment_iff`,
  `conflictCount_relabelAssignment`,
  `relabeled_minimizesConflicts_relabelAssignment_iff`, and
  `relabeled_satisfiable_iff` give the checked semantic correspondence.
  `exists_inDomain_relabelAssignment_eq` supplies every relabelled
  domain-respecting assignment with an original preimage.
- Empty and singleton symbol unions are explicit:
  `relabeledValues_eq_empty_of_symbolCount_eq_zero` and
  `relabeledValues_eq_singleton_of_symbolCount_eq_one`. The general image
  theorem also covers the zero-variable system.
- Verification succeeded:
  `lake env lean PhdThesisLean/AllDifferentCSP.lean`, `lake build` (3081
  jobs), and `git diff --check`. A project-source scan found no `sorry`,
  `admit`, project `axiom`, `unsafe`, or `proof_wanted`; the new headline
  `#print axioms` audits report only `propext`, `Classical.choice`, and
  `Quot.sound`.
- Resolved proof/API issues: `omega` did not unfold the wrapped rank/cardinality
  definitions in the first upper-bound proof, so the proof now uses a strict
  `Finset` subset and `card_lt_card`; the natural interval cardinality lemma is
  `Nat.card_Icc`, not `Finset.card_Icc`.
- `README.md` and `THEOREM_STATUS.md` now record canonical relabelling as
  checked. `cor:all-different-csp` remains **Partial**: p-adic dataset emission,
  compiler-selected prime construction, finite encodings, bit-size bounds, and
  genuine polynomial runtime still remain.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes present.
- Best next step: define the concrete supplied-prime p-adic domains and
  deduplicated-edge dataset, prove global unit separation from
  `p > symbolCount`, and instantiate `all_different_correctness`. Mark that
  theorem explicitly intermediate until a checked polynomial-time
  compiler-selected prime is composed with it.

## 2026-07-28 05:27 AEST

- Starting repository commit:
  `18459a3df91cf6f6d1cf0f10954ecb75bb696532` on `main`. The working tree was
  clean; after fetching, local `HEAD`, `origin/main`, and the live remote
  `refs/heads/main` agreed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` (thesis checkout
  `3829f8caf4b81a07ee5b40901e774e96f44cc3cb`). The chosen increment is the
  supplied-prime p-adic objective and its exact semantic composition with
  canonical relabelling and `AllDifferent.all_different_correctness`.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` at
  `bf3487b76ecac4875a2b2721e4400fe6495fe8f5`. Its combined-stack simulation
  work advances generic finite-machine composition, but it still has no
  reusable CSP encoder, domain-rank compiler, prime-search implementation, or
  concrete all-different runtime theorem.
- `PhdThesisLean/AllDifferentCSP.lean` now defines `padicDomain`,
  `padicAssignment`, `pinningWeight`, and `suppliedPrimeLoss`. For a supplied
  prime `p > symbolCount`, `padicDomain_globallyUnitSeparated` proves that the
  canonical ranks are unit-separated in `ℚ_[p]`; the proof uses
  `Padic.norm_natCast_eq_one_iff` and `Nat.coprime_of_lt_prime`.
- The emitted objective has one negative unit-weight residual per
  deduplicated primal edge and uniform positive pinning weight `|E| + 1`.
  `incidentEdgeWeight_lt_pinningWeight` proves the required strict domination,
  while `conflictWeight_padicAssignment` identifies its weighted conflict term
  exactly with the original natural-number deduplicated `conflictCount`.
- `suppliedPrime_allDifferent_correctness` proves existence of a global
  minimiser and characterises every global minimiser exactly as the embedded
  image of an original domain-respecting minimum-conflict assignment.
  `suppliedPrime_globalMin_iff_satisfies_of_satisfiable` proves the corresponding
  exact satisfying-assignment characterisation when the input is satisfiable.
  The converse direction extracts an original assignment from every p-adic
  product-domain point, so the theorem is not only a forward soundness result.
- Resolved proof/API issues: `Finset ℚ_[p]` construction and membership require
  local classical decidability; rewriting membership in `Finset.Icc` exposed a
  list-level representation, so bounds are recovered explicitly with
  `Finset.mem_Icc.mp`; the conflict-count bridge uses
  `Finset.univ_eq_attach`, `Finset.sum_attach`, and `Finset.sum_boole` rather
  than a failed cast/rewrite through the filtered-card expression.
- Verification succeeded:
  `lake env lean PhdThesisLean/AllDifferentCSP.lean`, `lake build` (3081 jobs),
  `git diff --check`, and the project Lean-source forbidden-construct scan.
  The new headline `#print axioms` audits report only `propext`,
  `Classical.choice`, and `Quot.sound`.
- `README.md` and `THEOREM_STATUS.md` now record the supplied-prime p-adic
  semantics while keeping `cor:all-different-csp` **Partial**. The compiler
  still does not select a prime or provide a finite output encoding, bit-size
  bound, or `TM2ComputableInPolyTime` construction theorem.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes present.
- Best next step: define an executable compiler-selected prime covering
  `q = 0`, `q = 1`, and `q > 1`, prove its primality and `q < p` (using
  Bertrand for the nontrivial branch), then keep prime-search runtime separate
  from the later finite-encoding and full compiler-runtime proof.

## 2026-07-29 05:21 AEST

- Starting repository commit:
  `fa057f0c31c9368437cac605db527d1319bdd3e4` on `main`. The automation began
  with a clean working tree; after fetching, local `HEAD`, `origin/main`, and
  the live remote `refs/heads/main` agreed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` (thesis checkout
  `3829f8caf4b81a07ee5b40901e774e96f44cc3cb`, with its pre-existing working
  tree edit left untouched). The chosen increment is its executable
  compiler-selected prime and composition with the supplied-prime semantics.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` at
  `7169f0588d58c42f73f5a01a39e2d76add95cc78`. Its new finite-control work
  advances generic machine composition but still supplies no reusable CSP
  encoder, prime search, concrete all-different compiler, or corresponding
  runtime theorem.
- `PhdThesisLean/AllDifferentCSP.lean` now defines the executable finite scan
  `primeCandidates`, `selectPrimeAbove`, and the system-level `compilerPrime`.
  Bertrand's postulate proves the positive-input scan nonempty.
  `selectPrimeAbove_prime` and `lt_selectPrimeAbove` prove primality and
  `q < p`; `selectPrimeAbove_lt_two_mul` proves the strict `p < 2q` bound for
  `q > 1`, while `selectPrimeAbove_zero` and `selectPrimeAbove_one` handle the
  two small edge cases explicitly.
- `compilerPrime_allDifferent_correctness` composes the selected prime with
  `suppliedPrime_allDifferent_correctness`, characterising the global
  minimisers exactly as embedded original minimum-conflict assignments.
  `compilerPrime_globalMin_iff_satisfies_of_satisfiable` gives the exact
  satisfying-assignment characterization in the satisfiable case.
- One proof-shape issue was resolved: the first
  `mem_primeCandidates_iff` simplification left only a conjunction-order goal;
  adding the checked `and_comm` normalization discharged it. No unresolved
  Lean blocker remains in this increment.
- Verification succeeded:
  `lake env lean PhdThesisLean/AllDifferentCSP.lean`, `lake build` (3089 jobs),
  and `git diff --check`. A project Lean-source scan found no `sorry`, `admit`,
  project `axiom`, `unsafe`, or `proof_wanted`; the new `#print axioms` audits
  report only `propext`, `Classical.choice`, and `Quot.sound`.
- `README.md` and `THEOREM_STATUS.md` now record executable prime selection and
  its semantic composition while keeping `cor:all-different-csp` **Partial**.
  The finite output encoding, bit-size bounds, and genuine polynomial-time
  theorem for the complete compiler, including the prime scan, remain open.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes in this repository.
- Best next step: define a finite, computable syntax for the selected-prime
  compiled domains and signed residual rows, prove that its interpretation is
  the checked `compilerPrime` objective, and establish explicit encoded
  output-size bounds before attempting the `TM2ComputableInPolyTime` machine.

## 2026-07-30 05:40 AEST

- Starting repository commit:
  `e086c7bc3a3a6e5314739cbb32738552dcdcd82c` on `main`. The automation began
  with a clean working tree; after fetching, local `HEAD`, `origin/main`, and
  the live remote `refs/heads/main` agreed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` (thesis checkout
  `3829f8caf4b81a07ee5b40901e774e96f44cc3cb`). Its extensive pre-existing
  tracked and untracked work, including the active `body.tex` edit, was left
  untouched.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` at
  `a28b57f2eba67abdfb175d134f683399ac525cd9`. Its checked machine-composition
  work has advanced, but it still provides no reusable CSP encoder,
  prime-search machine, list/pair `FinEncoding`, or complete generic
  `TM2ComputableInPolyTime` composition theorem; mathlib's generic composition
  declaration remains `proof_wanted`.
- Chosen increment: an executable finite selected-prime sparse residual output
  and a semantic bridge from that concrete row list to the existing checked
  all-different objective.
- `PhdThesisLean/AllDifferentCSP.lean` now defines `ResidualRow`,
  `CompiledObjective`, `pinningRows`, `unequalRows`, and `compileObjective`.
  The compiler uses deterministic `Finset.sort` traversals, emits one positive
  row for each relabelled domain entry and one negative unit row for each
  deduplicated primal edge, and stores the already-checked `compilerPrime`.
- `ResidualRow.observation` interprets each output row as a signed weighted
  affine observation. `rowsLoss_compileObjective` proves that summing the
  interpreted finite row list is exactly `suppliedPrimeLoss`.
  `compileObjective_allDifferent_correctness` therefore characterises its
  global minimisers exactly as embedded original minimum-conflict assignments;
  `compileObjective_globalMin_iff_satisfies_of_satisfiable` gives the exact
  satisfying-assignment characterisation in the satisfiable case.
- `compileObjective_rows_length` proves the exact output row count
  `sum_i |D_i| + |E|`, using injectivity of canonical relabelling, and
  `compileObjective_rows_length_le` gives the sparse row-count bound
  `sum_i |D_i| + n^2`. The latter is explicitly documented as a row-count
  result, not a binary bit-size or machine-runtime theorem.
- Resolved proof/API issues: `Finset.toList` was noncomputable at this pinned
  revision, so the executable compiler now uses ordered `Finset.sort`;
  componentwise product order was not total, so primal edges use `Prod.Lex`;
  nested `List.flatMap`/`List.map` sums required small checked helper lemmas
  rather than direct simplification.
- Verification succeeded:
  `lake env lean PhdThesisLean/AllDifferentCSP.lean`, `lake build` (3089 jobs),
  `git diff --check`, and the project Lean-source forbidden-construct scan.
  The new headline `#print axioms` audits report only `propext`,
  `Classical.choice`, and `Quot.sound`.
- `README.md` and `THEOREM_STATUS.md` now record the concrete row-list output
  while keeping `cor:all-different-csp` **Partial**. Standard binary
  input/output `FinEncoding`s, encoded bit-size bounds, deterministic
  primality-test runtime, and a genuine whole-compiler
  `TM2ComputableInPolyTime` theorem remain.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated changes in this repository.
- Best next step: define standard binary `FinEncoding`s for a runtime-sized
  explicit CSP syntax and the compiled sparse objective, then prove encoded
  length bounds for variables, relabelled targets, weights, prime, and row
  delimiters before constructing the full compiler machine.

## 2026-07-31 05:30 AEST

- Starting repository commit:
  `d482a10e8f8fa1aa61cab9d27c01c3ca2e456700` on `main`. The automation began
  with a clean working tree; after fetching, local `HEAD`, `origin/main`, and
  the live remote `refs/heads/main` agreed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` (clean thesis checkout
  `b363995058eceabe79c3fbf38d5e34f7c135d8f1`). The chosen increment is the
  standard finite binary representation layer required before a genuine
  machine theorem.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` at
  `a28b57f2eba67abdfb175d134f683399ac525cd9`. It provides checked generic
  `FinEncoding`/`TM2ComputableInPolyTime` wrappers and partial finite-machine
  composition infrastructure, but no concrete list/pair binary encoding,
  all-different compiler, primality-search machine, or completed generic
  polynomial-time composition theorem reusable here.
- Added `PhdThesisLean/AllDifferentCSPEncoding.lean`. `BinaryNatLists` builds a
  self-delimiting codec over the literal alphabet `Bool` using mathlib's
  standard `Computability.encodeNat`, proves decoder/encoder round trips, and
  packages it as a checked `FinEncoding (List (List Nat))`.
- Added runtime-sized `RuntimeSystem`, `RuntimeResidualRow`, and
  `RuntimeObjective` syntax. `RuntimeSystem.finEncoding` and
  `RuntimeObjective.finEncoding` are checked `Bool`-alphabet `FinEncoding`s;
  `RuntimeSystem.toExplicitSystem` connects the runtime input to the existing
  range-checked semantic syntax and preserves nonempty-domain well-formedness.
  `compile` erases the existing checked dependent compiler output into the
  serializable runtime objective.
- `BinaryNatLists.encode_length`,
  `RuntimeSystem.encodedSize_eq_wireSize`, and
  `RuntimeObjective.encodedSize_eq_wireSize` give exact bit counts for the
  chosen binary representation. The actual input bit length is proved to
  dominate variable, domain-entry, and scope-entry counts.
  `compile_rows_length_le_encodedSize_polynomial` then bounds the emitted
  sparse row count by `s + s^2`, where `s` is the actual binary input length.
  This remains deliberately separate from the still-open bound on every
  encoded output field.
- Failed proof shapes resolved during the increment: direct induction on
  `wireSize` did not preserve the changing outer length prefix, so the checked
  proof first bounds the sums of per-element wire sizes; `rw
  [Fin.sum_univ_succ]` did not match the dependent `List.get` sum, while
  `simpa [Fin.sum_univ_succ]` over an explicitly constructed additive bound
  did. No unresolved Lean blocker remains in this increment.
- Verification succeeded: `lake env lean
  PhdThesisLean/AllDifferentCSPEncoding.lean`, `lake build` (3099 jobs),
  `git diff --check`, and the project Lean-source forbidden-construct scan.
  The headline axiom audits contain only `propext`, `Classical.choice`, and
  `Quot.sound`.
- `README.md` and `THEOREM_STATUS.md` now record the binary encoding and
  exact-wire-size layer while keeping `cor:all-different-csp` **Partial**.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated changes in this repository.
- Best next step: prove a polynomial bound for
  `(compile C).encodedSize` from the selected-prime, canonical-target,
  pinning-weight, endpoint, and row-count bounds; then implement and verify the
  complete compiler, including deterministic prime selection, using
  `TM2ComputableInPolyTime`.

## 2026-08-01 05:31 AEST

- Starting repository commit:
  `bcee8b59430783383861af369e2d26bbe5caec2b` on `main`. The automation began
  with a clean working tree; after fetching, local `HEAD`, `origin/main`, and
  the live remote `refs/heads/main` agreed, so no fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` (clean thesis checkout
  `b363995058eceabe79c3fbf38d5e34f7c135d8f1`). The chosen increment is the
  complete encoded-output polynomial bound named by the preceding run.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` at
  `a28b57f2eba67abdfb175d134f683399ac525cd9`. Its checked
  `FinEncoding`/`TM2ComputableInPolyTime` wrappers and partial combined-machine
  infrastructure still provide no reusable all-different compiler,
  prime-search machine, or completed generic polynomial-time composition
  theorem.
- `PhdThesisLean/AllDifferentCSPEncoding.lean` now proves a coarse checked
  bound on mathlib's binary `Computability.encodeNat`, lifts it through the
  self-delimiting list and nested-list frames, and checks bounds for every
  emitted field: variable indices, canonical targets, pinning weights,
  deduplicated-edge endpoints, the selected prime, tags, and length frames.
- `compile_encodedSize_le_polynomial` gives the field-sensitive complete
  wire-size inequality. `compile_encodedSize_le_quartic` packages it as
  `(compile C).encodedSize ≤ 64 * (C.encodedSize + 1)^4`, where the size on the
  right is the actual input encoding length. This is an encoded bit-size
  theorem, not a unit-cell count or a machine-runtime claim.
- Proof-shape issues resolved during the increment: the `PosNum.bit0` branch
  of the binary-length induction needed the explicit positivity theorem
  `PosNum.cast_pos`; membership in `pinningRows` exposes already relabelled
  targets, so their bound is obtained through
  `domainValues_relabeled_eq_Icc` rather than applying `relabelValue` again;
  and literal-list membership needed the empty-tail case simplified before
  substitution. No unresolved Lean error remains in this increment.
- Verification succeeded: `lake env lean
  PhdThesisLean/AllDifferentCSPEncoding.lean`, `lake build` (3099 jobs), and
  `git diff --check`. The project Lean-source scan found no `sorry`, `admit`,
  project `axiom`, `unsafe`, or `proof_wanted`; the new headline `#print
  axioms` audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
- `README.md`, `THEOREM_STATUS.md`, and the source correspondence notes now
  record the full quartic encoded-output bound while keeping
  `cor:all-different-csp` **Partial**. The remaining obligation is a checked
  whole-compiler `TM2ComputableInPolyTime` theorem, including deterministic
  primality testing and selection.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes present.
- Best next step: construct the finite-machine compiler in separately checked
  stages, beginning with the encoded natural/list traversals and a deterministic
  polynomial-time primality/prime-scan component, then compose those stages
  into the final `TM2ComputableInPolyTime` declaration without relying on
  mathlib's `proof_wanted` composition result.

## 2026-08-02 05:27 AEST

- Starting repository commit:
  `15ab85eed9b359af244b967d79c6a507af022524` on `main`. The automation began
  with a clean working tree; after fetching, local `HEAD`, `origin/main`, and
  the live remote `refs/heads/main` agreed, so no fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` (clean thesis checkout
  `b363995058eceabe79c3fbf38d5e34f7c135d8f1`). The proof still claims a
  deterministic polynomial-time prime scan as part of the complete compiler,
  so this increment does not weaken that obligation or mark the corollary
  complete.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` and its live `main` ref both
  remain at `a28b57f2eba67abdfb175d134f683399ac525cd9`. Its checked finite-control
  and one-step simulation infrastructure still does not supply an encoded CSP
  traversal, primality/prime-scan machine, or completed generic
  `TM2ComputableInPolyTime` composition theorem reusable here.
- Chosen increment: begin the genuine machine layer with the natural-field
  framing pass used throughout the runtime CSP and objective encodings.
  `PhdThesisLean/AllDifferentCSPMachine.lean` adds the exact framed-natural
  `FinEncoding`, a concrete four-stack Boolean `FinTM2`, and checked phase
  simulations for stashing the payload, restoring it, and prefixing its unary
  bit length and separator.
- Headline declaration:
  `AllDifferentCSPMachine.framedNatComputableInPolyTime` is a genuine
  `TM2ComputableInPolyTime` witness from mathlib's raw binary natural encoding
  to the self-delimiting natural encoding used by this compiler. The machine
  computes the identity on natural numbers while carrying out the nontrivial
  wire-format conversion in exactly `3s + 3` machine steps for raw payload
  length `s`. `frame_outputsInTime` records the exact arbitrary-bit-string
  execution bound, including the empty payload case.
- Proof/API issues resolved: TM2 evaluation evidence is data in `Type`, so the
  recursive executions must be defined with `def`, not declared as theorems;
  repeated `Function.update` stack equalities required extensional proofs by
  the four stack constructors; homogeneous unary prefixes needed an explicit
  replicate/cons commuting lemma; and `Equiv.refl` had to be unfolded when
  discharging the input/output alphabet maps in the final machine witness.
  Initial direct `rfl` attempts and an over-aggressive `simp` did not close
  those goals, but no blocker remains.
- Correspondence/status updates: imported the machine module from
  `PhdThesisLean.lean` and updated `README.md`, `THEOREM_STATUS.md`, and the
  CSP/encoding module notes. `cor:all-different-csp` remains **Partial**:
  whole-list/CSP traversals, deterministic primality testing and prime
  selection, and final finite-machine composition are still required.
- Verification succeeded: targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3105 jobs);
  `git diff --check`; and the project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. The new `#print axioms`
  audits report only `propext`, `Classical.choice`, and `Quot.sound`.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes in this repository.
- Best next step: construct a checked polynomial-time traversal for the
  length-prefixed natural-list layer using the framed-natural pass, then use
  the same finite-machine discipline for deterministic binary arithmetic,
  primality testing, and the Bertrand-interval prime scan before final compiler
  assembly.

## 2026-08-03 05:31 AEST

- Starting repository commit:
  `3d93751e0c8bbd79ee7e32f7d225762534e9f90e` on `main`. The automation began
  with a clean working tree; after fetching, local `HEAD`, `origin/main`, and
  the live remote `refs/heads/main` agreed, so no fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` (clean thesis checkout
  `b363995058eceabe79c3fbf38d5e34f7c135d8f1`). The proof still requires a
  deterministic polynomial-time prime scan and a whole-compiler machine; this
  increment does not weaken those obligations or mark the corollary complete.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` and its live `main` ref have
  advanced to `1e90d19f6c58deec211e7e878ca439ae5bf38ac8`. The new checked
  `liftRightControl_step` completes exact one-step simulation of the second
  component in combined control, but the generic transfer loop, multi-step
  composition, and polynomial runtime theorem remain pending; it still has no
  reusable list serializer, binary arithmetic, primality test, or prime scan.
- Chosen increment: the next finite-machine wire-format layer.
  `FramedNatList.finEncoding` packages the compiler's exact length-prefixed
  framed natural-list codec. `RawNatList.finEncoding` gives a checked,
  executable stack-oriented source codec whose natural fields and bits are
  reversed and explicitly delimited, matching how a stack compiler can
  accumulate output fields.
- Headline declaration:
  `AllDifferentCSPMachine.framedNatListComputableInPolyTime` is a genuine
  `TM2ComputableInPolyTime` witness. Its concrete heterogeneous three-stack
  machine traverses every raw field, restores bit and field order, prefixes
  every field with its unary bit length, and emits exactly
  `BinaryNatLists.encodeNatList xs` in at most `3s` steps for raw input length
  `s`. `listFrame_outputsInTime` checks the full execution, including empty
  naturals and the empty list.
- Proof/API issues resolved: the dependent input alphabet needed an explicit
  `Fintype (Option Bool)` witness; the previous one-step evaluation helper was
  specialized to `frameComputer`, so this machine needed its own checked
  helper; this Lean revision uses list nonemptiness as `xs ≠ []` rather than a
  `List.Nonempty` proposition; and the nested `EvalsToInTime.trans` bounds
  needed an explicit monotonicity lemma plus normalized `omega` arithmetic.
  Initial direct inference/reuse attempts failed at those exact boundaries,
  but no blocker remains in this increment.
- Correspondence/status updates: synchronized the machine module notes,
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md`. `cor:all-different-csp` remains **Partial**: the new
  theorem serializes natural lists but does not yet traverse the nested CSP
  input, perform binary arithmetic or primality testing, select the prime in a
  checked runtime, or assemble the whole compiler machine.
- Verification succeeded: targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3105 jobs);
  `git diff --check`; and the project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. The new `#print axioms`
  audits report only `propext`, `Classical.choice`, and `Quot.sound`.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes in this repository.
- Best next step: construct a checked traversal that exposes each framed field
  of `BinaryNatLists.encode` to subsequent finite-machine passes, then add
  deterministic binary increment/comparison as the first arithmetic component
  needed by canonical relabelling and the Bertrand-interval prime scan.

## 2026-08-04 05:29 AEST

- Starting repository commit:
  `33d737d33671dfc9ad3298113450087c1c2bb0fc` on `main`. The automation began
  with a clean working tree; after fetching, local `HEAD`, `origin/main`, and
  the live remote `refs/heads/main` agreed, so no fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` (clean thesis checkout
  `b363995058eceabe79c3fbf38d5e34f7c135d8f1`). The proof still requires the
  complete deterministic compiler, including prime selection, so this run
  keeps `cor:all-different-csp` **Partial**.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` and its live `main` ref have
  advanced to `d56e608fa83fac95d89ae9ceac17b8173242909d`. Its new
  `liftLeftThenTransfer_step` redirects a first component's halt into transfer
  control, but the transfer loop, multi-step composition, and polynomial
  runtime theorem remain pending; it still supplies no reusable CSP traversal,
  binary arithmetic, primality test, or prime scan.
- Chosen increment: expose the standard nested-list input's fields to later
  compiler passes. `RawNatLists.finEncoding` is a checked stack-oriented codec
  containing the outer length, every inner length, and every value as raw
  binary payloads with explicit delimiters. Its round trip restores the exact
  `BinaryNatLists.encode` stream.
- Headline declaration:
  `AllDifferentCSPMachine.unframedNatListsComputableInPolyTime` is a genuine
  `TM2ComputableInPolyTime` witness from the standard `Bool` nested-list
  encoding to the raw-field encoding. Its concrete heterogeneous three-stack
  machine scans each unary prefix, copies the counted payload, reverses fields
  into stack order, and emits `RawNatLists.encode xss` in at most `3s` steps
  for standard input length `s`. The proof includes zero-length binary fields,
  empty inner lists, and the empty outer list.
- Proof issues resolved: a pipeline expression in a theorem type was rejected
  at the parser boundary and was replaced by an explicit `List.flatMap`; the
  raw-payload/framed-payload equality required an explicit function equality
  between raw framing and `BinaryNatLists.encodeNat`; and the final recursive
  execution bounds needed separate `omega` equalities before configuration
  simplification. No unresolved Lean error remains in this increment.
- Correspondence/status updates: synchronized the machine module notes,
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md`. The remaining obligations are CSP structural
  compilation, binary arithmetic, deterministic primality testing and prime
  selection, and final whole-machine assembly.
- Verification succeeded: targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3105 jobs);
  `git diff --check`; and the project Lean-source scans for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. The new `#print axioms` audits
  report only `propext`, `Classical.choice`, and `Quot.sound`.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes in this repository.
- Best next step: add a checked raw-binary increment/comparison pass over the
  exposed fields, then use it for deterministic candidate enumeration before
  implementing divisibility/primality testing and the Bertrand-interval scan.

## 2026-08-05 05:27 AEST

- Starting repository commit:
  `80391839c54bbf12f65730289d0d6aeb0afa5d59` on `main`. The automation began
  with a clean working tree; after fetching, local `HEAD`, `origin/main`, and
  the live remote `refs/heads/main` agreed, so no fast-forward was needed. The
  automation memory file was absent, so continuity was reconstructed from this
  log, theorem status, recent commits, and the repository sources.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` in thesis checkout
  `f8161beb7546aafe3fdd85aa61b18a5917a7d00f`. That sibling checkout already had
  unrelated modifications to `.gitignore` and `todo.md`; this automation did
  not alter them. The thesis proof still requires deterministic primality
  testing, prime scanning, and the complete compiler machine, so
  `cor:all-different-csp` remains **Partial**.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` and its live `main` ref agreed
  at `6473f3bc46d10d2ea34d8ca1009b612cda47ae5d`. Its new scratch-stack layout
  supports the unfinished generic machine transfer construction, but it still
  has no reusable checked binary arithmetic, primality test, prime scan, or
  completed polynomial-time composition theorem.
- Chosen increment: the first checked arithmetic primitive needed by candidate
  enumeration. `binarySuccBits` defines carry propagation on mathlib's
  least-significant-bit-first binary words and
  `binarySuccBits_encodeNat` proves that it emits exactly `encodeNat (n + 1)`,
  including the empty encoding of zero and carry growth.
- Headline declaration:
  `AllDifferentCSPMachine.binarySuccComputableInPolyTime` is a genuine
  `TM2ComputableInPolyTime` witness from `finEncodingNatBool` to itself. Its
  concrete three-stack `FinTM2` propagates carry, copies the untouched suffix,
  restores canonical bit order, and halts in at most `2s + 3` steps for input
  length `s`. `binarySucc_outputsInTime` checks the stronger arbitrary-bit-word
  execution claim.
- Files changed: `PhdThesisLean/AllDifferentCSPMachine.lean` adds the executable
  machine, phase simulations, semantic connection, runtime bound, and axiom
  audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` now distinguish the completed successor primitive from
  the remaining arithmetic and whole-compiler obligations.
- One failed proof attempt supplied useful evidence: leaving the target time of
  `evalsToInTimeMono` implicit produced an unresolved upper-bound metavariable,
  so `omega` reported a possible counterexample at the final runtime bound.
  Giving the result the explicit `2 * bits.length + 3` type exposed the intended
  inequality and closed it using `binarySuccBits_length_le`. No blocker remains
  in this increment.
- Verification succeeded: targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3105 jobs);
  `git diff --check`; and the project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. The new `#print axioms` audits
  report only `propext`, `Classical.choice`, and `Quot.sound`.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes in this repository.
- Best next step: add a checked polynomial-time comparison pass for canonical
  binary naturals, then combine successor and comparison for bounded candidate
  enumeration before divisibility, deterministic primality testing, and the
  Bertrand-interval prime scan.

## 2026-08-06 05:33 AEST

- Starting repository commit:
  `ef0e13ed2f2ffb451f2793ade3c3705084e8f821` on `main`. The automation began
  with a clean working tree; after fetching, local `HEAD`, `origin/main`, and
  the live remote `refs/heads/main` agreed, so no fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` in thesis checkout
  `f8161beb7546aafe3fdd85aa61b18a5917a7d00f`. That sibling checkout retains
  unrelated modifications to `.gitignore` and `todo.md`; this automation did
  not alter them. The proof still requires deterministic primality testing,
  prime scanning, and the complete compiler machine, so
  `cor:all-different-csp` remains **Partial**.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` and its live `main` ref agree
  at `745b81a3f188e12060ffccbfba979740abcb9f25`. Its latest checked work lifts
  the two component programs into the combined scratch-stack layout, but the
  transfer loop, complete composition theorem, and polynomial runtime proof
  remain unfinished; it still has no reusable checked comparison, division,
  primality test, or prime scan.
- Chosen increment: the next binary arithmetic primitive needed for bounded
  candidate enumeration. `BinaryNatPair.finEncoding` is a checked finite
  aligned-pair encoding that preserves both mathlib canonical binary natural
  words, including zero and unequal-length inputs. `binaryLEBitsAux_encodeNat`
  proves that the least-to-most-significant comparison fold emits exactly
  `decide (left ≤ right)`.
- Headline declaration:
  `AllDifferentCSPMachine.binaryLEComputableInPolyTime` is a genuine
  `TM2ComputableInPolyTime` witness from `BinaryNatPair.finEncoding` to
  `finEncodingBoolBool`. Its concrete two-stack `FinTM2` scans one aligned bit
  pair per step, lets each more significant unequal bit replace the earlier
  decision, handles exhausted sides explicitly, and emits the comparison bit
  in `s + 1` steps for encoded input length `s`. `binaryLE_outputsInTime`
  records the exact machine execution bound.
- Files changed: `PhdThesisLean/AllDifferentCSPMachine.lean` adds the encoding,
  semantic comparison proof, finite machine, exact runtime proof, polynomial
  witness, and axiom audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` now distinguish the completed comparison primitive from
  the remaining arithmetic and whole-compiler obligations.
- Failed proof/API approaches supplied two useful corrections. First,
  simplifying `List.filterMap Prod.fst` and `Prod.snd` through the dependent
  aligned recursion left unhelpful membership goals, so the checked decoder
  projections were replaced by direct structural recursions. Second, a final
  `.halt` retains finite control rather than restoring `initialState`; the
  output branch therefore now pushes the stored decision and then explicitly
  loads `compareInitialState`, making its final configuration exactly
  `haltList`. No blocker remains in this increment.
- Verification succeeded: targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3105 jobs);
  `git diff --check`; and the project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. The new headline
  `#print axioms` audits report only `propext`, `Classical.choice`, and
  `Quot.sound`.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes in this repository.
- Best next step: combine the checked successor and comparison primitives into
  bounded candidate enumeration, then add binary remainder/divisibility and a
  deterministic primality predicate before proving the Bertrand-interval
  prime scan's machine runtime.

## 2026-08-07 05:29 AEST

- Starting repository commit:
  `cc9c0762a79d6a80b67ffa915077f03022dc3111` on `main`. The automation began
  with a clean working tree; after fetching, local `HEAD`, `origin/main`, and
  the live remote `refs/heads/main` agreed, so no fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` in thesis checkout
  `f8161beb7546aafe3fdd85aa61b18a5917a7d00f`. That sibling checkout retains
  unrelated modifications to `.gitignore` and `todo.md`; this automation did
  not alter them. The proof still requires a deterministic polynomial-time
  prime scan and the complete compiler machine, so
  `cor:all-different-csp` remains **Partial**.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean at
  `5bcaa737ed38c260124506e1e0aad080c93edd5b`. Its latest checked increment
  verifies the reverse-output loop of the unfinished generic machine transfer,
  but the fill-input phase, complete composition theorem, and polynomial
  runtime proof remain pending; it still provides no reusable binary
  arithmetic, divisibility, primality test, or prime scan.
- Chosen increment: checked binary addition, which constructs the Bertrand
  interval endpoint `2q` and supplies ripple-carry arithmetic needed by later
  bounded enumeration. `binaryAddBitsAux_encodeNat` proves that the aligned
  least-significant-bit-first fold emits exactly `encodeNat (left + right)`,
  including zero operands and a final carry bit.
- Headline declaration:
  `AllDifferentCSPMachine.binaryAddComputableInPolyTime` is a genuine
  `TM2ComputableInPolyTime` witness from `BinaryNatPair.finEncoding` to
  `finEncodingNatBool`. Its concrete three-stack `FinTM2` scans each aligned
  pair once, stores only the current carry in finite control, reverses the work
  stack into canonical output order, and halts in at most `2s + 3` steps for
  paired input length `s`. `binaryAdd_outputsInTime` records the stronger
  execution bound and exact output.
- Files changed: `PhdThesisLean/AllDifferentCSPMachine.lean` adds the semantic
  ripple-carry fold, finite machine, phase simulations, runtime bound,
  polynomial witness, and axiom audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` now distinguish checked addition from the remaining
  bounded-enumeration, remainder/divisibility, primality, and assembly work.
- Failed proof approaches supplied three useful corrections. Expressing the
  finite addition truth table through arithmetic counts left opaque `if` and
  `decide` terms under structural rewriting, so it was replaced by an explicit
  exhaustive finite-control table. Direct simplification of `PosNum.add` did
  not expose its constructor cases, so the semantic proof now states each
  normalized constructor target explicitly. Finally, the runtime inequality
  initially left the local `result` abbreviation opaque to `omega`; changing
  the checked length bound to `result.length ≤ input.length + 1` exposed the
  required relation. No blocker remains in this increment.
- Verification succeeded: targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3105 jobs);
  `git diff --check`; and the project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. The new headline
  `#print axioms` audits report only `propext`, `Classical.choice`, and
  `Quot.sound`.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes in this repository.
- Best next step: use successor, comparison, and addition to build a checked
  bounded candidate enumerator for `[q + 1, 2q]`; then add binary
  remainder/divisibility and a deterministic primality predicate before
  proving the Bertrand-interval prime scan's machine runtime.

## 2026-08-08 05:33 AEST

- Starting repository commit:
  `56492c3c020aa2be22d025036dbebadd10a9713d` on `main`. The automation began
  with a clean working tree; `git fetch --prune origin` confirmed local
  `HEAD` and `origin/main` had divergence count `0 0`, and the live remote
  `refs/heads/main` agreed, so no fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` in thesis checkout
  `f8161beb7546aafe3fdd85aa61b18a5917a7d00f`. That sibling checkout retains
  unrelated modifications to `.gitignore` and `todo.md`; this automation did
  not alter them. The proof still requires deterministic primality testing,
  prime filtering/selection, structural compiler composition, and the complete
  polynomial-time machine, so `cor:all-different-csp` remains **Partial**.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and agreed with its
  tracked remote at `3f2ccabb51f9804e403ccb4b3046805e17c269db`. Its latest
  checked increment verifies the fill-input transfer iteration, but the full
  generic composition program, semantic simulation, and polynomial runtime
  theorem remain unfinished. It still supplies no reusable remainder,
  divisibility, primality-test, or prime-scan implementation.
- Chosen increment: checked enumeration of the complete Bertrand interval.
  `intervalFrom`, `bertrandCandidates`, and
  `mem_bertrandCandidates_iff` define and characterize exactly the `q`
  candidates in `[q + 1, 2q]`, including the empty `q = 0` case and the
  singleton `q = 1` case.
- Headline declaration:
  `AllDifferentCSPMachine.bertrandCandidatesComputableInPolyTime` is a genuine
  `TM2ComputableInPolyTime` witness from mathlib's `unaryFinEncodingNat` to
  `RawNatList.finEncoding`. Its concrete five-stack finite machine counts the
  unary bound into canonical binary, preserves a unary iteration copy,
  repeatedly increments and emits raw binary fields, clears every non-output
  stack, and produces exactly the checked encoding of
  `[q + 1, ..., 2q]` in at most `16 * (q + 1)^2` steps.
- The unary input is a statement-faithful interface, not a weakened complexity
  claim: enumerating `q` explicit candidates is not polynomial in the bit
  length of standalone binary `q`. The eventual structural pass must produce
  the unary distinct-symbol bound while scanning the full explicit CSP input,
  whose bit length is already at least `q`. README and theorem-status notes now
  state this boundary explicitly.
- Files changed: `PhdThesisLean/AllDifferentCSPMachine.lean` adds the interval
  semantics, finite enumerator, phase simulations, exact output connection,
  quadratic runtime bound, polynomial witness, and axiom audits.
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` distinguish completed unary-bound enumeration from
  unary-bound production and the remaining prime-selection and assembly work.
- Failed proof/design approaches supplied useful corrections. Treating binary
  `q` as the standalone input would make explicit interval enumeration
  exponential in input bit length, so the machine was redesigned around the
  full-compiler unary-bound invariant. The first recursive interval clause
  needed parentheses around `current + 1` to avoid parsing addition against a
  list. Core Lean did not expose a `List.reverse_map` theorem under the assumed
  name, so the exact raw-output proof now uses a checked structural induction
  for reversed mapped fields. No blocker remains in this increment.
- Verification succeeded: targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3105 jobs);
  `git diff --check`; and the project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. The new headline
  `#print axioms` audits report only `propext`, `Classical.choice`, and
  `Quot.sound`.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes in this repository.
- Best next step: implement checked binary remainder/divisibility on canonical
  naturals, then use it for deterministic trial-division primality filtering
  over the enumerated candidates. Structural production of the unary
  distinct-symbol bound and final machine composition remain separate
  obligations.

## 2026-08-09 05:38 AEST

- Starting repository commit:
  `bec29346b0a82480c96242ad5e4463c0746776a2` on `main`. The automation began
  with a clean working tree; `git fetch --prune origin` confirmed divergence
  count `0 0`, and local `HEAD`, `origin/main`, and the live remote
  `refs/heads/main` agreed, so no fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` in thesis checkout
  `67aeb9bddf458fd79182470a70a17952bcc305a1`. That checkout retains unrelated
  modifications to `.gitignore` and `todo.md`; this automation did not alter
  them. The proof still requires deterministic primality testing, candidate
  filtering/selection, structural compiler composition, and the complete
  polynomial-time machine, so `cor:all-different-csp` remains **Partial**.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and agreed with its
  tracked remote at `d675fe391b9f19684d90a983082e87d6d0bf5a1c`. Its latest
  checked increment proves whole-list fill-input transfer, but generic
  composition remains unfinished and it still supplies no reusable
  remainder, divisibility, primality-test, or prime-scan implementation.
- Chosen increment: checked divisibility on unary-padded natural pairs. This is
  the shortest statement-faithful route after the existing unary Bertrand
  interface: every candidate and trial divisor is `O(q)`, while the full CSP
  input establishes `q ≤ s`. The result is deliberately not presented as a
  polynomial-time theorem for standalone binary integers.
- `UnaryNatPair.finEncoding` gives a checked delimiter-separated encoding with
  exact length `n + d + 1`. The concrete five-stack `unaryDvdComputer`
  cyclically partitions one divisor copy between `remaining` and `used`,
  restores it between cycles, clears every non-output stack, and handles
  `0 ∣ 0`, `0 ∣ n` for positive `n`, and `d ∣ 0` explicitly.
- Headline declarations:
  `AllDifferentCSPMachine.unaryDvd_outputsInTime` proves the concrete machine
  emits exactly `decide (d ∣ n)` in at most `6s + 16` steps for actual input
  length `s`; `unaryDvdComputableInPolyTime` packages this as a genuine
  `TM2ComputableInPolyTime` witness. The cycle proof covers exact, partial, and
  repeated divisor cycles rather than appealing to an unchecked arithmetic
  oracle.
- Files changed: `PhdThesisLean/AllDifferentCSPMachine.lean` adds the encoding,
  finite program, exact step simulations, divisibility semantics, runtime
  bound, polynomial witness, and axiom audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` record the padded interface and keep the full corollary
  open.
- Failed/design approaches supplied useful corrections. A standalone binary
  remainder machine was not pursued because it is unnecessary for the checked
  full-input padding invariant and would lengthen the path to prime filtering.
  In the proof, `Nat.strong_induction_on` rejected the Type-valued
  `EvalsToInTime` motive, so the checked definition uses `Nat.strongRecOn`;
  eliminating `Nat.exists_eq_succ_of_ne_zero` into that Type-valued motive was
  also rejected, so positive remainders are decomposed constructively with
  `Nat.pred` and `Nat.succ_pred_eq_of_pos`. No unresolved Lean blocker remains.
- Verification succeeded: targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3105 jobs);
  `git diff --check`; and the project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. The new headline
  `#print axioms` audits report only `propext`, `Classical.choice`, and
  `Quot.sound` (the pair decoder itself uses only `propext`).
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes present in this repository.
- Best next step: build a checked deterministic trial-division primality
  predicate over unary-padded candidates and divisors, then filter/select the
  first prime in the already checked Bertrand interval. Structural production
  of the padded distinct-symbol bound and final compiler composition remain
  separate obligations.

## 2026-08-10 05:28 AEST

- Starting repository commit:
  `a3b36cd28d043651c008cd09130e9b27df2db133` on `main`. The automation began
  with a clean working tree; `git fetch --prune origin` confirmed divergence
  count `0 0`, and local `HEAD`, `origin/main`, and the live remote
  `refs/heads/main` agreed, so no fast-forward was needed. The two commits
  since the preceding CSP run formalise the separate precision-growth queue
  and were preserved unchanged.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` in thesis checkout
  `5294a3754f4987514ed9f03e73658df37a684156`. That checkout retains unrelated
  modifications to `.gitignore` and `todo.md`; this automation did not alter
  them. The proof still requires a genuine polynomial-time whole compiler, so
  `cor:all-different-csp` remains **Partial**.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized at
  `2a95106fdfa11258046ce9457d65536407942def`. Its checked
  `reverseOutput_whole_list` and `fillInput_whole_list` transfer lemmas are
  useful future composition components, but a complete generic composition
  theorem and reusable primality/filtering machine are still absent.
- Chosen increment: the exact executable deterministic trial-division and
  first-prime specification that the next finite-machine pass must realize.
  `trialDivisors` enumerates precisely `[2,n)`, and
  `trialPrime_eq_true_iff` proves that its bounded `List.all` divisibility test
  is equivalent to `Nat.Prime`, including `n = 0,1,2`.
- `trialDivisionPairs` gives the exact unary-padded inputs to the existing
  divisibility machine. Every pair has length at most `2n`, and
  `trialDivisionInputSize_le` bounds their aggregate unary cell count by
  `2 * n * (n - 2)`. This is deliberately recorded as an input-size lemma,
  not misrepresented as a bit-level or machine-runtime theorem.
- `bertrandPrimeCandidates` filters the already checked ordered list
  `[q+1,...,2q]`. `mem_bertrandPrimeCandidates_iff` proves exact membership,
  `pairwise_lt_bertrandPrimeCandidates` proves the survivors remain strictly
  ordered, and `firstBertrandPrime` handles `q = 0` explicitly before taking
  the first survivor for positive `q`.
- Headline declaration:
  `firstBertrandPrime_eq_selectPrimeAbove` proves that this executable
  first-survivor trial-division scan returns exactly the least prime already
  used by the semantic compiler. Consequently the checked prime bounds and
  the existing p-adic minimizer theorems apply without changing the compiled
  objective.
- Files changed: `PhdThesisLean/AllDifferentCSPMachine.lean` adds the trial
  specification, exact semantics, padding bounds, filtered scan, selector
  equality, and axiom audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` record the completed semantic bridge while keeping the
  finite-machine filter and full corollary open.
- Failed proof/API probes supplied useful corrections. Mathlib at the pinned
  revision has no `List.rel_get_of_lt`; the least-head argument is instead a
  checked structural lemma over `List.pairwise_cons`. `Finset.min'_le` takes a
  candidate and membership proof rather than an explicit nonemptiness proof,
  so the selector equality unfolds the positive branch and uses exact filtered
  membership. No blocker remains in this increment.
- Verification succeeded: targeted `lake env lean` checks for
  `AllDifferentCSP.lean`, `AllDifferentCSPEncoding.lean`, and
  `AllDifferentCSPMachine.lean`; full `lake build` (3114 jobs);
  `git diff --check`; and the project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. New `#print axioms` audits for
  `trialPrime_eq_true_iff`, `trialDivisionInputSize_le`,
  `mem_bertrandPrimeCandidates_iff`, and
  `firstBertrandPrime_eq_selectPrimeAbove` report only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes present in this repository.
- Best next step: implement a concrete finite-machine loop that generates the
  padded trial pairs, realizes `trialPrime` with `unaryDvdComputer`, filters
  the ordered Bertrand stream, and emits its first survivor. Keep structural
  CSP bound production and final whole-compiler composition as later,
  separately audited obligations.

## 2026-08-11 05:47 AEST

- Starting repository commit:
  `345c1437a501a7d434cc22448c4368286ea1b74f` on `main`. The automation began
  with a clean working tree; `git fetch --prune origin` confirmed divergence
  count `0 0`, and local `HEAD`, `origin/main`, and the live remote
  `refs/heads/main` agreed, so no fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` in thesis checkout
  `5294a3754f4987514ed9f03e73658df37a684156`. That checkout retains unrelated
  modifications to `.gitignore` and `todo.md`; this automation did not alter
  them. The proof still requires a genuine polynomial-time whole compiler, so
  `cor:all-different-csp` remains **Partial**.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized at
  `516000d`. Its new `MachineComposition.transfer_whole_list` gives a checked
  order-preserving intermediate-stack transfer, but the total composed
  `FinTM2`, multi-step component simulation, and polynomial runtime theorem
  remain pending. It still supplies no reusable trial-filter or prime-scan
  machine.
- Chosen increment: finite-machine production of the complete unary-padded
  trial-division input list for one candidate. `RawUnaryPairList.finEncoding`
  gives the stack-oriented pair stream a checked `Option Bool` alphabet and
  `RawUnaryPairList.decode_encode` proves exact round-trip decoding.
- Headline declarations:
  `trialDivisionPairs_outputsInTime` proves that the concrete six-stack
  `trialDivisionPairComputer` emits exactly
  `[(n,2), ..., (n,n-1)]` in at most `8 * (n + 1)^2` steps from unary `n`.
  The proof explicitly handles the empty `n = 0,1,2` cases, preserves the
  dividend while emitting each delimited pair, increments the unary divisor,
  and clears every non-output stack. `trialDivisionPairsComputableInPolyTime`
  packages this execution as a genuine `TM2ComputableInPolyTime` witness from
  `unaryFinEncodingNat` to `RawUnaryPairList.finEncoding`.
- Files changed: `PhdThesisLean/AllDifferentCSPMachine.lean` adds the checked
  pair-list encoding, concrete finite program, phase simulations, exact list
  semantics, quadratic runtime bound, polynomial witness, and axiom audits.
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` record that padded-pair generation is complete while
  repeated divisibility, Boolean aggregation, candidate filtering/selection,
  structural bound production, and final assembly remain open.
- Failed proof approaches supplied a useful audit correction. The first
  emission proof left exact time normalisation and the unary/pair-encoding
  bridge unresolved; Lean continued elaboration with `sorryAx`, which the new
  headline `#print axioms` audit exposed. The proof was split into checked
  phase-composition lemmas, the time equalities were normalised explicitly
  with `two_mul`, and `unaryEncodeNat_eq_replicate` now connects mathlib's
  unary input to the pair encoder. The final declarations have no `sorryAx`
  dependency.
- Verification succeeded: targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3114 jobs);
  `git diff --check`; and the project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. New `#print axioms` audits for
  `RawUnaryPairList.decode_encode`, `trialPairsFrom_sub_two`,
  `trialDivisionPairs_outputsInTime`, and
  `trialDivisionPairsComputableInPolyTime` report only `propext`,
  `Classical.choice`, and `Quot.sound` (the encoding round trip omits
  `Classical.choice`, and the exact list identity uses only `propext`).
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes present in this repository.
- Best next step: drive `unaryDvdComputer` repeatedly over the checked padded
  pair stream, aggregate its Boolean results into exact `trialPrime`, and then
  use that checked predicate to filter the ordered Bertrand candidates and
  emit the first survivor. Structural production of the unary distinct-symbol
  bound and final compiler composition remain separate later obligations.

## 2026-08-12 05:26 AEST

- Starting repository commit:
  `73b1ffa6bbaf3ae0331b17594a67997959e1c03f` on `main`. The automation began
  with a clean working tree; `git fetch --prune origin` confirmed that local
  `HEAD`, `origin/main`, and the live remote `refs/heads/main` agreed, so no
  fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` in thesis checkout
  `5294a3754f4987514ed9f03e73658df37a684156`. Its unrelated modifications to
  `.gitignore` and `todo.md` were left untouched. The complete corollary still
  requires a genuine polynomial-time whole compiler, including compiler-owned
  prime selection.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized at
  `85c5c181662b2d33eb71b3a22e8a05bd44d2810c`. Its new
  `MachineComposition.compositionMachine` constructs the total finite machine
  for sequential composition and proves one-step component simulations, but
  deliberately supplies no computation or polynomial-runtime theorem yet. It
  therefore cannot discharge this run's repeated prime-test composition
  obligation without additional checked runtime work.
- Chosen increment: the Boolean aggregation pass that follows repeated padded
  divisibility. `RawBoolList.finEncoding` gives the intermediate result stream
  a literal checked Boolean-list encoding; `trialDivisionResults` fixes the
  exact per-pair result contract; and
  `allFalse_trialDivisionResults_eq_true_iff` proves that for every `n ≥ 2`,
  accepting precisely when every divisibility result is false is equivalent to
  `n.Prime`.
- Headline machine declarations: `allFalse_outputsInTime` proves the concrete
  two-stack `allFalseComputer` emits the exact aggregate in at most `s + 1`
  steps for result-list length `s`;
  `allFalseComputableInPolyTime` packages this as a genuine linear
  `TM2ComputableInPolyTime` witness. Empty lists are accepted, as required for
  the prime candidate `n = 2`; the separate lower-bound conjunct in
  `trialPrime_eq_lowerBound_and_allFalse` handles `n = 0,1` faithfully.
- Files changed: `PhdThesisLean/AllDifferentCSPMachine.lean` adds the checked
  result semantics, finite machine, exact execution proof, polynomial witness,
  and axiom audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` record Boolean aggregation as checked while keeping
  `cor:all-different-csp` **Partial**.
- Failed proof shapes supplied useful corrections. The first semantic equality
  omitted parentheses around a Boolean conjunction, so Lean parsed it as a
  proposition-valued conjunction; the corrected statement makes the Boolean
  equality explicit. The first transition proofs also needed function
  extensionality for stack updates, and the output proof needed to normalize
  `encodeBool`'s list `pure` to a singleton before rewriting `haltList`. The
  initial targeted check consequently reported `sorryAx` in the unfinished
  declarations; after these changes, the declarations elaborate with no
  `sorryAx` dependency.
- Verification succeeded: targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3114 jobs);
  `git diff --check`; and a project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. New `#print axioms` audits for
  `allFalse_trialDivisionResults_eq_true_iff`, `allFalse_outputsInTime`, and
  `allFalseComputableInPolyTime` report only `propext`, `Classical.choice`, and
  `Quot.sound`.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes present in this repository.
- Best next step: implement the finite-machine driver that consumes
  `RawUnaryPairList`, invokes the checked divisibility logic for every pair,
  and emits `trialDivisionResults`; then compose that driver with
  `allFalseComputer` and the lower-bound check to realize `trialPrime` before
  filtering the ordered Bertrand candidate stream.

## 2026-08-13 05:42 AEST

- Starting repository commit:
  `167ef534efc7e433372d7d2707bdadde21d21fab` on `main`. The automation began
  with a clean working tree; `git fetch --prune origin` confirmed divergence
  count `0 0`, so no fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` in thesis checkout
  `5294a3754f4987514ed9f03e73658df37a684156`. Its unrelated modifications to
  `.gitignore` and `todo.md` were preserved. The proof still claims a genuine
  polynomial-time compiler-owned prime scan and whole compiler, so
  `cor:all-different-csp` remains **Partial**.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized at
  `41bbee6e21b1d19f397cf8539d47955eab0cc4f4`. Its structural composition
  machine now proves the complete order-preserving transfer under the total
  program, but still has no theorem that the composed machine computes the
  composed function or runs in polynomial time. This increment therefore used
  a concrete checked component lift without editing or importing the sibling.
- Chosen increment: repeated divisibility across the complete padded pair
  stream. `pairDvdComputer` restores each reversed raw field on the existing
  `unaryDvdComputer` input stack, executes that checked program, redirects its
  halt to the next field, and pushes results so their final order matches the
  source pair order.
- Headline declarations: `pairDvd_outputsInTime` proves exact output
  `pairDivisionResults pairs` in at most `17s + 1` steps for actual
  `RawUnaryPairList` encoded length `s`;
  `pairDivisionResultsComputableInPolyTime` packages the concrete finite
  machine as a genuine `TM2ComputableInPolyTime` witness. The proof includes
  empty streams, arbitrary pairs (including zero cases inherited from the
  component checker), exact outer/inner reversal restoration, component-state
  cleanup, and complete result order.
- Size bridge: `RawUnaryPairList.encode_length` counts every padded payload and
  field separator exactly, while `trialDivisionPairStream_length_le` bounds the
  concrete stream for candidate `n` by `(2 * n + 1) * (n - 2)`. Thus the new
  linear driver and the existing quadratic pair generator expose compatible
  checked representations; their machine-level composition remains separate.
- Files changed: `PhdThesisLean/AllDifferentCSPMachine.lean` adds the reusable
  output-preserving divisibility execution, outer driver, simulations, exact
  semantics, runtime and size bounds, polynomial witness, and axiom audits.
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` record the completed standalone repeated-divisibility
  stage without claiming the whole corollary.
- Failed proof/API shapes supplied useful corrections. Generalizing the
  component execution initially passed one extra list to
  `dvd_step_start_positive_zero`. The first iteration simulation used
  `Function.iterate_succ_apply'`, which exposes the last rather than first
  step; `Function.iterate_succ_apply` and a separate `unaryDvd_iterate_none`
  lemma established the needed forward simulation. The raw-separator step also
  required an explicit dependent stack-family extensionality proof. Targeted
  checks exposed temporary `sorryAx` dependencies while these goals were open;
  every such dependency was removed before the final checks.
- Verification succeeded: targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3114 jobs);
  `git diff --check`; and the project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. New `#print axioms` audits for
  `RawUnaryPairList.encode_length`, `trialDivisionPairStream_length_le`,
  `pairDvd_outputsInTime`, and
  `pairDivisionResultsComputableInPolyTime` report only `propext`,
  `Classical.choice`, and `Quot.sound` (the exact encoding-length identity
  omits `Classical.choice`).
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated changes in this repository.
- Best next step: compose `trialDivisionPairsComputableInPolyTime`,
  `pairDivisionResultsComputableInPolyTime`, and
  `allFalseComputableInPolyTime` into a checked `trialPrime` machine (including
  its `n < 2` guard), then use it to filter the ordered Bertrand candidate
  stream and emit the first survivor. Keep CSP structural unary-bound
  production and final whole-compiler assembly as later obligations.

## 2026-08-14 05:32 AEST

- Starting repository commit:
  `59178b816c524eb9f9f4c788d18587d39bd20b74` on `main`. The automation began
  with a clean working tree; `git fetch origin` confirmed divergence count
  `0 0`, so no fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` in thesis checkout
  `5294a3754f4987514ed9f03e73658df37a684156`. Its unrelated modifications to
  `.gitignore` and `todo.md` were preserved. The proof still claims a genuine
  polynomial-time compiler-owned prime scan and whole compiler, so
  `cor:all-different-csp` remains **Partial**.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized at
  `7e59f0b`. Its generic composition development now lifts a complete exact
  first-machine run to the transfer entry, but still has no checked complete
  transfer-plus-second-machine computation or polynomial-runtime theorem. This
  increment therefore used a concrete fused driver without editing or
  importing the sibling.
- Chosen increment: fuse repeated padded divisibility with the Boolean
  no-divisor fold. `pairAllFalseComputer` restores each reversed pair field,
  executes the existing checked `unaryDvdProgram`, immediately consumes its
  one-bit result, and keeps only the conjunction of negated results in finite
  control; the divisibility output stack is empty between fields and is reused
  for the final Boolean.
- Headline declarations:
  `pairAllFalse_outputsInTime` proves exact output
  `allFalseDivisibilityResults pairs` in at most `18s + 1` steps for actual
  `RawUnaryPairList` encoded length `s`, and
  `allFalseDivisibilityResultsComputableInPolyTime` packages the concrete
  machine as a genuine linear `TM2ComputableInPolyTime` witness. The empty
  input returns `true`, as required for candidate `n = 2`.
  `allFalseDivisibilityResults_trialDivisionPairs_eq_true_iff` proves that on
  the exact checked stream `trialDivisionPairs n`, the emitted bit is true
  exactly when `n.Prime` for `n ≥ 2`.
- Files changed: `PhdThesisLean/AllDifferentCSPMachine.lean` adds the fused
  finite machine, component simulation, exact execution/runtime theorem,
  polynomial witness, semantic bridge, and axiom audits.
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` record this completed stage while retaining the
  corollary's Partial status.
- Failed proof shapes supplied useful corrections. Unfolding the fused stack
  wrapper too early prevented the stack-update rewrite, so the proof reused
  the already checked underlying `pairDvdStackContents_update` identity. The
  first Boolean helper again omitted parentheses around a Boolean conjunction,
  causing Lean to elaborate a proposition-valued expression; explicit
  parentheses restored the intended equality and eliminated temporary
  `sorryAx` dependencies. The final time proof initially asked `omega` to
  compare separately simplified raw-stream sums; normalizing the transitive
  bound by addition commutativity avoided that irrelevant arithmetic goal.
- Verification succeeded: targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3114 jobs);
  `git diff --check`; and a project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. New `#print axioms` audits for
  `allFalseDivisibilityResults_trialDivisionPairs_eq_true_iff`,
  `pairAllFalse_outputsInTime`, and
  `allFalseDivisibilityResultsComputableInPolyTime` report only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Ending state before commit: one coherent verified source/status/log
  increment, with no unrelated user changes present in this repository.
- Best next step: compose `trialDivisionPairsComputableInPolyTime` with the
  fused `allFalseDivisibilityResultsComputableInPolyTime` pass to obtain the
  checked unary-candidate primality machine, then filter the ordered Bertrand
  candidate stream and emit its first survivor. Keep CSP structural unary-bound
  production and final whole-compiler assembly as later obligations.

## 2026-08-15 05:58 AEST

- Starting repository commit:
  `ba6032f109fa73b6ab4d5ed5cdcaf7d5f18570e4` on `main`. The automation began
  with a clean working tree; local `HEAD`, `origin/main`, and the live remote
  ref agreed, so no fast-forward was needed.
- Active thesis proof reviewed at
  `../phd-thesis/sudoku-via-padic-regression/body.tex` in thesis checkout
  `5294a3754f4987514ed9f03e73658df37a684156`. Its unrelated modifications to
  `.gitignore` and `todo.md` were preserved. The proof still claims a genuine
  polynomial-time compiler-owned prime scan and whole compiler, so
  `cor:all-different-csp` remains **Partial**.
- Read-only sibling review:
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized at
  `367ff9dac248488d7a7f454d41c36c0b02a7f6c6`. Its checked composition API now
  covers exact left-component execution, order-preserving transfer, and exact
  right-component execution. This repository now pins that exact commit as a
  Lake dependency instead of duplicating the generic composition foundations;
  the sibling repository was not edited.
- Chosen increment: compose `trialDivisionPairComputer` with
  `pairAllFalseComputer`. `unaryCandidatePrimeComputer` generates the complete
  padded trial-pair stream, transfers it in source order with the checked
  generic machinery, and runs the fused divisibility/no-divisor component.
  `unaryCandidatePrime_outputsInTime` proves exact output in at most
  `64 * (n + 1)^2` steps on unary `n`, and
  `unaryCandidatePrimeComputableInPolyTime` packages the construction as a
  genuine `TM2ComputableInPolyTime` witness.
- Semantic boundary: `unaryCandidatePrime_eq_true_iff` proves the emitted bit
  is true exactly when `n.Prime` under `2 <= n`. The machine is deliberately
  candidate-only: its empty divisor list accepts `n = 0, 1`, while every
  actual Bertrand candidate used by the next stage is at least two. The
  lower-bound guard is therefore still listed explicitly as unfinished rather
  than being silently assumed in a full primality claim.
- Composition detail: the generic `compositionMachine` exposes the left
  component's initial state, whereas its completed right phase remains tagged
  with the right component's state and therefore does not directly match
  mathlib's `haltList` state convention. The concrete machine selects the
  right component's reset state externally and proves that the generator's
  first scan step immediately installs the correct left state. Separate exact
  execution lemmas then compose generator, transfer, and right phase without
  changing either component's semantics.
- Failed proof/API shapes supplied useful corrections. Direct use of the
  generic machine's default initial state could not prove equality with the
  final `haltList`; the concrete reset-state alignment and first-step lemma
  resolved that mismatch. The transfer configuration proof also exposed the
  middle-alphabet identity map explicitly before simplification. The runtime
  inequality required separate `n = 0`, `n = 1`, and `n >= 2` cases before the
  checked stream-length bound closed the quadratic estimate.
- Files changed: `lakefile.lean` and `lake-manifest.json` add the exact pinned
  `lean-np-hardness` dependency; `PhdThesisLean/AllDifferentCSPMachine.lean`
  adds the composed machine, exact simulations, semantics, runtime theorem,
  polynomial witness, and axiom audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` record the completed candidate-only composition while
  retaining the corollary's Partial status.
- Verification succeeded: full `lake build` (3121 jobs), including the new
  dependency and machine module; `git diff --check`; and the project
  Lean-source scan for `sorry`, `admit`, project `axiom`, `unsafe`, and
  `proof_wanted`. New `#print axioms` audits for
  `unaryCandidatePrime_eq_true_iff`, `unaryCandidatePrime_outputsInTime`, and
  `unaryCandidatePrimeComputableInPolyTime` report only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Ending state before commit: one coherent verified source, dependency,
  status, and log increment, with no unrelated user changes present in this
  repository.
- Best next step: add the checked `n < 2` guard (or prove and use the generated
  Bertrand-candidate invariant at the machine boundary), then filter the
  ordered candidate stream and emit the first survivor, including the
  `q = 0, 1` cases. CSP structural unary-bound production and final
  whole-compiler assembly remain later obligations.

## 2026-08-16 05:23:21 AEST — discharge the generated-candidate lower bound

- **Starting commit:** `26b2b5ced081673c42753e27a6085e340551846c`;
  the checkout was clean and synchronized with `origin/main`, and a fetch
  confirmed that no fast-forward was needed.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  all-different correspondence in `README.md`, the relevant correctness
  declarations in `AllDifferent.lean` and `FiniteDomainCompiler.lean`, the
  active proof of `cor:all-different-csp`, this journal, and the existing
  candidate/primality machine boundary.
- **Read-only reusable-API review:** sibling `lean-np-hardness` was clean and
  synchronized at `d867de1e06290dc42d8c38f4134e8eb58a774efa`. Its new
  `compositionProgram_complete_run` checks the exact three-phase execution,
  but canonical composed-machine output normalization and the generic
  polynomial-runtime composition theorem remain pending. The pinned dependency
  was therefore left unchanged, and the sibling repository was not edited.
- **Chosen increment:** proved
  `two_le_of_mem_bertrandCandidates`, including the impossible `q = 0` stream
  and the `q = 1` singleton candidate `2`; proved
  `unaryCandidatePrime_eq_trialPrime_of_mem_bertrandCandidates`; and proved
  `filter_unaryCandidatePrime_bertrandCandidates`, which identifies filtering
  the exact enumerator output with the existing guarded semantic prime list.
  The lower-bound guard is now an established producer invariant rather than
  an unimplemented machine stage.
- **Semantic boundary:** this increment does not claim a stream-processing
  filter machine. It proves that the already checked candidate-primality
  machine supplies the correct predicate at every position of the already
  checked Bertrand enumeration, so the next pass may filter and stop at the
  first accepted value without rechecking `2 <= n`.
- **Failed approaches/blockers:** no Lean proof route failed. A separate
  lower-bound machine was rejected as unnecessary after the interval bounds
  discharged the precondition with `omega`; `Bool.eq_iff_iff` and
  `List.filter_congr` then connected the Boolean predicates directly. The
  remaining blocker is the concrete finite-machine candidate filter and
  first-survivor selection, followed by structural unary-bound production and
  whole-compiler composition.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the three
  checked bridge declarations and their axiom audits.
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` record that the separate lower-bound guard is no longer
  open while retaining `cor:all-different-csp` as **Partial**; this journal
  records the run.
- **Verification succeeded:** direct checking with
  `lake env lean PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build`
  (3121 jobs); `git diff --check`; and the project Lean-source scan for
  `sorry`, `admit`, project `axiom`, `unsafe`, and `proof_wanted`. The new
  `#print axioms` audits report only `propext`, `Classical.choice`, and
  `Quot.sound`.
- **Ending state before commit:** one coherent verified source, status, and log
  increment, with no unrelated user changes present in this repository.
- **Best next step:** implement a finite-machine pass over the ordered
  `RawNatList` Bertrand stream that invokes `unaryCandidatePrimeComputer`,
  discards rejected candidates, and emits the first survivor; its semantics
  can now use `filter_unaryCandidatePrime_bertrandCandidates` directly,
  including the explicit `q = 0, 1` conventions.

## 2026-08-17 05:31:45 AEST — generate the native unary candidate stream

- **Starting commit:** `48f79963e763b0f6b9009a3527f235f2feb518db` on
  `main`. The checkout was clean and synchronized with `origin/main`; a fetch
  confirmed divergence count `0 0`, so no fast-forward was needed.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  relevant `README.md` correspondence, `AllDifferent.lean`,
  `FiniteDomainCompiler.lean`, the active proof of `cor:all-different-csp`,
  this journal, and the current candidate/primality machine boundary. The
  thesis checkout remains at `5294a3754f4987514ed9f03e73658df37a684156` with
  unrelated user modifications to `.gitignore` and `todo.md`; neither was
  changed. The proof still claims compiler-owned prime selection and a genuine
  polynomial-time whole compiler, so the corollary remains **Partial**.
- **Read-only reusable-API review:** sibling `lean-np-hardness` was clean and
  synchronized with its live remote at
  `ed4478c09fa26c1146b648e0ab4d32c08bc1d41b`. It now proves canonical
  list-output correctness for `compositionMachine`, but generic polynomial
  runtime composition remains pending. The pinned dependency was left
  unchanged, and the sibling repository was not edited.
- **Chosen increment:** added `RawUnaryNatList.finEncoding`, a checked
  length-prefixed unary-delimited list representation, and the concrete
  `unaryBertrandCandidateComputer`. The producer copies unary `q` into an
  iteration counter and current value, emits the count field, then emits the
  exact ordered semantic list `[q+1, ..., 2q]` in the stack orientation needed
  by a subsequent field driver. This avoids converting the existing binary
  `RawNatList` fields back to unary before invoking
  `unaryCandidatePrimeComputer`; the binary enumerator remains available for
  final objective serialization.
- **Headline declarations:** `unaryBertrandCandidate_outputsInTime` proves
  exact output in at most `6 * (q + 1)^2` steps, including `q = 0` and `q = 1`;
  `unaryBertrandCandidatesComputableInPolyTime` packages the machine as a
  genuine `TM2ComputableInPolyTime` witness; and
  `unaryBertrandCandidateStream_length_le` bounds the complete encoded stream
  by `2 * q^2 + 2 * q + 1` cells. `RawUnaryNatList.encode_length` records its
  exact size as `xs.sum + 2 * xs.length + 1`.
- **Failed proof shapes supplied useful corrections:** the unary parser's
  accumulator proof needed both associativity and commutativity to normalize
  successor addition. Exact `EvalsToInTime.trans` witnesses expose their time
  sums in the library's opposite addition order, so the final composition
  required explicit addition normalization. The stream-size proof initially
  passed the `List.sum_le_card_nsmul` result directly to `nlinarith`; first
  normalizing natural scalar multiplication to `2 * q^2` supplied the needed
  arithmetic fact. No placeholder or project axiom was retained.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the unary
  encoding, concrete finite machine, exact simulations, runtime and size
  theorems, polynomial witness, and axiom audits.
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` record the checked native candidate-stream stage while
  retaining `cor:all-different-csp` as **Partial**; this journal records the
  run.
- **Verification succeeded:** targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3121 jobs);
  `git diff --check`; and a project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. New `#print axioms` audits for
  `RawUnaryNatList.decode_encode`, `RawUnaryNatList.encode_length`,
  `unaryBertrandCandidate_outputsInTime`,
  `unaryBertrandCandidatesComputableInPolyTime`, and
  `unaryBertrandCandidateStream_length_le` report only `propext`,
  `Classical.choice`, and `Quot.sound`; the decoder omits the latter two.
- **Ending state before commit:** one coherent verified source, status, and log
  increment, with no unrelated user changes present in this repository.
- **Best next step:** implement a finite-machine driver over
  `RawUnaryNatList` that restores one unary candidate field, invokes
  `unaryCandidatePrimeComputer`, stops at the first accepted field, and emits
  it. Then compose that driver with `unaryBertrandCandidateComputer` and use
  `filter_unaryCandidatePrime_bertrandCandidates` plus
  `firstBertrandPrime_eq_selectPrimeAbove` for exact selected-prime semantics.

## 2026-08-18 05:51:21 AEST — select the first prime from the unary stream

- **Starting commit:** `1ba0e353b14547e7de2c568bda83f9060d858122` on
  `main`. The checkout was clean; `git fetch --prune origin` confirmed
  divergence count `0 0`, and local `HEAD`, `origin/main`, and the live remote
  ref agreed, so no fast-forward was needed.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  relevant `README.md` correspondence, `AllDifferent.lean`,
  `FiniteDomainCompiler.lean`, the active proof of `cor:all-different-csp`,
  this journal, and the existing unary producer/candidate-primality boundary.
  The thesis checkout remains at
  `5294a3754f4987514ed9f03e73658df37a684156` with unrelated user changes to
  `.gitignore` and `todo.md`; neither was modified. The thesis proof still
  requires a compiler-owned whole polynomial-time construction, so the
  corollary remains **Partial**.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized
  with its live remote at
  `6a40461ad2c84a907d3d3bfd9e0324d30813b1c4`. It now has checked
  function-level composition correctness, but still no generic polynomial
  runtime composition theorem. The pinned dependency was therefore left
  unchanged and the sibling repository was not edited.
- **Chosen increment:** added the concrete `primeSelectorComputer`. The raw
  unary encoding exposes value fields in reverse source order, so stopping at
  the first physically encountered prime would select the wrong endpoint.
  Instead, the driver tests every value with `unaryCandidatePrimeComputer` and
  overwrites its saved unary value on acceptance; scanning largest to smallest
  therefore leaves the first accepted source-order value. One-symbol
  lookahead distinguishes the trailing count field, which is erased from both
  the outer candidate stack and the embedded component input before the
  canonical halt.
- **Headline declarations:** `primeSelector_outputsInTime` proves exact output
  for every checked `RawUnaryNatList`; `primeSelectorComputableInPolyTime`
  packages the driver as a genuine `TM2ComputableInPolyTime` witness with
  bound `80 * (s + 1)^3` in complete encoded stream length `s`.
  `selectUnaryCandidatePrime_bertrandCandidates` and
  `primeSelector_selects_firstBertrandPrime` identify the output on the
  generated Bertrand list with `firstBertrandPrime`, hence with the already
  checked semantic `selectPrimeAbove`, including `q = 0` and `q = 1`.
- **Proof/API corrections:** the first control sketch attempted to halt on the
  first physically read survivor, but inspection of
  `RawUnaryNatList.encode` showed that stack order is reversed; overwrite-on-
  acceptance restored the required least-prime semantics. The count cleanup
  initially erased only the outer copy and could not reach `haltList`; the
  final program erases the duplicated component input in lockstep. Dependent
  stack updates required explicit extensional lemmas, and
  `EvalsToInTime.trans` exposes bounds as `m₂ + m₁`, so intermediate runtime
  witnesses were normalized with checked monotonicity lemmas. No placeholder
  or project axiom remains.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the
  semantic selector, concrete finite machine, component lift, exact execution
  proofs, cubic wire-length bound, polynomial witness, Bertrand bridge, and
  axiom audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` record the completed selector stage while retaining the
  corollary's **Partial** status; this entry records the run.
- **Verification succeeded:** targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3121 jobs);
  `git diff --check`; and a project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. New `#print axioms` audits for
  `selectUnaryCandidatePrime_bertrandCandidates`,
  `primeSelector_outputsInTime`, `primeSelectorComputableInPolyTime`, and
  `primeSelector_selects_firstBertrandPrime` report only `propext`,
  `Classical.choice`, and `Quot.sound`.
- **Ending state before commit:** one source/status/log increment in this
  repository, with the thesis checkout's unrelated work preserved.
- **Best next step:** compose `unaryBertrandCandidateComputer` with
  `primeSelectorComputer` and prove the combined unary-`q` machine emits
  `selectPrimeAbove q` in polynomial time; then construct the structural CSP
  pass that produces the unary distinct-symbol bound and assemble the full
  compiler.

## 2026-08-19 05:32:53 AEST — compose compiler-owned prime selection

- **Starting commit:** `8c4e5b8173ca4cd229883cd8e92c66af396c32bf` on
  `main`. The checkout was clean; `git fetch --prune origin` confirmed
  divergence count `0 0`, and local `HEAD`, `origin/main`, and the live remote
  ref agreed, so no fast-forward was needed.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  relevant `README.md` correspondence, `AllDifferent.lean`,
  `FiniteDomainCompiler.lean`, the active proof of `cor:all-different-csp`,
  this journal, and the unary producer/selector boundary. The thesis checkout
  remains at `5294a3754f4987514ed9f03e73658df37a684156` with unrelated user
  changes to `.gitignore` and `todo.md`; neither was modified. The corollary
  remains **Partial** because no machine yet constructs the structural bound
  or emits the complete encoded objective from a runtime CSP.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized
  with its live remote at
  `020763e0a494befbe2e032580945e31c57c6b6ef`. It now proves an output-length
  consequence for polynomial-time machines, but still does not supply generic
  polynomial-runtime composition. The project therefore retained its pinned
  dependency `367ff9dac248488d7a7f454d41c36c0b02a7f6c6` and reused that version's
  exact left-run, order-preserving transfer, and right-run APIs; the sibling
  repository was not edited.
- **Chosen increment:** added `selectedPrimeComputer`, the concrete sequential
  composition of `unaryBertrandCandidateComputer` and
  `primeSelectorComputer`. It consumes unary `q`, generates the complete
  checked unary Bertrand stream, transfers it in source order, runs the
  first-survivor selector, and emits exactly `selectPrimeAbove q`, including
  the explicit `q = 0,1` conventions.
- **Headline declarations:** `selectedPrime_outputsInTime` proves the exact
  selected-prime output in at most `1000 * (q + 1)^6` steps. The bound combines
  the quadratic producer/stream-size theorem with the selector's cubic bound
  in complete stream length. `selectedPrimeComputableInPolyTime` packages the
  composed finite machine as a genuine `TM2ComputableInPolyTime` witness from
  unary naturals to unary naturals.
- **Failed proof shapes supplied useful corrections:** directly unfolding the
  selector's nested component stacks left dependent `Function.update` casts;
  splitting only on the canonical input-stack index and unfolding `initList`
  resolved them without a component-specific axiom. The first low-order
  runtime estimate incorrectly tried to bound `14t + 4` by `14t^3`; retaining
  the constant term gives the checked `18t^3` bound and leaves ample room in
  the stated coefficient `1000`. Intermediate unresolved goals appeared as
  `sorryAx` in the audit output, and the final successful audit confirms that
  dependency is absent.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the
  component auxiliaries, concrete composed machine, exact three-stage
  simulations, degree-six runtime proof, polynomial witness, and axiom audits.
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` now record that producer-selector runtime composition is
  complete while preserving the corollary's **Partial** status; this entry
  records the run.
- **Verification succeeded:** targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3121 jobs);
  `git diff --check`; and a project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. New `#print axioms` audits for
  `selectedPrime_outputsInTime` and
  `selectedPrimeComputableInPolyTime` report only `propext`,
  `Classical.choice`, and `Quot.sound`.
- **Ending state before commit:** one coherent verified source, status, and log
  increment, with no unrelated user changes present in this repository.
- **Best next step:** define a runtime structural scan bound from the explicit
  domain occurrence stream, prove `symbolCount` is at most that unary bound
  and the bound is at most the encoded CSP length, then compose
  `selectedPrimeComputer` with that producer. This can select a prime above a
  checked upper bound without requiring the machine to deduplicate symbols;
  the supplied-prime semantic theorem already needs only `symbolCount < p`.

## 2026-08-20 05:30:24 AEST — select the runtime prime above domain occurrences

- **Starting commit:** `3ac912068688fb3ad70492806875c7229155bc3a` on
  `main`. The checkout was clean at the start; `git fetch --prune origin`
  confirmed divergence count `0 0`, and the live remote ref matched, so no
  fast-forward was needed.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  relevant `README.md` correspondence, `AllDifferent.lean`,
  `FiniteDomainCompiler.lean`, the active proof of
  `cor:all-different-csp`, this journal, and the current encoding/machine
  boundary. The thesis checkout remains at
  `5294a3754f4987514ed9f03e73658df37a684156` with unrelated user changes to
  `.gitignore` and `todo.md`; neither was changed. The corollary remains
  **Partial** because structural row emission and a whole-compiler machine are
  still absent.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized
  with its live remote at
  `527e16c1d0b5616a3e388c907a12added116806a`. Its new
  `MachineComposition.compositionComputableInPolyTime` theorem supplies the
  generic polynomial-time sequential composition previously missing. This
  project remains pinned at `367ff9dac248488d7a7f454d41c36c0b02a7f6c6`;
  the dependency was not changed because this increment did not yet compose a
  new machine, and the sibling repository was not edited.
- **Chosen increment:** aligned the semantic runtime compiler with an easily
  machine-produced upper bound. `RuntimeSystem.domainEntryPrime` selects a
  prime above the explicit domain-entry count. The checked chain
  `symbolCount_le_domainEntryCount` and
  `symbolCount_lt_domainEntryPrime` proves that this prime is large enough for
  canonical ranks without deduplicating arbitrary input symbols; the existing
  `domainEntryCount_le_encodedSize` theorem keeps the unary bound within the
  actual input length, including empty and singleton cases.
- **Headline declarations:** `ExplicitSystem.compileObjectiveAt` places the
  prime-independent canonical row list under any checked prime header.
  `compileObjectiveAt_allDifferent_correctness` and its satisfiable
  specialization transfer the exact supplied-prime semantics to that finite
  output. `compileUsingDomainEntryBound` erases the dependent output to the
  runtime encoding;
  `compileUsingDomainEntryBound_allDifferent_correctness` and
  `compileUsingDomainEntryBound_globalMin_iff_satisfies_of_satisfiable` prove
  exact minimum-conflict and satisfiable-case semantics at the new compiler
  prime. `compileUsingDomainEntryBound_encodedSize_le_quartic` proves the full
  encoded output, including its larger prime header and every delimiter,
  remains at most `64 * (s + 1)^4` bits.
- **Proof/API corrections:** an initial theorem statement indexed the p-adic
  parameter type by `(C.compileObjectiveAt p).prime`; elaboration could not
  synthesize `Fact (C.compileObjectiveAt p).prime.Prime` before reducing that
  projection. Stating the semantic theorem over `p` and separately proving
  `compileObjectiveAt_prime` preserves the exact header claim and resolves the
  typeclass boundary. The first downstream direct-Lean check also saw the old
  imported `.olean`; rebuilding `PhdThesisLean.AllDifferentCSP` through Lake
  exposed the new API. No placeholder or project axiom remains.
- **Files changed:** `PhdThesisLean/AllDifferentCSP.lean` adds the arbitrary-
  prime finite-output interface and semantic theorems.
  `PhdThesisLean/AllDifferentCSPEncoding.lean` adds the domain-entry-bound
  prime, runtime output, exact semantics, and complete quartic bound.
  `PhdThesisLean/AllDifferentCSPMachine.lean`, `README.md`, and
  `THEOREM_STATUS.md` record the shortened structural target while retaining
  **Partial** status; this entry records the run.
- **Verification succeeded:** targeted `lake build
  PhdThesisLean.AllDifferentCSP PhdThesisLean.AllDifferentCSPEncoding`; full
  `lake build` (3121 jobs); `git diff --check`; and a project Lean-source scan
  for `sorry`, `admit`, project `axiom`, `unsafe`, and `proof_wanted`. New
  `#print axioms` audits report only `propext`, `Classical.choice`, and
  `Quot.sound`.
- **Ending state before commit:** one coherent verified source, status, and log
  increment, with the thesis checkout's unrelated work preserved.
- **Best next step:** build a finite-machine pass from
  `RuntimeSystem.finEncoding` to unary `domainEntryCount`, using the existing
  raw nested-list traversal to count only domain value occurrences. Then pin
  and use the sibling's checked generic polynomial-time composition API to
  feed that result to `selectedPrimeComputableInPolyTime`, before implementing
  canonical row emission.

## 2026-08-21 05:37:41 AEST — extract and compose the runtime occurrence bound

- **Starting commit:** `ead69c2234feea747dbde7dc2cd36ee159f50bb9` on
  `main`. The working tree was clean; `git fetch --prune origin` and
  `git ls-remote` confirmed that local `HEAD`, `origin/main`, and the live
  remote ref agreed, so no fast-forward was needed. The intervening Palomar
  README commit was unrelated and preserved.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  relevant `README.md` correspondence, `AllDifferent.lean`,
  `FiniteDomainCompiler.lean`, the active proof of
  `cor:all-different-csp`, this journal, and the current encoding/machine
  boundary. The thesis checkout remains at
  `5294a3754f4987514ed9f03e73658df37a684156` with unrelated user changes to
  `.gitignore` and `todo.md`; neither was changed. The corollary remains
  **Partial** because no finite machine yet emits the canonical relabelled,
  deduplicated objective rows or assembles the complete compiler.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized
  with its live remote at
  `b28f357bc55b7e822a6585e2cfbe44300872cc09`. Its checked generic
  `MachineComposition.compositionComputableInPolyTime` theorem was available
  from commit `527e16c1d0b5616a3e388c907a12added116806a`. This project now pins that
  exact checked foundation revision; the sibling repository was not edited.
- **Chosen increment and representation boundary:** added
  `RuntimeCompilerInput.finEncoding`, a Boolean compiler-facing encoding that
  prefixes the existing compact nested-list payload with the explicit
  `domainEntryCount` in unary. `decode` recomputes and checks the count after
  decoding the payload, so the header is verified redundancy rather than a
  supplied semantic assumption. `encode_length` and `encode_length_le` prove
  exact length and at-most-linear overhead, and
  `compileUsingDomainEntryBound_encodedSize_le_compilerInput_quartic` retains
  the complete quartic output bound against the actual compiler input. A
  separate transducer would be needed to transfer the runtime result back to
  the smaller header-free `RuntimeSystem.finEncoding`; that representation
  theorem is not claimed here.
- **Headline machine declarations:** `domainEntryCountComputer` is a concrete
  two-stack finite machine that copies the checked unary header, consumes the
  compact payload, and halts with exactly unary `domainEntryCount`.
  `domainEntryCount_outputsInTime` proves the exact bound `s + 1` for complete
  compiler-input length `s`, and
  `domainEntryCountComputableInPolyTime` packages the linear polynomial
  witness. `runtimeDomainEntryPrimeComputableInPolyTime` uses the newly pinned
  generic composition theorem with `selectedPrimeComputableInPolyTime` and
  computes exactly `RuntimeSystem.domainEntryPrime`, the same prime used by
  `compileUsingDomainEntryBound` and its semantic correctness theorems.
- **Dependency migration and failed proof shapes:** after repinning, a direct
  source check first found the new runtime-composition `.olean` absent; a
  targeted dependency build supplied it. The newer checked composition
  dispatcher canonicalizes the composed machine's initial state at both entry
  and halt, so the two older local `initialState := rightState ...`
  workarounds no longer matched their halt configurations. Removing those
  overrides and their now-obsolete one-step state bridges restored the
  existing candidate-prime and selected-prime exact-runtime proofs. The first
  header-length proof also needed explicit additive normalization and the
  named `domainEntryCount_le_encodedSize` inequality. All intermediate
  `sorryAx` dependencies disappeared in the successful build.
- **Files changed:** `AllDifferentCSPEncoding.lean` adds the compiler input,
  decoder check, length bounds, and compiler-input quartic theorem;
  `AllDifferentCSPMachine.lean` adds the exact extractor and composed runtime
  prime theorem and aligns the older local compositions with the checked
  dependency semantics; `lakefile.lean` and `lake-manifest.json` update the
  exact foundation pin. `AllDifferentCSP.lean`, `README.md`, and
  `THEOREM_STATUS.md` record the representation boundary and retain
  **Partial** status; this entry records the run.
- **Verification succeeded:** targeted builds of
  `PhdThesisLean.AllDifferentCSPEncoding` and
  `PhdThesisLean.AllDifferentCSPMachine`; full `lake build` (3123 jobs);
  `git diff --check`; and a tracked Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. New `#print axioms` audits for
  the compiler-input decoder/size theorem, exact occurrence extractor,
  polynomial occurrence computation, composed runtime prime, and compiler-
  input quartic bound report only `propext`, `Classical.choice`, and
  `Quot.sound`.
- **Ending state before commit:** one coherent verified encoding, finite-
  machine, foundation-pin, status, and log increment; the thesis checkout's
  unrelated work remains untouched.
- **Best next step:** construct the first structural emission pass over
  `RuntimeCompilerInput.finEncoding`: preserve the compact payload after the
  unary header, emit canonical relabelled pin rows and deduplicated primal
  edges in the already checked `RuntimeObjective` syntax, and keep its runtime
  proof separate from the now-complete compiler-input prime-selection pass.

## 2026-08-22 05:25:06 AEST — preserve and expose the runtime CSP payload

- **Starting commit:** `925cef25ec86143cf5a6738d11853c393f1ad527` on
  `main`. The working tree was clean; local `HEAD`, `origin/main`, and the live
  remote ref agreed, so no fast-forward was needed.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  relevant `README.md` correspondence, `AllDifferent.lean`,
  `FiniteDomainCompiler.lean`, the active proof of
  `cor:all-different-csp`, this journal, and the current runtime encoding and
  machine boundary. The thesis checkout remains at
  `5294a3754f4987514ed9f03e73658df37a684156` with unrelated user changes to
  `.gitignore` and `todo.md`; neither was changed. The corollary remains
  **Partial** because canonical relabelling, primal-edge deduplication, encoded
  objective emission, and final whole-compiler assembly are still absent.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized
  with its live remote at
  `7ede17421d2b7213417187e933dc9e8d8d4fdc96`. Its checked generic
  `MachineComposition.compositionComputableInPolyTime` API remains the right
  assembly primitive. This project stays pinned at the already checked
  foundation revision `527e16c1d0b5616a3e388c907a12added116806a`; the sibling
  repository was not edited.
- **Chosen increment:** added `compilerPayloadComputer`, a concrete
  three-stack finite machine that discards exactly the decoder-checked unary
  occurrence header, reverses the compact Boolean payload onto scratch, and
  restores the payload byte-for-byte in its original order. This supplies the
  previously missing preservation path from the actual compiler input to the
  compact structural encoding.
- **Headline declarations:** `compilerPayload_outputsInTime` proves exact
  compact-payload output in at most `2s+1` steps for complete compiler-input
  length `s`; `compilerPayloadComputableInPolyTime` packages the pass as a
  genuine linear-time encoding transducer. The specialization
  `runtimeSystemUnframedComputableInPolyTime` exposes the semantic
  `RuntimeSystem.toNatLists` payload through the existing checked raw-field
  traversal, and `runtimeCompilerRawFieldsComputableInPolyTime` composes both
  passes using the pinned generic composition theorem. Its exact output is the
  outer length, every inner length, and every natural value field of the full
  runtime CSP.
- **Proof and representation details:** the payload cannot be pushed directly
  from the input stack to the output stack because that would reverse its bit
  order. The checked machine therefore uses a scratch-stack reversal followed
  by restoration. The direct proof compiled without a failed Lean approach;
  no new encoding header, semantic assumption, placeholder, or project axiom
  was introduced.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the
  payload transducer, exact execution proofs, polynomial witnesses,
  composition, and axiom audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` record the completed raw-structural-input boundary while
  retaining **Partial** status; this entry records the run.
- **Verification succeeded:** targeted `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; full `lake build` (3123 jobs);
  `git diff --check`; and a project Lean-source scan for `sorry`, `admit`,
  project `axiom`, `unsafe`, and `proof_wanted`. New `#print axioms` audits for
  `compilerPayload_outputsInTime`,
  `compilerPayloadComputableInPolyTime`,
  `runtimeSystemUnframedComputableInPolyTime`, and
  `runtimeCompilerRawFieldsComputableInPolyTime` report only `propext`,
  `Classical.choice`, and `Quot.sound`.
- **Ending state before commit:** one coherent verified finite-machine,
  documentation, status, and log increment, with unrelated work in the thesis
  checkout preserved.
- **Best next step:** consume the checked raw `RuntimeSystem.toNatLists` field
  stream to emit the variable-count header and a tagged domain-occurrence
  stream while preserving the scope fields. That provides the concrete input
  for canonical equality-preserving relabelling before pin-row emission and
  primal-edge deduplication.

## 2026-08-23 05:26:18 AEST — specify the tagged structural compiler view

- **Starting commit:** `832eccf126b9c965f22e17848845c77faed45d32` on
  `main`. The working tree was clean; `git fetch --prune origin` confirmed
  divergence count `0 0`, and local `HEAD`, `origin/main`, and the live remote
  ref agreed, so no fast-forward was needed.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  relevant `README.md` correspondence, `AllDifferent.lean`,
  `FiniteDomainCompiler.lean`, the active proof of
  `cor:all-different-csp`, this journal, and the runtime encoding/machine
  boundary. The thesis checkout remains at
  `5294a3754f4987514ed9f03e73658df37a684156` with unrelated user changes to
  `.gitignore` and `todo.md`; neither was changed. The corollary remains
  **Partial** because no finite machine yet emits the new structural target,
  and canonical relabelling, primal-edge deduplication, row emission, and final
  assembly remain.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized
  with its live remote at
  `850af1c4024e585c7fa1893c489028cf90219621`. The commits after this project's
  pinned `527e16c1d0b5616a3e388c907a12added116806a` add general encoded-language,
  `P`, and verifier-based `NP` declarations, but no structural-stream
  transducer needed here. The sibling repository and dependency pin were not
  changed.
- **Chosen increment:** defined the exact finite target for the next structural
  machine rather than leaving its output layout informal.
  `RuntimeStructuralRecord` uses tag `0` for a three-field domain occurrence
  `(variable index, original value)` and tag `1` for an intact scope.
  `RuntimeStructuralView` retains a separate variable-count header, so zero
  variables and empty domains remain explicit even though domain values are
  flattened.
- **Checked declarations:** `ofRuntimeSystem_domainOccurrences` proves that
  every explicitly listed domain entry is emitted once, in original order and
  without deduplication; `indexedDomainOccurrences_values` proves the value
  projection is exactly the flattened original domains;
  `indexedDomainOccurrences_variable_lt` proves every attached variable index
  is in range; `ofRuntimeSystem_scopes` recovers the scope stream verbatim;
  the occurrence and record length lemmas give exact counts.
  `RuntimeStructuralView.finEncoding`, `ofNatLists_toNatLists`, and
  `encodedSize_eq_wireSize` provide a checked Boolean encoding and exact wire
  length.
- **Failed approaches and corrections:** the first direct check exposed that
  constructor binders named `variable`/`variables` conflict with current Lean
  parser syntax; they were renamed to `index`/`entries`. A first `zipIdx`-based
  induction changed the tail's starting index from `0` to `1`, so the induction
  hypothesis did not apply. Replacing it with the executable
  `indexedDomainOccurrencesFrom start` definition made index shifts explicit
  and yielded the range, value-order, and length proofs. The `filterMap` and
  `mapM` round-trip goals then required direct list inductions rather than
  relying on broad simplification. No placeholder remains.
- **Files changed:** `PhdThesisLean/AllDifferentCSPEncoding.lean` adds the
  tagged structural syntax, executable conversion, projections, correctness
  lemmas, checked encoding, wire-size identity, and axiom audits.
  `PhdThesisLean/AllDifferentCSPMachine.lean`, `README.md`, and
  `THEOREM_STATUS.md` record this exact target while retaining **Partial**
  status; this entry records the run.
- **Verification succeeded:** `lake env lean
  PhdThesisLean/AllDifferentCSPEncoding.lean`; targeted `lake build
  PhdThesisLean.AllDifferentCSPEncoding
  PhdThesisLean.AllDifferentCSPMachine` (3100 jobs); full `lake build` (3123
  jobs); `git diff --check`; and a project Lean-source scan for `sorry`,
  `admit`, project `axiom`, `unsafe`, and `proof_wanted`. New `#print axioms`
  audits report only `propext`, `Classical.choice`, and `Quot.sound`.
- **Ending state before commit:** one coherent verified encoding,
  correspondence, status, and log increment; unrelated thesis work remains
  untouched.
- **Best next step:** implement a finite-machine transducer from the checked
  raw `RuntimeSystem.toNatLists` fields to
  `RuntimeStructuralView.finEncoding`, with a polynomial bound in the complete
  compiler-input length. Then canonicalise the occurrence values while
  retaining their variable tags before emitting pin rows.

## 2026-08-24 05:22:22 AEST — frame the raw tagged structural target

- **Starting commit:** `9ac73e94eca35483d26eb52f60e99171a447a8ce` on
  `main`. The working tree was clean; `git fetch --prune origin` confirmed
  divergence count `0 0`, and local `HEAD`, `origin/main`, and the live remote
  ref agreed, so no fast-forward was needed.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  relevant `README.md` correspondence, `AllDifferent.lean`,
  `FiniteDomainCompiler.lean`, the active proof of
  `cor:all-different-csp`, this journal, and the runtime encoding and machine
  boundary. The thesis checkout remains at
  `5294a3754f4987514ed9f03e73658df37a684156` with unrelated user changes to
  `.gitignore` and `todo.md`; neither was changed. The corollary remains
  **Partial** because the raw structural producer, canonical relabelling,
  primal-edge deduplication, objective emission, and final compiler assembly
  are still absent.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized
  with its live remote at
  `e416760763f22b4dba5ef2f6c92b55cd47d7447a`. Its commits after this
  project's pinned `527e16c1d0b5616a3e388c907a12added116806a` extend the
  encoded complexity-class layer but add no structural-stream transducer. The
  sibling repository and dependency pin were not changed.
- **Chosen increment:** separated structural emission from canonical Boolean
  serialization. `RuntimeStructuralView.rawFinEncoding` is a checked
  stack-oriented raw-field encoding of the exact tagged structural target.
  It covers the variable-count header, every record field, empty lists, and
  zero-variable views through the general nested-list representation.
- **Headline finite-machine declarations:**
  `nestedListFrame_outputsInTime` generalizes the existing serializer proof
  from one natural list to every raw nested-list field stream and proves exact
  Boolean output in at most three times the raw input length.
  `runtimeStructuralViewFramingComputableInPolyTime` packages that same
  concrete finite machine as a linear-time transducer from the new raw
  structural encoding to `RuntimeStructuralView.finEncoding`. The next
  structural producer can therefore target the simpler raw contract and
  compose with this checked bridge.
- **Failed approach and correction:** the first decoder definition used an
  unqualified `ofNatLists` inside the new machine-local
  `RuntimeStructuralView` namespace. Lean reported `Unknown identifier
  ofNatLists`, left the round-trip goal unsolved, and the temporary declaration
  therefore audited with `sorryAx`. Qualifying
  `AllDifferentCSPEncoding.RuntimeStructuralView.ofNatLists` resolved the
  namespace boundary; the successful direct check and final audits contain no
  `sorryAx`.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the raw
  checked encoding, generalized exact execution theorem, polynomial-time
  wrapper, and axiom audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` record the new serialization boundary while retaining
  **Partial** status; this entry records the run.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; targeted `lake build
  PhdThesisLean.AllDifferentCSPMachine` (3100 jobs); full `lake build` (3123
  jobs); `git diff --check`; and project Lean-source scans for `sorry`,
  `admit`, project `axiom`, `unsafe`, and `proof_wanted`. New `#print axioms`
  audits for `RuntimeStructuralView.rawFinEncoding`,
  `nestedListFrame_outputsInTime`, and
  `runtimeStructuralViewFramingComputableInPolyTime` report only `propext`,
  `Classical.choice`, and `Quot.sound`.
- **Ending state before commit:** one coherent verified finite-machine,
  correspondence, status, and log increment; unrelated thesis work remains
  untouched.
- **Best next step:** implement a finite-machine pass from
  `runtimeCompilerRawFieldsComputableInPolyTime` to
  `RuntimeStructuralView.rawFinEncoding`, proving that it emits exactly
  `RuntimeStructuralView.ofRuntimeSystem`; then compose it with the new linear
  framing bridge before canonicalizing occurrence values with their variable
  tags intact.

## 2026-08-25 05:27:19 AEST — normalize runtime fields to semantic source order

- **Starting commit:** `eb2b43b1bc0a3a90d6db25f4c5c0d0809da39316` on
  `main`. The working tree was clean; `git fetch --prune origin` and a live
  `git ls-remote` lookup confirmed that local `HEAD`, `origin/main`, upstream,
  and the live remote ref agreed, so no fast-forward was needed.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  relevant `README.md` correspondence, `AllDifferent.lean`,
  `FiniteDomainCompiler.lean`, the active proof of
  `cor:all-different-csp`, this journal, and the current encoding/machine
  boundary. The thesis checkout remains at
  `5294a3754f4987514ed9f03e73658df37a684156` with unrelated user changes to
  `.gitignore` and `todo.md`; neither was changed. The corollary remains
  **Partial** because tagged structural emission, canonical relabelling,
  primal-edge deduplication, objective-row emission, and final assembly are
  still absent.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized
  with its live remote at
  `744c3b4d001012be016c98f0691468c37ce20b7c`. Its newer encoded-complexity
  declarations and the pinned generic composition theorem remain available,
  but it has no checked structural-list transducer to reuse. The sibling
  repository and this project's existing dependency pin were not changed.
- **Chosen increment and representation boundary:** added
  `SourceOrderRawNatLists.finEncoding`, a checked encoding of the same nested
  natural lists as `RawNatLists`, but with fields in semantic source order.
  `encode_eq_payloads` proves that the outer length and every inner length/value
  field occur in the `RawNatLists.payloads` order, with a leading delimiter and
  canonical least-significant-bit-first payload. This is the order needed to
  see the compact CSP's outer length and domain-count separator before its
  domains and scopes.
- **Headline finite-machine declarations:** `sourceOrderRawFieldComputer` is a
  concrete two-stack finite machine that reverses the complete stack-oriented
  stream. `sourceOrderRawFields_outputsInTime` proves exact source-order output
  in `s+1` steps for raw input length `s`, and
  `sourceOrderRawFieldsComputableInPolyTime` packages the linear polynomial
  witness. `runtimeCompilerSourceOrderFieldsComputableInPolyTime` composes this
  pass with `runtimeCompilerRawFieldsComputableInPolyTime`, so the actual
  checked compiler input now yields `RuntimeSystem.toNatLists` in this
  source-order encoding.
- **Failed proof shapes and corrections:** an exploratory proof named a
  nonexistent `List.flatMap_congr_left`; after rewriting by
  `List.reverse_flatMap`, ordinary simplification proved the exact segment
  identity. Lean also could not infer `Fintype` through the reducible dependent
  stack-alphabet definition for the machine's input stack; supplying the
  explicit `show Fintype (Option Bool) from inferInstance` witness resolved the
  boundary. No placeholder or project axiom remains.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the
  checked encoding, exact stream identity, finite machine, exact runtime proof,
  polynomial wrapper, compiler-input composition, and axiom audits.
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` synchronize the new boundary while retaining
  **Partial** status; this entry records the run.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; targeted `lake build
  PhdThesisLean.AllDifferentCSPMachine` (3100 jobs); full `lake build` (3123
  jobs); `git diff --check`; and a tracked project Lean-source scan for
  `sorry`, `admit`, project `axiom`, `unsafe`, and `proof_wanted`. New
  `#print axioms` audits report only `propext`, `Classical.choice`, and
  `Quot.sound`.
- **Ending state before commit:** one coherent verified finite-machine,
  correspondence, status, and log increment; unrelated thesis work remains
  untouched.
- **Best next step:** consume `SourceOrderRawNatLists.finEncoding` with a
  finite structural emitter. It should stage transformed records while
  counting them, attach the current domain index to every value occurrence,
  copy scopes under tag `1`, emit the exact outer record count, and prove the
  result is `RuntimeStructuralView.ofRuntimeSystem` under
  `RuntimeStructuralView.rawFinEncoding`; then compose with the checked framing
  bridge.

## 2026-08-26 05:31:35 AEST — check canonical binary predecessor

- **Starting state:** clean synchronized `main` at
  `6d13b55f5bcd7eabe92844788a295828728b7b3f`. A fresh fetch and live
  `ls-remote` check confirmed that local `HEAD`, `origin/main`, upstream, and
  the live remote ref agreed, so no fast-forward was needed.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  relevant `README.md` correspondence, `AllDifferent.lean`,
  `FiniteDomainCompiler.lean`, the active proof of
  `cor:all-different-csp`, this journal, and the current encoding/machine
  boundary. The thesis checkout remains at
  `5294a3754f4987514ed9f03e73658df37a684156`; its unrelated changes to
  `.gitignore`, `bibfile.bib`, `sudoku-via-padic-regression/body.tex`,
  `sudoku-via-padic-regression/integration-notes-2026-07-29.md`, `todo.md`,
  and two untracked CSP projection images were preserved. The corollary
  remains **Partial**.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean, synchronized with
  its live remote, and had advanced to
  `1c0b1ce11276cbf9fa4af98b1693aec4db6e32ac`. Its checked composition APIs
  remain available, but a search of it and mathlib found no finite-machine
  canonical binary predecessor to reuse. The sibling repository and this
  project's dependency pin were not changed.
- **Chosen increment and exact need:** the source-order structural parser must
  count down both the remaining domain lists and the remaining values in each
  domain or scope. The repository already checked binary successor,
  comparison, and addition, but had no canonical predecessor. This run added
  the missing finite primitive instead of starting the larger record-staging
  loop with an unproved counter operation.
- **Headline declarations:** `binaryPredBits_encodeNat` proves that the
  executable bit transformation sends mathlib's canonical `encodeNat n` to
  `encodeNat (Nat.pred n)`. `binaryPredComputer` is a concrete three-stack
  finite machine with borrow, leading-zero inspection, suffix-copy, and
  reversal phases. `binaryPred_outputsInTime` proves exact output on every bit
  word in at most `2s + 3` steps, and
  `binaryPredComputableInPolyTime` packages saturated natural predecessor
  under mathlib's standard `FinEncoding`. Zero, one, powers of two, arbitrary
  borrow chains, and malformed all-zero words are covered by the general
  bit-level machine theorem; canonical inputs produce canonical outputs.
- **Failed proof shapes and corrections:** the first `borrow` step proof left
  a dependent-stack `Function.update` equality unresolved; an explicit
  extensional case split on the three stack indices closed it. The composed
  true-bit branch initially differed only by reassociation of its exact time
  expression, and the preparatory-time bound was not discharged by
  simplification alone; normalizing natural addition and using `omega` after
  unfolding the cases resolved both. No placeholder or project axiom remains.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the
  executable predecessor, finite program, exact executions, linear bound,
  polynomial wrapper, and three axiom audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` synchronize the new runtime boundary while retaining
  **Partial** status; this entry records the run.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; targeted `lake build
  PhdThesisLean.AllDifferentCSPMachine` (3100 jobs); full `lake build` (3123
  jobs); `git diff --check`; and a tracked project Lean-source scan for
  `sorry`, `admit`, project `axiom`, `unsafe`, and `proof_wanted`. The new
  `#print axioms` audits report only `propext`, `Classical.choice`, and
  `Quot.sound`.
- **Ending state before commit:** one coherent verified finite-machine,
  correspondence, status, and log increment; unrelated thesis and sibling
  work remains untouched.
- **Best next step:** implement the source-order structural emitter's parser
  and staging loop using `binaryPredBits` for domain/list countdowns and
  `binarySuccBits` for current indices and the emitted-record count. It should
  attach the current domain index to every value occurrence, preserve empty
  and singleton lists, copy each scope under tag `1`, emit the exact outer
  record count, prove exact `RuntimeStructuralView.ofRuntimeSystem` output
  under `RuntimeStructuralView.rawFinEncoding`, and compose with the checked
  framing bridge.

## 2026-08-27 05:35:59 AEST — bound the tagged structural encoding by input bits

- **Starting state:** clean synchronized `main` at
  `71b61e0991f19a44acf996baa06e73a07f6f7d05`. A fresh fetch and live
  `ls-remote` check confirmed that local `HEAD`, `origin/main`, upstream, and
  the live remote ref agreed, so no fast-forward was needed.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  relevant `README.md` correspondence, `AllDifferent.lean`,
  `FiniteDomainCompiler.lean`, the active proof of
  `cor:all-different-csp`, this journal, and the current encoding/machine
  boundary. The thesis checkout is at
  `381523a9a4fb2516555c159e17cc92315ab4b29f` with unrelated modified and
  untracked files; all were preserved. The corollary remains **Partial**.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean on synchronized
  `main` at `9ee16bb006e04c1ac049f2a67bff5bb5ce1e6c10`. Its checked composition
  and pair-splitting APIs remain available, but it has no structural-stream
  emitter or bit-size theorem that subsumes this target. The sibling repository
  and this project's dependency pin were not changed.
- **Chosen increment:** closed the bit-size obligation for the exact tagged
  structural intermediate before implementing its larger finite-machine
  emitter. The proof compares every copied domain-value and scope-entry frame
  with its original compact-input frame, so arbitrary large natural symbols
  are measured by binary length rather than incorrectly bounded by the input
  cell count as numeric magnitudes.
- **Headline declarations:** `RuntimeStructuralView.ofRuntimeSystem_encodedSize_le_quadratic`
  proves that the complete canonical tagged Boolean encoding has at most
  `32 * (s + 1)^2` bits for compact input length `s`.
  `RuntimeStructuralView.ofRuntimeSystem_encodedSize_le_compilerInput_quadratic`
  transfers the same bound to the complete compiler-facing input, including
  its decoder-checked unary occurrence header. The general proofs cover zero
  variables, empty domains and scopes, singleton rows, repeated occurrences,
  and arbitrarily large symbol values.
- **Failed proof shape and correction:** an initial experiment discharged the
  fixed wire sizes for tags and short row lengths with `native_decide`; its
  axiom audit exposed `Lean.ofReduceBool` and `Lean.trustCompiler`. The final
  proof instead uses the checked general inequality
  `natWireSize_le_two_mul_add_one` for those constants. The resulting audits
  contain only `propext`, `Classical.choice`, and `Quot.sound`.
- **Files changed:** `PhdThesisLean/AllDifferentCSPEncoding.lean` adds the
  field-sensitive accounting lemmas, both public quadratic bounds, and axiom
  audits. `PhdThesisLean/AllDifferentCSP.lean`, `README.md`, and
  `THEOREM_STATUS.md` synchronize the correspondence while retaining
  **Partial** status; this entry records the run.
- **Verification succeeded:** direct `lake env lean` checks of
  `PhdThesisLean/AllDifferentCSP.lean` and
  `PhdThesisLean/AllDifferentCSPEncoding.lean`; targeted `lake build
  PhdThesisLean.AllDifferentCSPEncoding PhdThesisLean.AllDifferentCSPMachine`
  (3100 jobs); full `lake build` (3123 jobs); `git diff --check`; and tracked
  project Lean-source scans for `sorry`, `admit`, project `axiom`, `unsafe`,
  and `proof_wanted` (all empty). The new `#print axioms` audits report only
  `propext`, `Classical.choice`, and `Quot.sound`.
- **Ending state before commit:** one coherent verified encoding-size,
  correspondence, status, and log increment; unrelated thesis and sibling
  work remains untouched.
- **Best next step:** implement the source-order structural emitter's parser
  and record-staging loop. It should use the checked predecessor/successor
  primitives, attach the current domain index to every value occurrence, copy
  scopes intact under tag `1`, emit the exact outer record count, prove exact
  `RuntimeStructuralView.ofRuntimeSystem` raw output, and then compose with the
  framing bridge; the new quadratic theorem supplies the intermediate
  bit-size invariant for that composition.

## 2026-08-28 05:32:19 AEST — fix the exact structural emitter field contract

- **Starting state:** clean synchronized `main` at
  `e274acf50de6bc1ea93ddcc5178abda966135a18`. A fresh fetch and live
  `ls-remote` check confirmed that local `HEAD`, `origin/main`, upstream, and
  the live remote ref agreed, so no fast-forward was needed. The active thesis
  checkout was clean and synchronized at
  `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d`.
- **Thesis/source review:** re-read `AGENTS.md`, `THEOREM_STATUS.md`, the
  relevant `README.md` correspondence, `AllDifferent.lean`,
  `FiniteDomainCompiler.lean`, the active proof of
  `cor:all-different-csp`, this journal, and the current structural
  encoding/machine boundary. The corollary remains **Partial** because the
  field-stream specification added here is not yet realized by a finite
  record-staging machine, and canonical relabelling, edge deduplication,
  objective emission, and final composition remain.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized
  with its live remote at
  `db130fb7041f0035355783c2b24569838a1fe27f`. Its new checked tagged-pair
  classification and order-restoration phases are not yet integrated into one
  composable adapter and do not implement this structural emitter. The sibling
  repository and this project's dependency pin were not changed.
- **Chosen increment:** added executable `StructuralFieldStream.flatten`,
  `domainFieldsFrom`, `scopeFields`, `ofRuntimeSystem`, and `encode` to make
  the pending machine's exact field contract explicit. Every domain value is
  emitted as the complete field block `[3, 0, index, value]`; every scope is
  emitted intact as `[scope.length + 1, 1, ...scope]`; and the outer count is
  exactly `1 + domainEntryCount + scopes.length`.
- **Checked correspondence declarations:**
  `StructuralFieldStream.ofRuntimeSystem_eq_flatten` identifies those fields
  with the checked `RuntimeStructuralView.toNatLists` payload;
  `encode_eq_sourceOrderRawNatLists` identifies their delimited binary form;
  `encode_reverse_eq_raw` proves final stack reversal gives exactly
  `RawNatLists.encode`; and `raw_decode_encode_reverse` proves the checked raw
  decoder accepts that stream as exactly `RuntimeStructuralView.ofRuntimeSystem`.
  The general definitions cover zero variables, empty domains, singleton
  domains and scopes, repeats, and empty scopes without separate assumptions.
- **Failed proof shapes and corrections:** the first domain induction left a
  `List.map` composition opaque; unfolding `Function.comp` exposed the exact
  occurrence row. The complete-stream proof also needed the definitional
  equality between `indexedDomainOccurrences` and its start-at-zero form plus
  commutative normalization of the record count. Finally, the raw-decoder
  theorem was initially placed before `rawFinEncoding` was declared; moving it
  immediately below that declaration fixed the namespace/declaration-order
  error. No representation change or placeholder was needed.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the
  executable contract, four checked correspondence theorems, and axiom audits.
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` synchronize the new boundary while retaining **Partial**
  status; this entry records the run.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; targeted `lake build
  PhdThesisLean.AllDifferentCSPMachine
  PhdThesisLean.AllDifferentCSPEncoding PhdThesisLean.AllDifferentCSP` (3100
  jobs); full `lake build` (3123 jobs); `git diff --check`; and tracked
  Lean-source scans for `sorry`, `admit`, project `axiom`, `unsafe`, and
  `proof_wanted` (all empty). The four new `#print axioms` audits report only
  `propext`, `Classical.choice`, and `Quot.sound`.
- **Ending state before commit:** one coherent verified field-contract,
  correspondence, status, and log increment; no unrelated work was changed.
- **Best next step:** implement the finite source-order parser and staging
  loop against `StructuralFieldStream.encode`. Maintain binary countdowns for
  remaining domains and row entries, increment the variable index and final
  record count, stage record fields through the two reversals required to put
  the computed outer/header fields at the bottom of the raw output stack, and
  prove exact output with `encode_reverse_eq_raw` before composing the framing
  bridge.

## 2026-08-29 05:33:01 AEST — emit one tagged domain-occurrence block

- **Starting state:** clean synchronized `main` at
  `20cf0d2b9f3ff1217c795441b60ea9daf134cb8a`. A fresh fetch confirmed local
  `HEAD` and `origin/main` agreed. The active thesis checkout was clean and
  synchronized at `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d`; the proof of
  `cor:all-different-csp` still claims explicit relabelling, compiler-selected
  prime construction, deduplicated primal edges, polynomial-time output, and
  exact minimum-conflict/satisfiable semantics. The corollary remains
  **Partial**.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized
  at `aff35e5959c5d4a8e3cc120009323f113ddc9ffd`. Its new integrated tagged-pair
  preprocessing adapter is useful generic machinery but is newer than this
  project's pinned dependency and does not implement the required structural
  list emitter. Neither the sibling repository nor the dependency pin was
  changed.
- **Chosen increment:** realized the repeated local domain-expansion operation
  of the pending structural emitter as a genuine finite machine. The input is
  an arbitrary current variable index and domain value in a checked uncounted
  source-order raw-field encoding; the output is the exact field block
  `[3, 0, index, value]` required by `StructuralFieldStream.domainFieldsFrom`
  and `RuntimeStructuralRecord.domainOccurrence`.
- **Headline declarations:** `SourceOrderRawFields.finEncoding` checks
  uncounted delimiter-first canonical binary natural fields.
  `DomainOccurrenceFieldBlock.inputFinEncoding` and `outputFinEncoding` check
  the local pair/block boundary; `fields_eq_record` identifies the four
  semantic fields with the length-prefixed tagged structural record.
  `domainOccurrenceBlockComputer` is a concrete three-stack finite machine;
  `domainOccurrenceBlock_outputsInTime` proves exact output in `2s+2` steps,
  and `domainOccurrenceBlockComputableInPolyTime` packages the linear
  polynomial-time witness. Arbitrary zero or nonzero indices and values are
  copied byte-for-byte; only the fixed row-length and tag fields are added.
- **Failed proof shapes and corrections:** the first source-field reversal
  proof named a nonexistent `List.reverse_map`; ordinary simplification
  already knew the required map/reverse identity. The identifier `prefix` is
  reserved in this Lean parser, so the fixed cells were renamed
  `headerPrefix`. Direct reduction and `decide` could not normalize mathlib's
  `Nat`-to-`Num` cast in `encodeNat 3`; rewriting through `Num.ofNat'_bit` and
  `Num.ofNat'_one` produced the checked constant encoding without compiler
  trust. Finally, `EvalsToInTime.trans` normalized the summed phase times in
  the reverse syntactic order; an explicit arithmetic equality closed the
  exact `2s+2` bound. No placeholder, project axiom, or representation
  weakening was introduced.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the
  checked raw-field encoding, local domain-block encodings, finite machine,
  exact execution/runtime proofs, and four axiom audits.
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` synchronize the new boundary while retaining
  **Partial** status; this entry records the run.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; targeted `lake build
  PhdThesisLean.AllDifferentCSPMachine
  PhdThesisLean.AllDifferentCSPEncoding PhdThesisLean.AllDifferentCSP` (3100
  jobs); full `lake build` (3123 jobs); `git diff --check`; and a tracked
  project Lean-source scan for `sorry`, `admit`, project `axiom`, `unsafe`, and
  `proof_wanted` (all empty). New `#print axioms` audits report only `propext`,
  `Classical.choice`, and `Quot.sound`; `fields_eq_record` is axiom-free.
- **Ending state before commit:** one coherent verified local structural-
  emitter increment plus synchronized correspondence/status documentation;
  no unrelated repository, thesis, or sibling work was changed.
- **Best next step:** implement the outer source-order domain parser that uses
  binary countdowns to emit this checked block once per domain value, advance
  the variable index including empty/singleton domains, stage the accumulated
  record count, and prove exact agreement with
  `StructuralFieldStream.domainFieldsFrom`; then add the intact tagged-scope
  branch and compose the complete stream with `encode_reverse_eq_raw`.

## 2026-08-30 05:30:36 AEST — emit one intact tagged scope block

- **Starting state:** clean synchronized `main` at
  `32f32b51c90d891ad9610eea55697e9de144df1e`. A fresh fetch confirmed local
  `HEAD` and `origin/main` agreed, so no fast-forward was needed. The active
  thesis checkout remained clean at
  `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d`; its proof of
  `cor:all-different-csp` still requires the complete structural compiler,
  canonical relabelling, deduplicated primal edges, compiler-selected prime,
  polynomial runtime, and exact minimizer semantics. The corollary remains
  **Partial**.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean at
  `3718fe5a90615ed99c04a406427efcc3c0238080`. Its newly checked tagged-pair
  adapter and reduction-machine lifting theorems separate and preserve pair
  components, but they do not yet provide a complete polynomial-time map or
  repeated-record driver that implements this structural parser. The sibling
  repository and this project's pinned dependency were not changed.
- **Chosen increment:** completed the scope-side local branch of the pending
  structural emitter. The checked input contains one scope's explicit entry
  count followed by all source-order entry fields. The new fused machine
  increments only that first canonical binary field, inserts tag `1`, copies
  all remaining fields byte-for-byte, and restores semantic source order.
- **Headline declarations:** `ScopeFieldBlock.inputFinEncoding` and
  `outputFinEncoding` check the local count/entry and tagged-record boundaries;
  `ScopeFieldBlock.fields_eq_record` identifies the semantic output with
  `RuntimeStructuralRecord.scope`. `scopeFieldBlockComputer` is a concrete
  three-stack finite machine. `scopeFieldBlock_outputsInTime` proves exact
  `[|S|+1, 1, ...S]` output in at most `3s+8` steps for complete input length
  `s`, and `scopeFieldBlockComputableInPolyTime` packages the linear machine
  witness. The general proof includes empty scopes, singleton scopes, binary
  carry growth, and arbitrary natural entry values.
- **Failed proof shapes and corrections:** the first direct Lean check exposed
  four local normalization gaps rather than a machine error. Constant tag
  output needed an explicit checked `encodeNat 1 = [true]` lemma; two empty-
  stack transitions needed extensional proofs for dependent stack-family
  updates; the empty-scope endpoint needed explicit zero/one encoding
  rewrites; and the final time inequality needed the input/output encoding
  equalities rewritten into the already proved output-length bound. Those
  changes closed all goals without weakening the representation or runtime
  claim.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the local
  encodings, semantic correspondence, finite program, exact phase executions,
  linear runtime theorem, polynomial wrapper, and three axiom audits.
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` synchronize the checked boundary while retaining
  **Partial** status; this entry records the run.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; targeted `lake build
  PhdThesisLean.AllDifferentCSPMachine
  PhdThesisLean.AllDifferentCSPEncoding PhdThesisLean.AllDifferentCSP` (3100
  jobs); full `lake build` (3123 jobs); `git diff --check`; and a project
  Lean-source scan for `sorry`, `admit`, project `axiom`, `unsafe`, and
  `proof_wanted` (all empty). The new `#print axioms` audits report only the
  standard `propext`, `Classical.choice`, and `Quot.sound` dependencies.
- **Ending state before commit:** one coherent verified scope-record finite-
  machine increment plus synchronized correspondence/status documentation;
  no thesis, sibling, or unrelated repository work was changed.
- **Best next step:** implement the outer source-order structural driver that
  parses the domain-count boundary, applies the checked domain-occurrence
  block once per value, advances the current variable index across empty and
  singleton domains, switches to the checked scope block for every remaining
  row, and stages the variable header and exact total record count. Prove its
  output agrees with `StructuralFieldStream.encode`, then reverse it into
  `RuntimeStructuralView.rawFinEncoding` and compose the existing framing
  bridge.

## 2026-08-31 05:55 AEST — expand one complete indexed domain row

- **Starting state:** clean synchronized `main` at
  `2252803590ef8d14670429e76364b2059c0d2d70`. A fresh fetch confirmed local
  `HEAD`, `origin/main`, and the live tracking state agreed, so no fast-forward
  was needed. The active thesis checkout was clean at
  `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d`; the exact
  `cor:all-different-csp` proof still requires the complete polynomial
  compiler, including source-order structural traversal, canonical shared-
  value relabelling, deduplicated primal edges, selected-prime construction,
  dataset emission, and semantic composition. The corollary remains
  **Partial**.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean at
  `bbda24607069652e00e54541387e01505f6411df`. Its latest checked ordered-
  reduction input transfer remains useful for later composition, but it has no
  complete repeated-record driver for one source domain. The sibling and this
  project's pinned dependency were not changed.
- **Chosen increment:** closed the inner domain-row loop of the structural
  emitter. A checked input row contains the current variable index, an
  explicit value count, and every source-order value field. The machine keeps
  the index on a persistent stack, emits one exact tagged occurrence block per
  value, reverses the accumulated output once, and clears every non-output
  stack before halting.
- **Headline declarations:** `DomainFieldRow.inputFinEncoding` checks the
  explicit row count; `DomainFieldRow.outputFinEncoding` accepts only complete
  `[3, 0, index, value]` groups; `DomainFieldRow.inputEncode_length` and
  `outputEncode_occurrences_length` expose exact bit-level sizes.
  `domainFieldRowComputer` is a concrete five-stack finite machine;
  `domainFieldRow_outputsInTime` proves the exact occurrence list is emitted
  in at most `20 * (s+1)^2` steps for complete encoded row length `s`; and
  `domainFieldRowComputableInPolyTime` packages the corresponding
  `TM2ComputableInPolyTime` witness. Empty and singleton domains are handled by
  the general proof, with equality-preserving reuse of the same supplied index
  for every value.
- **Failed proof shapes and corrections:** the first complete run exposed that
  a standard `haltList` configuration requires all work stacks empty; the
  initial program retained the persistent index stack. A finite `clearIndex`
  phase now discharges it before halt. Early closed-form length proofs asked
  `omega` to distribute products, so the checked proofs now isolate exact
  block lengths and use semiring normalization. The phase-composition proof
  also revealed the library's accumulated-time association; explicit `omega`
  equalities normalize those sums without changing the machine or bound.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the
  checked row encodings, semantic occurrence function, finite program, exact
  phase and end-to-end executions, quadratic bit-level runtime theorem,
  polynomial wrapper, and three axiom audits.
  `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` synchronize the new boundary while retaining
  **Partial** status; this entry records the run.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; targeted `lake build
  PhdThesisLean.AllDifferentCSPMachine
  PhdThesisLean.AllDifferentCSPEncoding PhdThesisLean.AllDifferentCSP` (3100
  jobs); full `lake build`; `git diff --check`; and a tracked project Lean-
  source scan for `sorry`, `admit`, project `axiom`, `unsafe`, and
  `proof_wanted` (all empty). New `#print axioms` audits report only the
  standard `propext`, `Classical.choice`, and `Quot.sound` dependencies.
- **Ending state before commit:** one coherent verified domain-row finite-
  machine increment plus synchronized correspondence/status documentation;
  no thesis, sibling, or unrelated repository work was changed.
- **Best next step:** build the outer source-order driver around this row
  machine: consume the domain-count boundary, advance the current index after
  every domain including empty and singleton rows, switch to
  `scopeFieldBlockComputer`, stage the variable header and exact record count,
  and prove agreement with `StructuralFieldStream.encode` before composing the
  existing raw reversal and framing bridge.

## 2026-09-01 05:38 AEST — check the complete domain-section contract

- **Starting state:** clean synchronized `main` at
  `900925f9dd46dca17daa118f4ff852f188577c97`. A fresh fetch confirmed local
  `HEAD`, `origin/main`, and the live remote `main` ref agreed, so no
  fast-forward was needed. The active thesis checkout was clean at
  `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d`; its proof of
  `cor:all-different-csp` still claims the complete polynomial compiler. The
  corollary remains **Partial**.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean at
  `fb9798f`. Its latest pair-preprocessing and composition APIs do not provide
  a generic repeated-record/list-map machine, so no generic foundation was
  duplicated or changed in that repository.
- **Chosen increment:** fixed a checked whole-domain-section interface for the
  next structural finite driver. The source-order input contains the exact
  domain count followed by count-prefixed rows; its decoder checks the outer
  count, every inner count, and exhaustion of all fields. Consecutive row
  indices are explicit and advance across empty as well as nonempty domains.
- **Headline declarations:** `DomainFieldSection.inputFinEncoding` is the
  complete checked domain-section encoding;
  `inputEncode_eq_sourceOrderRawNatLists` proves it is exactly the existing
  source-order nested-list wire format. `occurrences_indexedRowsFrom` identifies
  the indexed row expansion with
  `RuntimeStructuralView.indexedDomainOccurrencesFrom`, including empty-row
  index advancement. `outputEncode_eq_row_outputs` proves the section output
  is the concatenation of the already checked per-row outputs, and
  `outputEncode_eq_structuralFields` identifies that output exactly with
  `StructuralFieldStream.domainFieldsFrom`.
- **Failed proof shapes and corrections:** simplification did not initially
  expose the recursive `parseRows` equation under the computed successor
  length; changing the goal to an explicit `Nat.succ` and source-row append
  made the count invariant available. The structural-output induction also
  needed the row output and raw-field encoders unfolded on the induction
  hypothesis before the append equality could rewrite. Both corrections are
  proof-local and leave the executable definitions unchanged.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the
  parser, checked encoding, indexed-row specification, exact row-concatenation
  and structural-target lemmas, module correspondence note, and five axiom
  audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` synchronize the new boundary while retaining
  **Partial** status; this entry records the run.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; targeted `lake build
  PhdThesisLean.AllDifferentCSPMachine
  PhdThesisLean.AllDifferentCSPEncoding PhdThesisLean.AllDifferentCSP` (3100
  jobs); and full `lake build` (3123 jobs). New `#print axioms` audits report
  only the standard `propext`, `Classical.choice`, and `Quot.sound`
  dependencies. The final diff and prohibited-token scans follow this entry
  before commit.
- **Ending state before commit:** one coherent checked domain-section contract
  plus synchronized correspondence/status documentation; no thesis, sibling,
  or unrelated repository work was changed.
- **Best next step:** implement the finite driver for
  `DomainFieldSection.inputFinEncoding`: count down the checked rows and their
  values, maintain and increment the current binary index even for an empty
  row, reuse the checked per-row output contract, and package the exact
  `RuntimeStructuralView.indexedDomainOccurrences` map as a
  `TM2ComputableInPolyTime` witness. Then splice the scope branch and stage the
  variable/record-count header.

## 2026-09-02 05:34 AEST — extract the complete domain-row payload

- **Starting state:** clean synchronized `main` at
  `67a09ba210a12f5e4b2ef005e5bf88b64fa6b430`. A fresh live fetch confirmed
  local `HEAD` and `origin/main` agreed, so no fast-forward was needed. The
  active thesis checkout was clean at `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d`;
  its proof of `cor:all-different-csp` still claims the complete polynomial
  compiler, so the Lean corollary remains **Partial**.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized at
  `e80f20bdc5f5238a504ac28927cebc69b8b957d9`. Its new pair-preprocessing to
  reduction-control bridge remains useful for later paired phases, but it does
  not provide the exhaustion-delimited indexed-row loop required here. The
  sibling and active thesis were not changed.
- **Chosen increment:** removed the decoder-checked outer domain count with a
  concrete finite machine and preserved the complete count-prefixed row
  payload byte-for-byte in semantic source order. This removes one live binary
  counter from the pending indexed-row loop: after this pass, that loop can
  halt exactly when its checked row payload is exhausted.
- **Headline declarations:** `domainRowPayloadComputer` is a concrete
  three-stack finite machine. `domainRowPayload_outputsInTime` proves that it
  maps `DomainFieldSection.inputEncode domains` to exactly
  `SourceOrderRawFields.encode (DomainFieldSection.rowFields domains)` in at
  most `2s+1` steps for complete input length `s`.
  `domainRowPayloadComputableInPolyTime` packages the corresponding
  `TM2ComputableInPolyTime` witness. The execution proof treats the empty
  domain section separately and retains the first row delimiter for every
  nonempty section.
- **Failed proof shapes and corrections:** the first stack-step proofs left
  `Function.update` equalities unresolved; extensional stack-case proofs close
  those obligations. A nested payload-staging induction inherited the wrong
  outer state, so it was replaced by a reusable state-general
  `domainRowPayload_stash_evals` lemma. Finally, splitting an arbitrary encoded
  payload made its leading delimiter difficult to recover; splitting the
  semantic domain list instead exposes the empty case and the nonempty
  delimiter by definition. These were proof-shape failures, not changes to the
  machine contract.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the finite
  program, exact phase and end-to-end executions, linear runtime theorem,
  polynomial wrapper, and two axiom audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` synchronize the new boundary while retaining **Partial**
  status; this entry records the run.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; targeted `lake build
  PhdThesisLean.AllDifferentCSPMachine
  PhdThesisLean.AllDifferentCSPEncoding PhdThesisLean.AllDifferentCSP` (3100
  jobs); and full `lake build` (3123 jobs). The new `#print axioms` audits for
  `domainRowPayload_outputsInTime` and
  `domainRowPayloadComputableInPolyTime` report only `propext`,
  `Classical.choice`, and `Quot.sound`. Final diff and prohibited-token scans
  follow this entry before commit.
- **Ending state before commit:** one coherent checked outer-header removal
  pass plus synchronized correspondence/status documentation; no thesis,
  sibling, or unrelated repository work was changed.
- **Best next step:** build the exhaustion-delimited indexed-row driver over
  `DomainFieldSection.rowFields`: read each binary row count, attach and
  increment the canonical index even for empty rows, reuse the checked
  `DomainFieldRow` output contract, and prove exact agreement with
  `DomainFieldSection.outputEncode`. Then splice the scope branch and stage the
  variable and exact record-count headers.

## 2026-09-04 06:22 AEST — execute the complete indexed domain section

- **Starting state:** clean synchronized `main` at
  `96b0b17533c8b1ba045a5923dc5f228e66007cb6`; a fresh fetch confirmed local
  `HEAD` and `origin/main` agreed, so no fast-forward was needed. The active
  thesis checkout remains at `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d`;
  its proof of `cor:all-different-csp` still claims a complete polynomial
  compiler, so the Lean corollary remains **Partial**.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized at
  `863291d64ba4f3da798d4232514e98b9933917ea`. Its checked sequential and
  composition APIs remain available, but it has no exhaustion-delimited
  count-prefixed-row driver to reuse. The sibling and thesis were not changed.
- **Chosen increment:** implemented the complete domain-section transducer over
  `DomainFieldSection.rowPayloadFinEncoding`. The machine parses every checked
  row count, explicitly counts down the remaining values, retains and copies a
  canonical binary variable index, increments it after every row, and emits
  every exact `[3, 0, index, value]` occurrence block in source order. Empty
  sections, empty rows, singleton rows, payload exhaustion, and binary carry
  growth are handled by the general execution proof.
- **Headline declarations:** the new
  `PhdThesisLean/AllDifferentCSPStructuralMachine.lean` module defines
  `domainSectionProgram` and `domainSectionComputer`;
  `domainSection_outputsInTime` proves exact output
  `DomainFieldSection.outputEncode domains` within `100 * (s+1)^3` steps for
  checked payload bit length `s`; and
  `domainSectionComputableInPolyTime` packages the concrete machine as a
  `TM2ComputableInPolyTime` witness for exactly
  `RuntimeStructuralView.indexedDomainOccurrences`. `PhdThesisLean.lean` now
  imports the module.
- **Failed proof shapes and corrections:** a direct structural recursive call
  in the end-versus-boundary time lemma did not expose Lean's induction
  hypothesis; using the named hypothesis closed the shared suffix. Initial
  `nlinarith`/`omega` attempts could not normalize products and squares in the
  value-loop recurrence, so explicit ring equalities exposed the linear
  differences before `omega`. The first section-time proof case-split after
  introducing dependent hypotheses, leaving mismatched payload expressions;
  moving the split into a separate `domainSectionRunTime_le` lemma specialized
  all bounds cleanly. An attempted reuse of `evalsToInTimeMono` failed because
  the imported helper is private; the module's already-present local monotonic
  helper was used instead.
- **Files changed:** added
  `PhdThesisLean/AllDifferentCSPStructuralMachine.lean`; imported it from
  `PhdThesisLean.lean`; and synchronized the runtime boundary and remaining
  obligations in `AllDifferentCSP.lean`, `AllDifferentCSPEncoding.lean`,
  `AllDifferentCSPMachine.lean`, `README.md`, and `THEOREM_STATUS.md`.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPStructuralMachine.lean`; full `lake build`
  (3124 jobs); `git diff --check`; and a repository Lean-source scan for
  `sorry`, `admit`, project `axiom` declarations, `unsafe`, and
  `proof_wanted` (all empty). The two new `#print axioms` audits report only
  `propext`, `Classical.choice`, and `Quot.sound`.
- **Ending state before commit:** one coherent checked outer domain-row driver
  plus synchronized correspondence/status documentation; no thesis, sibling,
  or unrelated repository work was changed.
- **Best next step:** compose the checked outer-count removal pass with
  `domainSectionComputableInPolyTime`, then implement the analogous
  exhaustion-delimited scope-section loop using
  `scopeFieldBlockComputableInPolyTime` and stage the variable and exact
  record-count headers for the complete raw `RuntimeStructuralView`.

## 2026-09-03 05:32 AEST — retain structured domain-row payloads

- **Starting state:** clean synchronized `main` at
  `06e163b2e4c68519ae39cb1f254af3ea5a4b6e6e`. The initial sandboxed fetch was
  blocked by restricted DNS; the approved network retry succeeded and
  confirmed local `HEAD` and `origin/main` still agreed, so no fast-forward was
  needed. The active thesis checkout remains at
  `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d` but now contains broader user
  edits, including `sudoku-via-padic-regression/body.tex`; all were read only
  and preserved. Its proof still states the complete polynomial compiler, so
  the Lean corollary remains **Partial**.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` is clean and synchronized at
  `c262973e844d7f3d3292816adc30af18276ac185`. Its latest paired-reduction
  dispatcher does not supply the required repeated count-prefixed-row driver,
  so no generic foundation was duplicated and the sibling was not changed.
- **Chosen increment:** gave the existing outer-count removal machine a
  checked structured codomain instead of treating its result only as a flat
  list of naturals. The new decoder parses count-prefixed rows to exact payload
  exhaustion, consumes a count even for an empty row, rejects partial rows,
  and proves that no row boundary is lost.
- **Headline declarations:** `DomainFieldSection.parseRowPayload_rowFields`
  proves the exhaustion parser reconstructs every domain list;
  `rowFields_injective` and `rowPayloadEncode_injective` prove the flat payload
  uniquely determines its rows; `rowPayloadFinEncoding` is the resulting
  checked `FinEncoding (List (List ℕ))`;
  `rowPayloadEncode_length_le_inputEncode_length` proves removal of the outer
  count is nonexpansive; and
  `domainRowPayloadStructuredComputableInPolyTime` reuses the concrete
  `domainRowPayloadComputer` as an identity machine on structured domains in
  at most `2s+1` steps.
- **Failed proof shapes and corrections:** an attempted proof used the
  nonexistent lemma `List.length_drop_le`; simplifying the well-founded goal
  exposed the arithmetic inequality directly, which `omega` closes. Rewriting
  the well-founded recursive parser by its bare definition name also failed;
  Lean's generated `parseRowPayload.eq_def` is the correct equation theorem.
- **Files changed:** `PhdThesisLean/AllDifferentCSPMachine.lean` adds the
  structured encoding, semantic and size lemmas, polynomial wrapper, and six
  axiom audits. `PhdThesisLean/AllDifferentCSP.lean`,
  `PhdThesisLean/AllDifferentCSPEncoding.lean`, `README.md`, and
  `THEOREM_STATUS.md` synchronize the new boundary while retaining **Partial**
  status; this entry records the run.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPMachine.lean`; targeted `lake build
  PhdThesisLean.AllDifferentCSPMachine
  PhdThesisLean.AllDifferentCSPEncoding PhdThesisLean.AllDifferentCSP` (3100
  jobs); full `lake build` (3123 jobs); `git diff --check`; and a null-delimited
  tracked Lean-source scan for `sorry`, `admit`, project `axiom`, `unsafe`, and
  `proof_wanted` (all empty). The new `#print axioms` audits report only
  `propext`, `Classical.choice`, and `Quot.sound`.
- **Ending state before commit:** one coherent checked structured-payload
  increment plus synchronized correspondence/status documentation; no thesis,
  sibling, or unrelated repository work was changed.
- **Best next step:** use `DomainFieldSection.rowPayloadFinEncoding` as the
  direct input to the exhaustion-delimited indexed-row driver: read each row
  count, preserve and increment the canonical index even for empty rows, emit
  the exact checked `DomainFieldRow` output, and prove agreement with
  `DomainFieldSection.outputEncode`. Then splice the scope branch and stage the
  variable and exact record-count headers.

## 2026-09-05 05:23 AEST — compose the complete domain-section passes

- **Starting state:** clean synchronized `main` at
  `d2ab12ffdb4db921684045f34fe3a2d05e49375d`; local `HEAD`, the tracking ref,
  and the live `origin/main` ref agreed, so no fast-forward was needed. The
  active thesis checkout remained at
  `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d` with broader user edits,
  including the relevant chapter, all preserved. Its proof still claims the
  complete polynomial compiler, so `cor:all-different-csp` remains **Partial**.
- **Read-only reusable-API review:** sibling
  `/Users/gregb/Documents/devel/lean-np-hardness` was clean and synchronized at
  `f0c5f6d75b7059349ba95744a8320f832110fed1`. Its checked generic
  `compositionComputableInPolyTime` API remains the correct reusable
  foundation; its new pair-output reassembly code does not provide a counted
  scope-list driver. The sibling and thesis were not changed.
- **Chosen increment:** closed the composition gap between the complete
  counted domain-section input and the exact tagged domain-occurrence output.
  The outer-count-free row payload is now produced, decoded, and consumed
  inside one checked sequential finite-machine composition rather than being
  assumed at the public boundary.
- **Headline declaration:**
  `completeDomainSectionComputableInPolyTime` composes
  `domainRowPayloadStructuredComputableInPolyTime` with
  `domainSectionComputableInPolyTime`. Its source is
  `DomainFieldSection.inputFinEncoding`, its target is
  `DomainFieldRow.outputFinEncoding`, and its function is exactly
  `RuntimeStructuralView.indexedDomainOccurrences`, including empty sections,
  empty and singleton rows, and index advancement across every row.
- **Proof/API notes:** the existing generic composition theorem accepted the
  two checked components directly. A small wrapper discharges only the
  definitional `indexedDomainOccurrences ∘ id` equality; no failed proof
  approach or new machine assumption was introduced.
- **Files changed:** `PhdThesisLean/AllDifferentCSPStructuralMachine.lean`
  adds the composed theorem and axiom audit. `AllDifferentCSP.lean`,
  `AllDifferentCSPEncoding.lean`, `AllDifferentCSPMachine.lean`, `README.md`,
  and `THEOREM_STATUS.md` synchronize the verified boundary while retaining
  **Partial** status; this entry records the run.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPStructuralMachine.lean`; full `lake build`
  (3124 jobs); `git diff --check`; and null-delimited tracked Lean-source scans
  for `sorry`, `admit`, project `axiom` declarations, `unsafe`, and
  `proof_wanted` (all empty). The new `#print axioms` audit reports only
  `propext`, `Classical.choice`, and `Quot.sound`.
- **Ending state before commit:** one coherent checked composition from the
  complete domain-section input to its exact structural occurrence stream,
  plus synchronized correspondence/status documentation; no thesis, sibling,
  or unrelated repository work was changed.
- **Best next step:** define the checked exhaustion-delimited scope-section
  contract and implement its repeated finite-machine driver using the existing
  `scopeFieldBlockComputableInPolyTime`; then stage the variable and exact
  record-count headers around the composed domain and scope outputs.

## 2026-09-06 05:23 AEST — check the complete scope-section contract and assembly

- **Starting state:** clean synchronized `main` at
  `f5bca30bdbb2aed69801b2b129e92e78c6806bd0`; `git fetch origin`
  confirmed no upstream advance. The active thesis remained at
  `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d` with broader user edits,
  including the relevant chapter, all preserved. Its current corollary and
  proof still require the full polynomial compiler; the corollary stays
  **Partial**.
- **Read-only reusable-API review:** sibling `lean-np-hardness` was clean and
  synchronized at `be2e978b974bb7b80a62537f4c7090457691e01d`.
  Its checked sequential-composition API remains available through the pinned
  dependency. Its newer pair-left execution result does not supply a generic
  repeated-scope/list-map driver. Neither sibling repository was changed.
- **Chosen increments:** define the checked complete scope-section output,
  reuse the existing counted-row source parser and header-removal machine,
  prove a linear bound on the complete tagged output, and identify the exact
  header/section assembly for the whole raw structural target.
- **Declarations:** `ScopeFieldSection.inputFinEncoding` and
  `rowPayloadFinEncoding` reuse the existing domain-section encodings without
  duplicating the parser. `outputFinEncoding`, `outputDecode_encode`, and
  `outputEncode_injective` recover all scopes and entries exactly, preserving
  empty scopes, repeated scopes, repeated entries, and source order. The
  decoder reuses checked count-prefixed parsing before checking each tag;
  `outputDecode_rejects_missing_tag` and `outputDecode_rejects_wrong_tag`
  certify the malformed-tag cases. `outputEncode_eq_taggedRowPayload`,
  `rowPayloadEncode_eq_block_inputs`, and `outputEncode_eq_structuralFields`
  connect the shared parser, existing per-scope machine interfaces, and the
  precise structural target.
- **Size and runtime boundaries:** `outputEncode_length_le_payload_add`
  charges at most three extra raw bit-or-delimiter cells per scope.
  `outputEncode_length_le_linear` bounds all tagged output by `4s` in the
  actual raw payload length, and `outputEncode_length_le_input_linear` gives
  the same bound against the complete counted section input. These are
  output-size results, not a running-time theorem for repeated scope
  processing. `scopeRowPayloadStructuredComputableInPolyTime` reuses the
  existing concrete `2s+1`-step machine unchanged to remove the outer count.
- **Exact assembly:** `StructuralFieldStream.headerEncode` carries the
  `1 + domainEntryCount + scopes.length` outer count and the singleton
  variable-count row. `encode_eq_header_sections` proves the full stream is
  those headers followed by the complete domain and scope outputs.
  `raw_encode_eq_reversed_sections` identifies reverse section/header staging
  exactly with `RuntimeStructuralView.rawFinEncoding`, the existing framing
  machine's checked input. These equations do not supply executable staging.
- **Failed proof shapes and correction:** a broad `simp` left unapplied
  `ScopeFieldBlock.outputEncode`/`inputEncode` constants inside `List.flatMap`;
  structural induction on the scope list exposed applied heads and closed the
  equalities. Broad simplification also rewrote `List.mapM` through `List.map`
  before the reconstruction lemma matched; `simp only` on the shared decoder
  round trip followed by `mapM_untag_tagged` solved that goal. No failed
  machine construction or new semantic assumption was introduced.
- **Files changed:** new `PhdThesisLean/AllDifferentCSPScopeSection.lean` and
  its root import; correspondence comments in `AllDifferentCSP.lean`,
  `AllDifferentCSPEncoding.lean`, `AllDifferentCSPMachine.lean`, and
  `AllDifferentCSPStructuralMachine.lean`; synchronized `README.md` and
  `THEOREM_STATUS.md`; and this log.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPScopeSection.lean`; full `lake build` (3125
  jobs); `git diff --check`; and scans of all 21 project Lean files, including
  the new file, for `sorry`, `admit`, `axiom`, `unsafe`, and `proof_wanted`
  (zero matches). All nine new headline `#print axioms` audits report only
  `propext`, `Classical.choice`, and `Quot.sound`; the new module has no
  warnings.
- **Ending state before commit:** checked scope input/output contracts,
  linear complete-output bounds, reused finite-machine payload extraction,
  and exact whole-stream assembly identities, with the full corollary still
  **Partial**. No unrelated work was changed.
- **Best next step:** construct the finite driver from
  `ScopeFieldSection.rowPayloadFinEncoding` to
  `ScopeFieldSection.outputFinEncoding`, computing the identity on complete
  scope lists. The existing `scopeFieldBlockComputer` copies its entire input
  suffix to exhaustion, so it cannot simply be run on a concatenated section:
  isolate one counted row at a time or fuse a binary-count-limited copying
  loop. Preserve empty rows and use canonical binary predecessor to count
  entries. Then implement the exact `headerEncode` staging and full input
  splitting, using the new assembly/reversal equalities for correctness.

## 2026-09-07 AEST — execute and compose the complete scope section

- **Starting state:** clean synchronized `main` at
  `a31d02841b12981aa939f41547236038e98ad997`; `git fetch origin`
  confirmed no upstream advance. Read the repository instructions, theorem
  status, correspondence notes, recent automation log/memory, and relevant
  semantic, encoding, domain-machine, and scope-interface declarations.
- **Statement and reusable-API review:** the active thesis remained at
  `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d`, with broader user edits
  including `sudoku-via-padic-regression/body.tex`; all were preserved.
  Its current `cor:all-different-csp` still requires polynomial construction
  and exact minimum-conflict/satisfiable semantics. Read-only sibling
  `lean-np-hardness` was clean and synchronized at
  `3852bc43c125d8f1005662496b6feefd57a00a66`. Its newer canonical
  pair-left output result does not supply a repeated counted-row driver.
  Reused `compositionComputableInPolyTime` from the existing pinned dependency
  without changing either sibling or updating dependency pins.
- **Chosen increments:** implement the whole scope-payload driver, prove its
  exact execution and quadratic bit-level time bound, and compose the checked
  outer-count-removal pass so the full counted section is accepted internally.
- **Concrete machine:** `ScopeSectionMachine.program` and `computer` use five
  stacks over `Option Bool` and eleven control labels. The first-field pass
  saves the original binary length while emitting its successor, then inserts
  the exact scope tag. The entry loop explicitly decrements a canonical binary
  count and copies precisely one raw field per iteration. Looking ahead puts
  a delimiter back on the input stack, so the same execution proof handles
  empty rows, empty sections, repetitions, singleton scopes, and final-row
  exhaustion. All non-output stacks are empty at halt.
- **Checked declarations:** `scopeSection_outputsInTime` proves exact
  `ScopeFieldSection.outputEncode` output in at most `20 * (s+1)^2` steps
  for actual checked payload bit length `s`.
  `scopeSectionComputableInPolyTime` packages the identity on whole scope
  lists from `rowPayloadFinEncoding` to `outputFinEncoding` using mathlib's
  standard finite-machine API. `completeScopeSectionComputableInPolyTime`
  composes the existing linear header-removal machine with that driver from
  `ScopeFieldSection.inputFinEncoding`. No caller-supplied intermediate is
  needed for this complete-section result.
- **Bit-size reasoning:** entry countdowns are bounded by the number of
  explicitly encoded fields, each costing at least one delimiter; arbitrary
  entry magnitudes are charged only by their binary word lengths. Per-row
  work is bounded by twelve times the squared row wire length. Summing rows
  and restoring the existing linearly bounded output gives the displayed
  quadratic whole-section bound.
- **Failed proof shapes and corrections:** the identifier `stacks` conflicts
  with imported TM2 syntax, so the local function is `stackContents`.
  Positional construction of `EvalsToInTime` tried to fill its inherited
  `EvalsTo` field with a natural; named `steps`, `evals_in_steps`, and
  `steps_le_m` fields resolve the exact API shape. Configuration equality
  needed `congr 1` before stack extensionality. Broad simplification left
  equivalent reverse/map payloads and differently associated step sums;
  explicit boundary normalization followed by `convert` and `omega` closed
  those goals. The previously logged suffix-to-exhaustion scope machine was
  not rerun on a concatenated section: the new driver limits copying with a
  binary countdown and restores lookahead delimiters.
- **Files changed:** new `PhdThesisLean/AllDifferentCSPScopeMachine.lean`
  and root import; synchronized README, theorem status, semantic/encoding/
  machine correspondence comments, scope-interface comments, and this log.
  `cor:all-different-csp` remains **Partial**.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPScopeMachine.lean`; full `lake build`
  (3126 jobs); staged `git diff --check`; and a null-delimited inventory scan
  of all 22 tracked/new Lean files, including the new module and Lake config,
  for `sorry`, `admit`, project `axiom` declarations, `unsafe`, and
  `proof_wanted` (zero matches). All four new `#print axioms` audits report
  only `propext`, `Classical.choice`, and `Quot.sound`. The new module has no
  warnings. The complete final tree was rebuilt after a stale source
  correspondence comment was corrected.
- **Ending state before commit:** both full section machines are checked,
  including scope execution, its explicit payload time bound, and its
  complete-counted-input composition. Status/correspondence notes are
  synchronized and no unrelated work was changed. The full corollary remains
  **Partial**; the next structural composition obligations are explicit.
- **Best next step:** split the complete source-order compiler input into its
  counted domain and scope sections while retaining the variable count and
  exact output-record count. Stage `StructuralFieldStream.headerEncode`, run
  both complete section machines, and use `encode_eq_header_sections` and
  `raw_encode_eq_reversed_sections` to assemble the full raw structural view
  before the checked framing pass. Canonical relabelling, edge deduplication,
  objective emission, and final compiler composition still remain after that.

## 2026-09-08 AEST — split the complete source and compose paired domain expansion

- **Starting state:** clean synchronized `main` at
  `ff4d8a195669a1702feead62280f982374c95f1f`; `git fetch origin` and
  the ahead/behind check confirmed no upstream advance. Read the repository
  instructions, theorem status, correspondence notes, relevant Lean sources,
  recent log, and automation memory before choosing the increment.
- **Statement and reusable-API review:** the active thesis remained at
  `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d`, with broader user edits
  including the active `sudoku-via-padic-regression/body.tex` corollary and
  proof; all were preserved. The read-only `lean-np-hardness` sibling was
  clean at `fb7ca30caecc88ffacea9a91fc292ee35b54fdd7`, matching its live
  remote. Its new `MachineAdapters.pairReductionComputableInPolyTime` now
  supplies the checked generic operation needed to transform domains while
  preserving scopes. Updated this project's dependency pin and manifest to
  that exact commit; `lake update lean_np_hardness` changed no other package
  revision or toolchain. Neither sibling repository was edited.
- **Chosen increments:** split the complete source into the existing checked
  domain/scope encodings, compose that split from the actual compiler input,
  and reuse the generic pair-left machine to expand all domains while
  retaining every scope.
- **Concrete source splitter:** new
  `PhdThesisLean/AllDifferentCSPSourceSections.lean` defines
  `RuntimeSourceSections.inputFinEncoding` by reusing the existing complete
  source-order runtime encoding and its decoder. `outputFinEncoding` reuses
  `PairEncoding.finEncoding` with the counted domain section and the
  exhaustion-delimited scope payload. `inputEncode_eq_sections` exposes the
  exact two removable source fields followed by those sections;
  `output_length_le_input` proves the entire tagged output has no more
  finite-alphabet cells than the raw input.
- **Exact execution and runtime:** `SourceSectionMachine.program`/`computer`
  use six finite-alphabet stacks, with independent canonical binary row and
  entry countdowns. They skip the outer list count and singleton header
  length, retain the domain count, copy exactly the declared domain rows,
  and tag the remaining scope payload separately. A shared counter proof
  checks binary borrow for both counters; looked-ahead delimiters are
  restored before the next phase. `sourceSections_outputsInTime` and
  `sourceSectionsComputableInPolyTime` prove exact canonical paired output
  within `40 * (s+1)^2` steps for complete raw input length `s`. The theorem
  covers empty sections, empty rows, repetitions, zero-valued entries, and
  arbitrary entry magnitudes charged by binary length; every non-output
  stack is empty at halt.
- **Composed declarations:** `runtimeCompilerSourceSystemComputableInPolyTime`
  reuses the existing compiler-to-source witness at the runtime-system type.
  `runtimeCompilerSectionsComputableInPolyTime` composes preparation and
  splitting from `RuntimeCompilerInput.finEncoding`.
  `pairedDomainSectionComputableInPolyTime` applies the pinned generic
  pair-left API to `completeDomainSectionComputableInPolyTime`, preserving
  the scope payload. `runtimeCompilerDomainAndScopesComputableInPolyTime`
  composes the actual Boolean compiler input to exactly
  `(RuntimeStructuralView.indexedDomainOccurrences C.domains, C.scopes)`
  under the existing paired output encoding. The explicit quadratic bound
  belongs to the splitter; full-input compositions use the checked generic
  polynomial bounds, not that same quadratic constant.
- **Failed proof shapes and corrections:** checking the new import before its
  dependency build reported missing `PairReductionComputable.olean`; the
  targeted dependency build resolved it. A repeated-row `convert` left a
  configuration equality with local `after`/`count` definitions opaque to
  `omega`; unfolding those local definitions closed the equality before
  arithmetic. Whole-run composition initially mismatched differently
  associated delimiter/append expressions; `List.cons_append` and
  `List.append_assoc` normalization made the boundaries agree. Rewriting
  only the reversed output equation left canonical forward output and length
  goals; applying `congrArg List.reverse` supplied the forward equation,
  after which `simp` and `omega` closed both. No unproved machine assumption
  or unresolved proof error remains.
- **Files changed:** the new source-section module and root import; dependency
  pin and manifest; correspondence comments in the semantic, encoding,
  primitive-machine, and domain-machine modules; synchronized README and
  theorem status; and this log. The full corollary remains **Partial**.
- **Best next step:** preserve the variable-count header before domain
  expansion, apply the scope machine within the paired representation while
  retaining the domain output and necessary counts, then stage
  `StructuralFieldStream.headerEncode` and use the existing assembly/reversal
  equations before framing. Indexed occurrences alone lose the number of
  trailing empty domains, so they cannot reconstruct the header on all runtime
  inputs. Canonical relabelling, edge deduplication, objective emission, and
  final compiler composition remain after structural assembly.
- **Verification succeeded:** targeted
  `lake build LeanNPHardness.PairReductionComputable` (1145 jobs), direct
  `lake env lean PhdThesisLean/AllDifferentCSPSourceSections.lean`, and full
  `lake build` (3136 jobs). All eight new headline axiom audits report only
  `propext`, `Classical.choice`, and `Quot.sound`; the new module has no
  warnings. The null-delimited tracked/new inventory scan covered all 23
  project Lean files, including the Lake config, with zero matches for
  `sorry`, `admit`, project `axiom` declarations, `unsafe`, or `proof_wanted`.
  `git diff --check` passed.
- **Ending state before commit:** the complete source split and the actual
  compiler-to-indexed-domains-with-scopes composition are checked, with
  synchronized status and correspondence notes. No unrelated work changed;
  the complete corollary is still **Partial**. The verified increment is
  ready to commit and push to `main`.

## 2026-09-09 AEST — compose both processed structural sections from compiler input

- **Starting state:** clean synchronized `main` at
  `a6767ed402506a48fa9e828565dc658ccb9169d3`. Read the repository
  instructions, theorem status, relevant README and Lean correspondence,
  active corollary/proof, recent automation log, and automation memory.
  `git fetch origin` and the ahead/behind check confirmed no upstream advance.
- **Statement and reusable-API review:** the active thesis remained at
  `f1107f5db8ddf3bb2bb529e1afadf1fc3dff7e9d`, with broader user edits
  including the all-different chapter, all preserved. The read-only
  `lean-np-hardness` sibling was clean at
  `dd5df1a63e0c3970b9bf8b5c012dca9cfe9459b0`, matching its live remote.
  Its latest increment transports NP membership; its checked pair API still
  transforms the left component only. Reused the existing
  `pairReductionComputableInPolyTime` and sequential-composition APIs at the
  current `fb7ca30` dependency pin. No dependency or sibling was changed.
- **Chosen increments:** implement a small raw-section exchange, use it to
  compose the existing scope machine while preserving the expanded domains,
  and compose the complete result from the actual Boolean compiler input.
- **Concrete exchange:** new
  `PhdThesisLean/AllDifferentCSPProcessedSections.lean` defines
  `SectionPairExchange.program` and `computer`, with four finite-alphabet
  stacks and three labels. The program classifies and retags both section
  streams, then restores their cells in exchanged section order.
  `SectionPairExchange.outputsInTime` checks exact canonical output in at
  most `2s+3` steps for complete paired wire length `s`. It covers arbitrary
  raw words, empty sections, and every bit and delimiter; all non-output
  stacks and the control register are empty at halt. The local exchange uses
  the sibling's existing pair encoding/projections and does not duplicate
  generic machine composition or pair-reduction foundations.
- **Checked compositions:**
  `exchangeDomainScopePayloadComputableInPolyTime` puts scopes first;
  `exchangeScopeDomainOutputComputableInPolyTime` restores the original order
  after processing. `pairedScopeSectionComputableInPolyTime` composes those
  exchanges with the pinned generic pair-left scope machine. Its semantic
  function is identity on the pair, but the scope wire representation changes
  from counted-row payload to exact tagged records. Domain occurrences and
  every scope, entry, boundary, and repetition are retained.
  `pairedScopeSection_output_length_le` bounds the complete paired output by
  four times its complete paired input length, including the retained domains.
  `runtimeCompilerProcessedSectionsComputableInPolyTime` composes source
  preparation, splitting, domain expansion, and scope processing from
  `RuntimeCompilerInput.finEncoding`, emitting both exact tagged sections
  internally. The full composition has the checked generic polynomial bound;
  the displayed linear constant is for each exchange alone.
- **Failed proof shapes and corrections:** `List.reverse_map` is not a
  declaration in the pinned API; the checked lemma is `List.map_reverse`.
  Normalizing only the transfer lemma then left its starting configuration
  different from the scanner endpoint. Normalizing `hscan`, `hleft`, and
  `hright` together with `List.map_reverse` and `List.reverse_reverse` made
  all boundaries match. The remaining goal was only step-count arithmetic.
  Removed unused simplifier arguments and an unnecessary `<;>` after the
  successful direct check. No unresolved error or unproved machine premise
  remains.
- **Files changed:** the new processed-section module and root import;
  synchronized README, theorem status, correspondence comments in the
  semantic, encoding, primitive-machine, source-section, and domain-machine
  modules; and this log. `cor:all-different-csp` remains **Partial**.
- **Best next step:** retain the variable count and exact output-record count
  before domain expansion, carry them through both checked section passes,
  and stage `StructuralFieldStream.headerEncode`. Then assemble/reverse the
  sections using the existing exact identities and apply the framing bridge.
  Trailing empty domains make recovery of the variable count from occurrence
  records invalid on general runtime inputs. Canonical relabelling, edge
  deduplication, objective emission, and final compiler composition remain.
- **Verification succeeded:** direct `lake env lean
  PhdThesisLean/AllDifferentCSPProcessedSections.lean`, followed by full
  `lake build` (3137 jobs) after all source/comment edits. All seven new
  headline axiom audits report only `propext`, `Classical.choice`, and
  `Quot.sound`; the new module has no warnings in the final build. The
  null-delimited tracked/new inventory scan covered all 24 project Lean
  files, including the Lake configuration, with zero matches for `sorry`,
  `admit`, project `axiom` declarations, `unsafe`, or `proof_wanted`.
  `git diff --check` passed.
- **Ending state before commit:** both exact processed sections are now
  constructed by a checked polynomial-time machine from the actual compiler
  input, with synchronized status/correspondence notes and no unrelated work
  changed. The full corollary remains **Partial**. The completed verified
  increment is ready to commit and push to `main`.

### 2026-09-09 17:18 AEST — status explanation and correspondence correction

- Answered the follow-up about progress against current checked commit
  `37378ade457faa1824c9865a1e7f6b69c6182714`, with a clean worktree.
- Found stale prose in four parts of `THEOREM_STATUS.md`: the headline row
  reflected the new processed-section composition, but the detailed notes
  still called it unfinished. Corrected those paragraphs against the checked
  declarations; no Lean code or theorem classification changed.
- The tracked tables contain 29 statements: 20 complete (including one
  qualified), two partial, and seven pending. The all-different corollary's
  semantics, encoding/size bounds, prime selection, and paired structural
  section passes are checked. Header assembly, machine-level relabelling,
  graph deduplication, objective emission, and end-to-end composition remain.
  Statement counts do not measure remaining proof effort.
- Validation: reviewed the documentation diff and ran `git diff --check`.
  The prior successful 3137-job build still applies to unchanged Lean sources.
  This documentation correction is a separate verified increment.


## 2026-09-09 — move reusable foundations upstream and consume the library

- **Authorization and starting state:** the user explicitly requested moving
  the identified reusable components into `../lean-np-hardness`, superseding
  the automation's normal read-only sibling boundary for this migration.
  This repository started clean/synchronized at `84be78d`; the sibling started
  clean/synchronized at `4475e98`. Both fetch/ahead-behind checks showed no
  upstream advance. The thesis prose repository was not changed.
- **Upstream core increment:** committed and pushed `7f90b04` with ten library
  modules: binary/nested-list codecs, raw field encodings, execution helpers,
  framing/serialization, source-order conversion, binary arithmetic, counted-row
  decoding and header removal, Boolean aggregation, and generic pair exchange.
  Generalized exchange to arbitrary finite component alphabets, including empty
  alphabets, and added `MachineAdapters.pairRightComputableInPolyTime`.
  Carrying symbols in finite labels removes any default-symbol assumption.
  Its bound is `4s+6`, replacing the former specialized exchange's `2s+3`.
  Upstream full build passed (1164 jobs), with twenty new headline audits.
- **Upstream prime increment:** committed and pushed
  `db20c69186d2f717155392ed08772a3c03de1398`, adding `BoundedPrime`,
  `IntervalMachines`, `UnaryDivisibilityMachine`, and `PrimeSelectionMachine`.
  Preserved exact unary/padded encodings and all displayed runtime bounds,
  including `1000(q+1)^6` for final selection on unary input. Thirteen new
  headline audits and the final 2195-job full build passed. The library has
  no imports from the downstream thesis and its 40-file prohibited-code scan
  passed. Both upstream commits are pushed and the live remote matches HEAD.
- **Downstream migration:** updated only the `lean_np_hardness` revision in
  `lakefile.lean`/`lake-manifest.json` to `db20c69`; toolchain and all other
  package revisions are unchanged. Removed the generic implementation bodies
  from the semantic, encoding, primitive-machine, and processed-section files.
  Compatibility exports retain the old public theorem names. Renamed generic
  counted-row machines retain thin downstream aliases. The scope composition
  now specializes the upstream right-component API directly.
- **Scope retained here:** `RuntimeSystem`, `RuntimeStructuralView`, CSP record
  tags, indexed domain/scope processing, the source splitter, objective
  construction, and p-adic correctness. The structural field-level specification
  and runtime-system compositions remain downstream. The full all-different
  corollary remains Partial, with its remaining headers/relabelling/graph/
  objective/final-composition obligations unchanged.
- **Extraction corrections:** repaired clipped/dangling comments at source
  boundaries; exported named helper lemmas needed across the new modules;
  moved the shared replication identity into the execution helper module.
  Generic exchange needed explicit intermediate configurations for empty-list
  transitions. The generic arithmetic still advertises its aligned-pair input,
  and the prime machinery still advertises its unary-bound input. Existing
  simplifier-style warnings were carried with the prime proofs.
- **Correspondence:** README and detailed/theorem-table status now identify the
  upstream implementation ownership and the generalized exchange bound.
  Historical automation entries are retained as records of their original
  checked states.

- **Final verification:** downstream `lake build` passed (3151 jobs), including
  the original semantic theorems, encoding/size proofs, structural machines,
  and `runtimeCompilerProcessedSectionsComputableInPolyTime` under the new
  pinned dependency. Parsed every reported axiom set from the final upstream
  and downstream builds; all contain only the three standard axioms.
  The final downstream prohibited-code scan covered all 24 project Lean files.
  `git diff --check` passed, and manifest comparison confirmed that only the
  requested dependency revision changed. No unrelated work was modified.
- **Ending state before downstream commit:** all fourteen reusable modules are
  upstream, built, audited, committed and pushed. Downstream consumes the exact
  verified upstream commit and retains compatibility names with its generic
  implementation bodies removed. Both projects build and the full corollary
  remains Partial. Next formalisation work is the existing structural-header
  retention/assembly target; the normal automation sibling boundary returns
  to read-only after this explicitly authorized migration.

## 2026-09-10 — retain the variable header before structural expansion

- **Starting state:** clean and synchronized `main` at
  `2836d833533f435f0e35597626705c219dde69f8`; fetch confirmed zero divergence.
  Read the run memory, status, correspondence notes, current structural
  modules, and active `cor:all-different-csp` statement/proof. The thesis
  remained at `f1107f5` with its existing user edits preserved. The read-only
  `lean-np-hardness` sibling was clean at `db20c69`, matching its live remote;
  the existing dependency pin already supplies the needed pair-left,
  pair-right, sequential composition, and execution-bound APIs.
- **Chosen increment:** preserve the variable count before domain expansion,
  since occurrence records do not determine the number of trailing empty
  domains. Added `AllDifferentCSPVariableHeader.lean` and its root import.
  `VariableHeader.outputFinEncoding` reuses the source encoding paired with
  mathlib's standard binary `finEncodingNatBool`; `retain` returns the
  unchanged system and its domain-list length. Its decoder reuses the checked
  codecs, and `output_length_le` bounds the complete pair by `2s` cells.
- **Concrete machine:** `VariableHeaderMachine.computer` has four finite
  stacks. It explicitly scans the first three source fields, copies the third
  field's bits to a private header stack, retains every input cell, and emits
  the canonical tagged source/count pair. It preserves all domains, scope
  entries, delimiters, and repetitions; zero variables and trailing empty
  domains need no extra assumption. Every non-output stack is empty at halt.
  `variableHeader_outputsInTime` and `variableHeaderComputableInPolyTime`
  bound the exact output run by `3s+6` for full raw source length `s`.
  `runtimeCompilerVariableHeaderComputableInPolyTime` composes extraction
  from the actual Boolean compiler input, so the count is computed internally.
- **Proof corrections:** the pinned standard natural codec is named
  `finEncodingNatBool`, not `finEncodingNat`; length simplification also needs
  its underlying `encodingNatBool`. `variables` is reserved syntax when used
  as a binder, so the raw-word proof uses `countBits`. The first complete
  execution proof then checked; removed its unused `List.cons_append` simp
  argument. No unresolved machine/API error remains.
- **Correspondence and next step:** README and detailed/headline status now
  record source/count construction. The full corollary remains **Partial**.
  Next carry the retained count through the already checked source split and
  both section passes using the upstream pair-left API. Record-count
  construction, header/section assembly and framing, canonical relabelling,
  deduplicated edges, objective emission, and final compiler composition remain.
- **Verification and ending state:** the direct module check and full
  `lake build` passed (3152 jobs). All five new headline audits and every
  reported build axiom set use only `propext`, `Classical.choice`, and
  `Quot.sound`; the new module has no warnings. The null-delimited tracked/new
  inventory scan covered all 25 project Lean files with zero prohibited-code
  matches. `git diff --check` passed. This verified source/header increment is
  ready to commit and push; no sibling or thesis files were changed.

### 2026-09-10 — carry the saved variable count through both section machines

- **Starting state:** the first verified increment is committed and pushed as
  `5b1e28b8e6ebdfbac4700414f09baf8b78e0c335`. Local HEAD, tracking main, and
  the live remote ref agreed, with a clean worktree before this increment.
- **Checked composition:** added `AllDifferentCSPCountedSections.lean` and
  its root import. `sourceProcessedSectionsComputableInPolyTime` composes the
  existing splitter and both section machines at the raw source boundary.
  `processWithVariableCountComputableInPolyTime` applies the upstream generic
  pair-left API to preserve the copied standard binary count throughout that
  complete pass. `runtimeCompilerCountedSectionsComputableInPolyTime` composes
  from the actual Boolean compiler input to exactly
  `((indexedDomainOccurrences C.domains, C.scopes), C.domains.length)`.
  The complete machine has a checked polynomial bound; `3s+6` remains only the
  local header-copy bound. No generic foundations were copied or repinned.
- **Exact remaining assembly contract:** `CountedSections.finEncoding` reuses
  the existing nested pair and component encodings. The executable
  `toStructuralView` reconstructs the target from this tuple;
  `toStructuralView_ofRuntimeSystem` checks exact equality without any axioms.
  `recordCount_ofRuntimeSystem` counts every occurrence and scope, including
  repetitions and empty scopes. `recordCount_le_encode_length` charges every
  record to its encoded cells and bounds the total by the actual tuple length,
  independently of entry/index magnitude. `headerEncode_ofRuntimeSystem` and
  `raw_encode_eq_sections` identify the header and full reversed assembly
  exactly with the existing raw structural-view target. These are encoding
  identities, not an assertion that the final merge machine already exists.
- **Proof corrections:** simultaneous simplification unfolded `ofRuntimeSystem`
  before the named `recordCount_ofRuntimeSystem` rewrite could match; doing
  that rewrite first fixed the header identity. The raw-source composition
  needed `CountedSections.sectionsFinEncoding` unfolded on both sides to match
  the encoded output after simplification. The corrected direct module check
  passed without warnings. All eight new headline axiom audits use only the
  standard axioms, with the reconstruction equality axiom-free.
- **Correspondence and best next step:** synchronized the headline catalogue,
  detailed status, README, and relevant module correspondence comments,
  including a stale semantic comment that still listed paired scope processing
  as unfinished. The full corollary remains **Partial**. Next build the concrete
  record-count/merge machine over `CountedSections.finEncoding`, emit
  `CountedSections.headerEncode`, and realize `raw_encode_eq_sections` before
  composing the existing framing bridge. After that, machine-level canonical
  relabelling, deduplicated graph construction, objective emission, and final
  compiler composition remain. The sibling and active thesis were read-only.
- **Final verification and ending state:** the direct counted-section check
  and full `lake build` passed (3153 jobs). All 190 nonempty reported axiom
  sets contain only `propext`, `Classical.choice`, and `Quot.sound`; the new
  reconstruction equality is axiom-free. Neither new module has warnings.
  The prohibited-code scan covered all 26 project Lean files with zero
  matches, and `git diff --check` passed. The sibling remains clean at the
  unchanged pin, and the thesis retains its original dirty-file inventory.
  This second verified increment is ready to commit and push; record-count
  generation and raw structural assembly remain the next machine target.

### 2026-09-11 — assemble the complete structural payload

- **Starting state:** clean `main` at `e1eae4197a3d87e462934d5f4a7f6d93c2a3313e`,
  with tracking and live remote parity after fetch. The active thesis still
  has its existing user edits; its live `cor:all-different-csp` statement and
  proof retain the explicit-input, canonical relabelling, deduplicated graph,
  and polynomial construction obligations. Read-only `lean-np-hardness` is
  clean at `9852d948abae3d35c49b5ebd4021bf1627e7328c`; the new CNF encoding
  does not supply outer-record-count construction. Kept dependency pin `db20c69`.
- **Chosen increment:** separate exact singleton-header/section assembly from
  the still-missing total-row counter. Added `AllDifferentCSPStructuralAssembly.lean`
  and `AllDifferentCSPAssemblyMachine.lean`, plus root imports. The new
  `RuntimeStructuralView.payloadFinEncoding` reuses the upstream exhaustion-
  delimited counted-row decoder and the existing structural tag parser.
  It encodes every semantic field; only the redundant outer row count is
  absent. `payloadDecode_encode` proves exact recovery and
  `payloadEncode_toStructuralView_length` proves exactly three added header
  cells relative to the complete counted-section input.
- **Checked machine:** `StructuralAssemblyMachine.computer` uses four finite
  stacks to remove the pair transport tags, retain all record tags and numeric
  fields, and move the saved variable count into its singleton row.
  `structuralAssembly_outputsInTime` / `structuralAssemblyComputableInPolyTime`
  prove the exact merged output in at most `2s+3` steps for actual tuple wire
  length `s`, clearing every non-output stack. Zero variables, trailing empty
  domains, empty scopes, repetitions, and arbitrary binary payloads are covered.
  `runtimeCompilerStructuralPayloadComputableInPolyTime` composes from the
  actual Boolean compiler input to exactly `RuntimeStructuralView.ofRuntimeSystem`
  under the payload encoding, with a checked polynomial bound. The `2s+3`
  constant is only the final local pass.
- **Remaining boundary:** `raw_encode_eq_count_payload` proves that prepending
  the total row count and reversing produces the original raw encoding.
  This is an encoding identity; the count producer and its composition with
  the Boolean framing bridge remain missing. Canonical relabelling, primal-edge
  deduplication, objective emission, and end-to-end compiler assembly still
  remain. README and headline/detailed theorem status retain **Partial**.
- **Proof corrections and API evidence:** a reverse rewrite against
  `SourceOrderRawNatLists.encode` did not match; applying `List.reverse_injective`
  then the checked counted-input identity resolved the exact raw bridge.
  Simplifying `encodeNat 1` also needed `encodeNum` and `encodePosNum`.
  `section` is a reserved binder; renamed it `part`. This Lean version has no
  `List.filterMap_none`; used `List.filterMap_eq_nil_iff` for constant-none
  projections and unfolded `Function.comp_def`, then normalized body reversal
  before sequential composition. No unresolved proof/API error remains.
- **Verification and ending state:** both direct module checks and full
  `lake build` passed (3155 jobs). All nine new headline axiom audits use only
  `propext`, `Classical.choice`, and `Quot.sound`; neither new module has warnings.
  The tracked/new inventory scan covered all 28 project Lean files with zero
  prohibited-code matches. A first scan also matched the prose phrase
  “axiom audits”; declaration-sensitive scanning correctly distinguishes it
  from a project-defined axiom. `git diff --check` passed. No sibling or thesis
  files changed. This verified assembly increment is ready to commit and push.
- **Best next step:** bound this newly constructed payload and its row count
  in actual encoded length, then construct the outer row count and compose
  reversal/framing to the original Boolean structural encoding.

### 2026-09-11 — bound the assembled payload and its required outer count

- **Starting state:** the assembly increment was committed and pushed as
  `27b2ba1e9b67668ef94fb3204cc546686f28aa4d`; local HEAD, tracking main,
  and the live remote ref agreed, with a clean worktree before this increment.
- **Checked size bridge:** `RuntimeStructuralView.payloadEncode_length_le_encodedSize`
  charges each raw field bit/delimiter to the corresponding framed field,
  bounding the entire payload by the already checked Boolean structural size.
  `payloadEncode_ofRuntimeSystem_length_le_quadratic` and
  `payloadEncode_ofRuntimeSystem_length_le_compilerInput_quadratic` retain the
  `32 * (s+1)^2` bound in compact and actual compiler input bit lengths.
  These bound the exact output of the new composed structural assembly machine;
  no numeric symbol magnitude is substituted for bit length.
- **Counter input invariant:** `rowCount_le_payloadEncode_length` bounds the
  missing outer row count, including the singleton variable header, by the
  actual payload length. It reuses the existing checked counted-row length
  theorem, including the empty-record case. This is a size invariant for the
  next counting machine, not a claim that counting has been implemented.
- **Proof approach and checks:** a minimal size experiment checked before
  integration; no new failed approach or unresolved API error occurred.
  The direct module check and final `lake build` passed (3155 jobs). All four
  new headline audits use only standard axioms, and the complete build's
  203 nonempty axiom reports contain only `propext`, `Classical.choice`, and
  `Quot.sound`. Both new modules are warning-free. The final scan of all 28
  tracked/new project Lean files found no prohibited code; `git diff --check`
  passed. README, headline/detailed status, and semantic/encoding source
  correspondence notes are synchronized; `cor:all-different-csp` stays **Partial**.
- **Ending state and next step:** no sibling or active-thesis files changed;
  their HEADs remain `9852d94` and `f1107f5`, respectively, and the thesis's
  original dirty-file inventory is preserved. This second verified increment
  is ready to commit and push. Next implement the outer-row counter on the
  exact checked payload, preserve that payload, realize
  `raw_encode_eq_count_payload`, and compose the existing framing bridge.
  Relabelling, deduplicated edge construction, objective emission, and final
  compiler composition remain after that structural-format bridge.

### 2026-09-12 — compute the outer structural row count while retaining the payload

- **Starting state:** clean, synchronized `main` at
  `f0a23a0dcabf8e8ddc6bf381822a01302f6da80e`; fetch confirmed zero divergence.
  Read the run memory, theorem status, relevant source/correspondence notes,
  previous log, and the active thesis corollary and proof. The active thesis
  remained at `f1107f5` with its existing dirty-file inventory preserved.
  Read-only `lean-np-hardness` was clean at `2b546d6`, matching the live remote;
  its new SAT certificate results supply no row counter. Kept pin `db20c69`
  and reused its counted-row encoding, binary predecessor semantics, encoded
  length bounds, and standard pair codec without editing the sibling.
- **Chosen increment:** added `AllDifferentCSPRowCount.lean` and its root
  import. `StructuralCountedPayload.finEncoding` pairs the existing checked
  structural payload with mathlib's unary natural encoding.
  `encode_retain` identifies its exact canonical tagged wire. The concrete
  five-stack `StructuralRowCountMachine.computer` traverses each binary row
  length using explicit predecessor loops, saves all original fields, and
  emits one unary tally mark per row. It never substitutes a numeric value
  for the cost of reading that value's binary encoding.
- **Checked declarations:** `structuralRowCount_outputsInTime` and
  `structuralRowCountComputableInPolyTime` construct exactly
  `(view, view.records.length + 1)` in at most `20 * (s+1)^2` finite-machine
  steps for actual payload bit/delimiter length `s`. Every non-output stack
  is empty at halt. The proof includes zero variables, the singleton variable
  header, empty scopes, repeated scopes, and repeated entries. The underlying
  traversal also covers empty row lists and empty rows.
- **Failed approach and correction:** the first full traversal proof normalized
  the expected tally as `true :: replicate n true`, while the recursive run
  produced `replicate n true ++ [true]`. Using `List.replicate_succ'` rather
  than `List.replicate_succ` resolves that exact append orientation. Removed
  two unused simplifier arguments. The corrected direct check is warning-free,
  with no remaining proof/API error; failed elaborations are not evidence.
- **Verification:** the direct module check and full `lake build` passed
  (3156 jobs). All four new headline audits use only `propext`,
  `Classical.choice`, and `Quot.sound`; the full build's reported axiom sets
  contain no unexpected axiom. The scan covered all 29 project Lean files
  with zero prohibited-code matches, and `git diff --check` passed.
  README, headline/detailed status, and source correspondence notes agree.
- **Ending state and next step:** this verified increment is ready to commit
  and push. The full corollary remains **Partial**. Next compose counting from
  actual compiler input and bound the complete payload/tally pair; then convert
  the computed unary tally to the binary outer header, reverse, and frame.
  Canonical relabelling, deduplicated graph construction, objective emission,
  and final compiler composition remain after that structural-format bridge.

### 2026-09-12 — compose counted payload construction and bound its complete output

- **Starting state:** the first verified increment was committed and pushed as
  `a600f8549a88b0b15283ebeea8c5ee659fc3d3f5`; local HEAD, tracking main,
  and the live remote ref agreed, and the worktree was clean.
- **Checked composition:** `runtimeCompilerStructuralCountedPayloadComputableInPolyTime`
  uses the pinned generic sequential-machine API to compose complete payload
  construction with the new row counter. Starting from the actual Boolean
  compiler input, it constructs exactly the structural view together with
  `C.domainEntryCount + C.scopes.length + 1`, without a supplied row count.
  Its polynomial bound covers the whole composition; `20 * (s+1)^2` remains
  the local counter bound in the intermediate payload length.
- **Checked size bridge:** `StructuralCountedPayload.encode_retain_length`
  gives exact output length as payload length plus the number of rows.
  `encode_retain_length_le` bounds the pair by twice the payload length.
  `retain_ofRuntimeSystem` identifies the count with domain occurrences,
  scopes, and one singleton header. The compiler-input specialization
  `encode_retain_ofRuntimeSystem_length_le_compilerInput_quadratic` bounds
  the entire tagged output by `64 * (s+1)^2` cells in actual Boolean compiler
  input length `s`. This is an intermediate finite-alphabet output; final
  Boolean framing remains distinct.
- **Proof approach:** all five new declarations checked on the first direct
  module run, without warnings or failed approaches. The size bridge reuses
  the prior payload row-count bound; no symbol magnitude is used as bit size.
- **Verification and ending state:** the direct check and final full
  `lake build` passed (3156 jobs). All new headline axiom sets and the full
  build's 212 nonempty reports contain only `propext`, `Classical.choice`,
  and `Quot.sound`. All 29 project Lean files passed prohibited-code scanning,
  and `git diff --check` passed. README and headline/detailed status are
  synchronized. The sibling remains clean at `2b546d6`; the active thesis
  retains its original dirty-file inventory at `f1107f5`. This second verified
  increment is ready to commit and push.
- **Best next step:** convert the internally constructed unary row tally to
  canonical binary while preserving the payload, emit the outer count field,
  and compose reversal plus the existing framing bridge. The needed unary
  count is at most the payload length. No checked standalone unary-to-binary
  adapter was found in the current public upstream API; its interval enumerator
  has an internal counting loop, but no exported adapter for this boundary.
  Relabelling, deduplicated graph construction, objective emission, and final
  compiler composition remain. `cor:all-different-csp` stays **Partial**.

### 2026-09-13 — stage the computed row tally as the exact binary outer header

- **Starting state:** clean `main` at
  `7e8763f3943b3ca400935c9c7cc3f7b27402fc7b`; fetch confirmed no divergence.
  Read run memory, theorem status, source/correspondence notes, the previous
  log, and the active thesis corollary and proof. The active thesis remains
  at `f1107f5` with its existing eleven dirty files preserved. Read-only
  `lean-np-hardness` is clean at `127cf2f`, matching its live remote; the new
  exact-three-SAT normalization does not add a public unary-to-binary adapter.
  Retained pin `db20c69` and reused its binary successor semantics, encoded
  natural length bound, standard pair codec, and finite-machine composition APIs.
- **Chosen increment:** added `AllDifferentCSPBinaryHeader.lean` and its root
  import. `StructuralCountedPayload.checkedFinEncoding` treats the existing
  view/tally pair as a structural-view encoding and checks tally equality.
  The existing row counter is repackaged under that codec as
  `structuralRowCountCheckedComputableInPolyTime`; no external count is assumed.
  The five-stack `StructuralBinaryHeaderMachine.computer` saves every payload
  cell, consumes each unary mark with explicit binary carry/restore transitions,
  emits the outer count, and reverses into `RuntimeStructuralView.rawFinEncoding`.
  `structuralBinaryHeader_outputsInTime` and
  `structuralBinaryHeaderComputableInPolyTime` state an `8 * (s+1)^2` bound in
  actual complete counted-payload length `s`, with empty non-output stacks at
  halt. The internal execution proof covers zero tallies and arbitrary carries.
- **Proof corrections:** fixed a nested tactic indentation parse error;
  `encodeNat 0` needs `simp [encodeNat, encodeNum]` rather than `rfl` in this
  version, and there is no `three_mul` lemma. Addition reassociation left
  expressions such as `1+(1+(2+k))` versus `2+(2+k)` in time indices; instead
  of repeating simplifier normalization, used run monotonicity followed by
  `omega`. Earlier failed elaborations and their `sorryAx` reports are not
  completed evidence.
- **Correspondence:** synchronized README, headline/detailed status, and all
  relevant source comments, including stale text that still listed payload
  assembly and row counting as absent. The full corollary stays **Partial**.
  Next compose actual compiler-input preparation, checked row counting, binary
  header staging, and the existing Boolean framing machine. Canonical
  relabelling, deduplicated graph construction, encoded objective emission,
  and end-to-end compiler composition remain afterwards.
- **Verification and ending state:** the corrected direct module check and
  full `lake build` passed (3157 jobs). All five new headline axiom audits
  and all 217 nonempty reports in the full build use only `propext`,
  `Classical.choice`, and `Quot.sound`. The new module has no warnings.
  All 30 project Lean files passed the prohibited-code scan, and
  `git diff --check` passed. Sibling and active-thesis HEADs and dirty-file
  inventories are unchanged. This verified increment is ready to commit and
  push; the prepared composition is the next increment.

### 2026-09-13 — complete structural preprocessing in the original Boolean encoding

- **Starting state:** the first increment was committed and pushed as
  `9a08b4e945f672efcf17b5b402d48169d919c183`; local HEAD, tracking main,
  and live remote main agreed, and the worktree was clean.
- **Checked composition:** added `AllDifferentCSPStructuralCompiler.lean`
  and its root import. `structuralRawComputableInPolyTime` composes the checked
  redundant row-count pass with binary-header staging and reversal.
  `runtimeCompilerStructuralRawComputableInPolyTime` starts that complete path
  from the actual Boolean compiler input. The headline
  `runtimeCompilerStructuralViewComputableInPolyTime` adds the checked framing
  machine and constructs exactly `RuntimeStructuralView.ofRuntimeSystem`
  under its original Boolean `FinEncoding`.
- **Evidence boundary:** every structural header and intermediate wire is
  produced internally. The pinned generic composition theorem includes the
  intermediate transfer cost and yields an overall polynomial bound in actual
  compiler input length. The local `8(s+1)^2` header bound is not presented as
  the bound for the entire composition. The existing
  `ofRuntimeSystem_encodedSize_le_compilerInput_quadratic` theorem now bounds
  the actual final Boolean machine output by `32(s+1)^2` bits. Zero variables,
  trailing empty domains, empty scopes, repetitions, and arbitrary encoded
  natural symbols remain covered. The smaller header-free input is still a
  distinct representation boundary, as documented in README.
- **Proof approach:** all three new composition declarations checked on their
  first direct run without warnings. They reuse `compositionComputableInPolyTime`
  and normalize only function composition with identity. Their axiom audits
  use only `propext`, `Classical.choice`, and `Quot.sound`; no new failed
  approach or unresolved API error occurred.
- **Correspondence and next step:** synchronized README, headline/detailed
  theorem status, and source correspondence notes. Structural construction
  and original Boolean framing are now composed. The full corollary remains
  **Partial** because canonical relabelling, deduplicated graph construction,
  encoded objective emission, and composition with prime selection remain.
  Next reuse `RuntimeStructuralView.ofRuntimeSystem_domainOccurrences` and
  `indexedDomainOccurrences_values` (already checked) to specify a finite
  domain-symbol extraction pass and connect its deduplicated value set to
  `ExplicitSystem.domainValues`. Then implement the canonical rank
  `(domainValues.filter (· < a)).card + 1`, reusing the upstream binary
  comparison API and preserving equality across domains.
- **Final verification and ending state:** the direct composition check and
  final full `lake build` passed (3158 jobs). All three new headline audits
  and all 220 nonempty build axiom reports contain only `propext`,
  `Classical.choice`, and `Quot.sound`. Both new modules are warning-free.
  All 31 project Lean files passed prohibited-code scanning;
  `git diff --check` passed. The read-only sibling remains clean at `127cf2f`,
  and the active thesis retains its original eleven-file dirty inventory at
  `f1107f5`. This second verified increment is ready to commit and push.

### 2026-09-14 — connect occurrence symbols and executable ranks to the semantic compiler

- **Starting state:** clean `main` at
  `ffb9f12a5bb10e485f1d8542efe165476ff6d014`; fetch and live remote inspection
  confirmed synchronization. Read instructions, status, relevant sources,
  correspondence notes, run memory, previous log, and the active corollary and
  proof. The active thesis is at `f1107f5` with twelve pre-existing dirty files;
  its complete diff and status were saved for preservation checks. Read-only
  `lean-np-hardness` is clean at `4521457`, matching its live remote. Its new
  `BinaryEquality` kernel compares separately supplied binary stacks in
  `max(left.length,right.length)+1` steps; loading serialized pairs and repeated
  lookup remain separate obligations. Retained dependency pin `db20c69`.
- **Checked increment:** added `AllDifferentCSPSymbols.lean` and its root import.
  `DomainSymbols.extract_toFinset` identifies the exact structural symbol set
  with `ExplicitSystem.domainValues`. The executable list `rank` deduplicates
  smaller symbols before counting. `rank_extract_eq_relabelValue` proves exact
  agreement with the semantic rank; `rank_eq_iff`, `rank_lt_domainEntryPrime`,
  and `relabeled_domain` give equality, prime-bound, and per-domain guarantees.
  An ordinary kernel-checked example covers repeated shared symbols and
  nonconsecutive values. No well-formedness assumption is needed for extraction.
- **Proof correction:** simplification did not close the deduplicated filtered
  finset equality under cardinality, and `List.toFinset_map` was unavailable.
  Finset extensionality and membership simplification resolved both boundaries.
  The failed elaboration's `sorryAx` reports are not evidence; the corrected
  check has no unexpected axioms and no warnings.
- **Verification:** direct `lake env lean PhdThesisLean/AllDifferentCSPSymbols.lean`
  and full `lake build` passed (3159 jobs). All five new headline axiom audits
  and the full build's nonempty reports use only `propext`, `Classical.choice`,
  and `Quot.sound`. Project Lean sources pass the prohibited-code scan and
  `git diff --check` passes. README, status and source correspondence agree.
- **Ending state and next target:** this verified increment is ready to commit
  and push. The next increment implements symbol-field extraction while
  retaining the exact occurrence wire, then composes it through the existing
  counted sections. Deduplication/rank machine construction, deduplicated graph
  construction, objective emission, and final prime composition remain;
  `cor:all-different-csp` remains **Partial**.

### 2026-09-14 — extract domain symbols in a finite machine and compose from Boolean input

- **Starting state:** the first increment was committed and pushed as
  `51322a324c11ac6700446a77939196087c9d538b`; HEAD, tracking main, and the live
  remote ref agreed. Only this second increment's new module was untracked.
- **Checked machine:** added `AllDifferentCSPSymbolMachine.lean` and its root
  import. `DomainSymbolMachine.computer` uses four finite-alphabet stacks and
  four field phases to recognize the symbol field of each existing checked
  `[3, 0, index, value]` record. It copies the entire original occurrence wire
  and separately extracts complete symbol fields in source order. The exact
  execution proof preserves zeros, repetitions, and arbitrary binary values,
  includes the empty occurrence list, and empties all non-output stacks.
  `domainSymbolExtraction_outputsInTime` and
  `domainSymbolExtractionComputableInPolyTime` prove at most `3s+3` steps in
  the actual occurrence bit/delimiter length `s`. The raw-field and pair
  encodings are reused from the pinned dependency; no generic codec is copied.
- **Checked full-input composition:** the pinned generic pair-left API carries
  all scopes and the variable count through extraction. The headline
  `runtimeCompilerSymbolSectionsComputableInPolyTime` starts from actual
  Boolean compiler input and outputs `CountedSymbolSections.ofRuntimeSystem`.
  `symbols_ofRuntimeSystem` identifies the attached list with `domains.flatten`;
  `toStructuralView_ofRuntimeSystem` proves exact reconstruction of the original
  structural view, and `rank_symbols_eq_relabelValue` connects these internally
  produced symbols to the semantic compiler's rank. The composition includes
  every preprocessing and transfer cost; its polynomial bound is distinct
  from the local `3s+3` extraction bound.
- **Checked sizes:** `DomainSymbolExtraction.symbolsEncode_length_le` charges
  extracted fields to their original encoded cells. Both local and complete
  `retain_encode_length_le` theorems bound the augmented encoding by twice its
  input length, including scopes and the variable count in the complete case.
  This intermediate uses finite tagged alphabets, not a new claimed Boolean
  encoding or a magnitude-based arithmetic cost model.
- **Proof corrections:** the initial empty scan goal needed the pure trace
  unfolded before the transition tactic; the value-phase bit induction needed
  substitution before simplifying its hypothesis; the final `omega` bound
  needed the local input alias unfolded. These local corrections resolved all
  three errors. The machine and full-input composition then passed direct
  `lake env lean` checks without warnings; all new audits contain only standard
  axioms, and the exact reconstruction theorem is axiom-free.
- **Next target:** implement deduplicated symbol membership and rank counting
  on the extracted source-order raw fields, while retaining the original
  sections. The sibling's new `BinaryEquality.natural_evalsToInTime` is a
  reusable separately-loaded-stack kernel; a checked serialized-field loader
  and repeated membership driver are still needed before using it for this
  target. Review the upstream pin when integrating that API; do not copy the
  generic equality kernel or edit the sibling from this automation. Then prove
  the finite machine computes `DomainSymbols.rank`, construct deduplicated
  edges and objective rows, and compose prime selection. The full corollary
  remains **Partial**.
- **Final verification and ending state:** direct machine and composition
  checks and the final full `lake build` passed (3160 jobs). All 232 nonempty
  axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`;
  both new modules are warning-free. All 33 project Lean files pass the
  prohibited-code scan; its sole raw text match is an existing explanatory
  comment about axiom audits. `git diff --check` passes. README, headline and
  detailed status, source correspondence, and this log are synchronized.
  The active thesis's full binary diff and twelve-file status inventory match
  the starting snapshots exactly; the read-only sibling remains clean at
  `4521457`. This second verified increment is ready to commit and push.

### 2026-09-15 — decide membership in serialized domain-symbol fields

- **Starting state:** clean `main` at `e643092c8926d07bca2cc804943aa27bd56440a8`;
  a fresh fetch and live remote check agreed, so no fast-forward was needed.
  The active thesis remained at `f1107f5` with its twelve pre-existing dirty
  files preserved. Its active `cor:all-different-csp` statement and proof were
  reread, including canonical relabelling and deduplicated conflicts.
- **Read-only upstream review:** `lean-np-hardness` was clean at published
  `ad20a2e92ec5eb85379ac31df255671416f83b3d`. Its new
  `PreservingBinaryEquality.whole_list` preserves the query while consuming a
  candidate, but has no serialized loader or membership traversal. Updated
  only this project's dependency pin from `db20c69` to `ad20a2e`; the Lean
  toolchain, mathlib revision, and other package pins are unchanged. The
  sibling checkout was not edited. Initial sandboxed network attempts failed
  to resolve GitHub; the authorized network-capable fetch and update succeeded.
- **Checked increment:** added `AllDifferentCSPSymbolMembership.lean` and its
  root import. `DomainSymbolMembership.finEncoding` reuses the standard
  binary-natural and source-order raw-field encodings in the existing tagged
  pair codec. `SymbolMembershipMachine.computer` parses this complete wire,
  loads and compares every candidate, restores the query between comparisons,
  accumulates the membership Boolean, and empties all non-output stacks.
  `domainSymbolMembership_outputsInTime` and
  `domainSymbolMembershipComputableInPolyTime` prove exactly `contains` in at
  most `6 * (s+1)^2` steps for the complete tagged input length `s`. Empty
  lists, zero, repetitions, unequal word lengths, and all loading/cleanup
  costs are included. No numeric-magnitude bound or supplied stack alignment
  is assumed.
- **Reuse boundary:** the comparison statements and exact execution theorem
  come from the upstream preserving kernel. The local lift only embeds those
  statements in the CSP parser, preserves its input and finite control, and
  redirects kernel halt to the next membership iteration. Both loaded words
  are reversed, so equality remains exact without extra reversal passes.
  `compare_iterate` handles only successful finite runs, allowing the kernel's
  halt to return to the driver without assuming halted steps still commute.
- **Proof corrections:** Lean has no `namespace Alias := ...` syntax, and
  `stacks` is reserved; use the imported namespace and `stackContents`.
  The dependent stack update needed substitution in its equal-index case.
  The lifted iteration needed an explicit `step`-shaped hypothesis and the
  fixed-point fact for iteration from `none`. Arithmetic reassociation was
  closed with `omega`; encoded pair length uses its checked length theorem,
  not definitional equality. Corrected direct checks have no warnings or
  unexpected axioms; failed elaborations are not completion evidence.
- **Verification:** the direct module check and full `lake build` passed
  (3163 jobs); the build has 234 nonempty-format axiom reports, all using only
  `propext`, `Classical.choice`, and `Quot.sound`. All 34 project Lean files
  pass the comment/string-aware prohibited-code scan, and `git diff --check`
  passes. README, theorem status, and source correspondence comments retain
  the full corollary as **Partial**. The final full build also passed (3163
  jobs) after synchronizing those correspondence comments.
- **Ending state and next target:** this completed membership increment is
  ready for commit and push. The next small increment
  connects its Boolean to the canonical-rank recurrence and establishes the
  exact query/tail bit-size boundary. A repeated deduplication/rank machine,
  retention of the remaining compiler sections, deduplicated graph construction,
  objective emission, and final prime-selection composition remain.
- **Run time:** 2026-09-15 05:29 AEST (2026-09-14 19:29 UTC).

### 2026-09-15 — connect membership to canonical rank steps and exact field sizes

- **Starting state:** the membership increment was committed and pushed as
  `1c9739abea8d76513b4bd4102ca39a606a15477f`; HEAD, origin/main, and the
  live remote main ref agreed, with a clean worktree before this increment.
- **Checked increment:** added `AllDifferentCSPSymbolRankStep.lean` and its
  root import. `DomainSymbolMembership.contains_extracted` connects the exact
  machine predicate to `ExplicitSystem.domainValues`. `dedup_cons` identifies
  the predicate with the branch that removes a repeated symbol.
  `DomainSymbols.rank_cons` and `DomainSymbolMembership.rank_cons` prove that
  a smaller symbol contributes one position only at its final source-order
  occurrence. This connects the checked membership Boolean directly to the
  existing canonical semantic rank, including repeated values across domains.
- **Exact size boundary:** `input_cons_length` proves that the query/tail
  encoding is precisely one delimiter shorter than the corresponding original
  raw field stream. `tailMembership_outputsInTime` therefore reuses the
  concrete membership machine with bound `6 * r^2` for that original stream
  length `r`. The query's bits remain charged. `dedup_fields_length_le` uses
  `List.dedup_sublist` and the sublist-preserving field encoding to show that
  deduplication never enlarges the binary wire, without bounds on numeric
  symbol magnitudes. This is a size theorem, not a deduplication time theorem.
- **Verification:** the direct rank-step module check passed without warnings;
  all six new headline axiom reports use only `propext`, `Classical.choice`,
  and `Quot.sound`. The final full `lake build` passed (3164 jobs), with 240
  nonempty-format axiom reports containing only those standard axioms. All
  35 project Lean files pass the comment/string-aware prohibited-code scan,
  and `git diff --check` passes. Ordinary kernel-checked examples cover zero,
  absence, an empty list, and repeated smaller values contributing just once.
  The exploratory rank proof checked on its first attempt; unused simp
  arguments were removed before the final direct check.
- **Preservation:** the active thesis's complete binary diff and twelve-file
  status inventory exactly match the starting snapshots. The read-only
  sibling remains clean at `ad20a2e`; no files there were edited. README,
  headline and detailed theorem status, and the new module's correspondence
  note keep the full `cor:all-different-csp` **Partial**.
- **Ending state and next target:** this second verified increment is ready
  to commit and push. Implement a repeated rank driver that retains the
  remaining symbol stream and target, applies the checked membership test
  against each tail, compares the symbol with the target using the binary
  comparison API, and increments only for a new smaller symbol. Prove exact
  agreement with the recurrence and charge all copying and loop costs before
  claiming polynomial-time ranking. Retention/composition with the original
  sections, deduplicated primal edges, objective rows, and prime selection
  still remain before the full corollary is complete.
- **Run time:** 2026-09-15 05:32 AEST (2026-09-14 19:32 UTC).

### 2026-09-16 — load serialized symbol comparisons into the checked binary kernel

- **Starting state:** clean `main` at `55e71e50c3ee6170060aa628a3b2ecdb1f1a821d`;
  fetch confirmed equality with `origin/main`. The active thesis remained at
  `f1107f5` with twelve existing dirty files, including the current all-different
  proof; its status and binary diff were snapshotted and left untouched.
- **Read-only dependency review:** the sibling is clean at published
  `11479ccca957fe8d460d3fc7b4a5dcf1f2fa5e1c`. Its new `FrameExtraction` kernel
  extracts a length-framed Boolean payload while retaining a suffix; this is
  a different input contract from the tagged symbol pair. The existing pinned
  `BinaryNatPair` codec and `binaryLEComputableInPolyTime` supply the aligned
  comparison boundary but no tagged-pair loader. Kept pin `ad20a2e` and reused
  these APIs without editing the sibling or duplicating its comparison kernel.
- **Checked increment:** added `AllDifferentCSPSymbolComparison.lean` and its
  root import. `DomainSymbolComparison.finEncoding` reuses the checked tagged
  pair of standard binary naturals. The seven-stack `SymbolComparisonLoader`
  reads both words, restores their bit order, aligns corresponding positions,
  and restores the final stream order. Exhausted sides carry explicit `none`
  padding, including the two-zero empty-word case. All work stacks are empty
  and finite control is reset at halt.
- **New declarations:** `domainSymbolAlignment_outputsInTime` and
  `domainSymbolAlignmentComputableInPolyTime` prove exact canonical aligned
  output in at most `4s+5` finite-machine steps for complete serialized input
  length `s`. `domainSymbolAlignment_output_length_le` bounds the entire
  output by that input length; the exact aligned length is the maximum of
  the two bit lengths. No bound on numeric symbol magnitude is assumed.
- **Proof corrections:** `rfl` did not unfold the imported `zipBits` empty
  case; explicit simplification of that definition resolved both the length
  base case and the terminal alignment configuration. No repeated failed
  approach, unproved assumption, or placeholder was retained.
- **Verification:** direct module check passed without warnings; full
  `lake build` passed (3166 jobs). All 243 nonempty-format axiom reports use
  only `propext`, `Classical.choice`, and `Quot.sound`; all 36 project Lean
  files passed the comment/string-aware prohibited-code scan. `git diff --check`
  passed. README and theorem status describe the constructed loading boundary
  and keep `cor:all-different-csp` **Partial**.
- **Ending state and next target:** this verified increment is ready to commit
  and push. Compose strict comparison using the existing less-or-equal kernel,
  then connect that computed bit and tail membership to the rank recurrence.
  The repeated rank driver, retained-section composition, deduplicated edges,
  objective emission, and final prime-selection composition remain pending.
- **Run time:** 2026-09-16 05:23 AEST (2026-09-15 19:23 UTC).

### 2026-09-16 — compose strict symbol comparison with a complete linear bound

- **Starting state:** the loader increment was committed and pushed as
  `145940f2136e0d13e2b924edccbbc86b94a385ae`. HEAD, `origin/main`, and live
  remote main agreed before this increment.
- **Checked increment:** `alignedSymbolLessComputableInPolyTime` reuses
  `binaryLEComputer`, with explicit finite-alphabet equivalences swapping
  aligned components and complementing the kernel's result. This proves
  strict comparison of the original symbol and target without introducing a
  second arithmetic implementation. The decoded result is exactly
  `DomainSymbolComparison.less`, including zero and equal inputs.
- **Complete local runtime:** `domainSymbolLessComputableInPolyTime` uses
  the pinned `compositionMachine_outputsInTime` execution theorem to compose
  the loader and comparison kernel. Its explicit `9s+10` bound includes all
  loading, alignment, reversal, and intermediate transfer costs for serialized
  pair length `s`. The proof combines `4s+5` loading, `m+1` comparison, and
  `4m+4` transfer, with checked aligned length `m ≤ s`.
  `domainSymbolLess_time` exposes that exact polynomial evaluation. The output
  equivalence converts the kernel bit to the standard Boolean meaning; the
  theorem does not omit that recoding.
- **Rank correspondence and size:** `DomainSymbolComparison.rank_cons`
  connects the now-checked strict-comparison and membership bits to the
  semantic rank recurrence. `input_head_length` proves the exact equation
  between the complete target/symbol query, its comparison pair, the head
  delimiter, and remaining raw fields. `input_length_le_rank_query` gives
  the resulting local size bound without assuming small numeric values.
  These contracts do not assert that a machine already retains or repeatedly
  extracts those pairs.
- **Proof corrections:** the Boolean negation needed parentheses around the
  whole negated value in an equality: otherwise Lean parsed the equality
  under `!` and coerced it to a Boolean. Literal polynomial coefficients
  simplify with `Polynomial.eval_ofNat`; `eval_natCast` alone left the
  coefficients opaque to `omega`. Explicit rewriting staged the aligned
  swap before applying the imported execution theorem. Corrected module
  checks contain no warnings, unfinished proofs, or unexpected axioms.
- **Verification:** direct module check and final full `lake build` passed
  (3166 jobs). All 249 nonempty-format axiom reports use only `propext`,
  `Classical.choice`, and `Quot.sound`; all 36 project Lean files passed the
  comment/string-aware prohibited-code scan; `git diff --check` passed.
  README, theorem status, and module correspondence remain synchronized, and
  `cor:all-different-csp` remains **Partial**.
- **Preservation:** the active thesis's binary diff and twelve-file status
  inventory exactly match their starting snapshots. The read-only sibling
  remains clean at `11479cc`; the dependency pin remains `ad20a2e`.
- **Ending state and best next step:** this second verified increment is ready
  to commit and push. Build the repeated rank driver: retain the target and
  remaining source, copy the head/tail query for membership, stage the checked
  symbol/target pair for strict comparison, and increment only for a smaller
  symbol absent from its tail. Charge all retention/copying and loop costs.
  Then compose ranks with the preserved compiler sections; deduplicated primal
  edges, objective emission, and final prime selection still remain.
- **Run time:** 2026-09-16 05:29 AEST (2026-09-15 19:29 UTC).

### 2026-09-17 — prepare all predicate inputs for one canonical-rank iteration

- **Starting state:** clean `main` at `579f819f2af9ddc0dc3de5d9b88b24c889a0e30e`;
  fetch confirmed equality with `origin/main` and live remote main. The active
  thesis remained at `f1107f5`, with twelve existing dirty files, including
  the current all-different proof. Its status and binary diff were snapshotted.
- **Read-only dependency review:** `lean-np-hardness` was clean at published
  `4409f67`. Its new `FrameComparisonMachine` composes framed extraction and
  query-preserving equality, but that framed/preloaded interface differs from
  the current tagged source-order rank query. Reused the already pinned
  `ad20a2e` encoding and composition APIs; no dependency or sibling edits.
- **Checked increment:** added `AllDifferentCSPRankQueries.lean` and the root
  import. `RankQueries.inputFinEncoding` uses exactly the existing
  `(target, symbol :: tail)` wire; its decoder rejects an empty symbol list.
  The eight-stack `RankQueryMachine.computer` copies each target, symbol, and
  tail cell into two finite buffers and emits the canonical nested pair
  `((symbol, tail), ((symbol, target), (target, tail)))`. No pre-split queries
  or free input copies are assumed. Every work stack is empty at halt.
- **New declarations:** `rankQueries_outputsInTime` and
  `rankQueriesComputableInPolyTime` prove the complete preparation in at most
  `3s+5` steps for actual serialized rank-input length `s`.
  `RankQueries.output_length` proves the exact equation `output + 2 = 2s`:
  every payload cell is copied twice and the consumed head delimiter is
  discarded. Zero targets/symbols, empty tails, repetitions, and unbounded
  binary magnitudes are included in the checked proofs.
- **Proof corrections:** `EvalsToInTime.refl` needs explicit function and
  configuration arguments. Final output simplification left partially applied
  `tag` functions under `List.map`; `rfl` closed the remaining definitional
  equality. A redundant sequencing linter warning was removed. Failed-check
  axiom output was discarded; the corrected direct check has no `sorryAx`.
- **Verification:** direct module check passed without warnings; full
  `lake build` passed (3167 jobs). All 253 nonempty-format axiom reports use
  only `propext`, `Classical.choice`, and `Quot.sound`; the comment/string-aware
  prohibited-code scan passed all 37 project Lean files. `git diff --check`
  passed. README, theorem status, and source correspondence were synchronized;
  `cor:all-different-csp` remains **Partial**. The thesis binary diff and sibling
  status still match their starting snapshots.
- **Ending state and next target:** this increment is verified for commit and
  push. Next compose membership and comparison through the existing pair
  adapters while retaining `(target, tail)`, connect their outputs to
  `rank_cons`, and prove that the retained wire strictly shrinks. The repeated
  loop, empty-list branch, accumulator, full-input composition, deduplicated
  edges, objective emission, and final prime-selection composition remain.
- **Run time:** 2026-09-17 05:25 AEST (2026-09-16 19:25 UTC).

### 2026-09-17 — execute both rank predicates and retain a strictly smaller query

- **Starting state:** the preparation increment was committed and pushed as
  `7a0fa6063938b366779dbc78e51e86f0e187984e`. HEAD, `origin/main`, and the
  live remote main ref agreed before this increment.
- **Checked increment:** added `AllDifferentCSPRankPredicates.lean` and its
  root import. `rankPredicatesComputableInPolyTime` composes the checked
  preparation with `domainSymbolMembershipComputableInPolyTime` and
  `domainSymbolLessComputableInPolyTime`. The pinned upstream
  `MachineAdapters.pairReductionComputableInPolyTime` and
  `pairRightComputableInPolyTime` preserve all unconsumed data. The exact result
  is `(symbol ∈ tail, (symbol < target, (target, tail)))`, with Boolean
  predicates and the canonical nested-pair encoding. The composed polynomial
  accounts for copies, predicate runs, transfers, and output reassembly; the
  preparation pass's `3s+5` bound is not claimed for this whole composition.
- **Rank and size correspondence:** `RankPredicates.rank_step` identifies the
  two machine-produced bits with the rank recurrence: count a smaller symbol
  only when it does not occur in the tail. `remaining_length` proves the
  retained wire loses exactly the head symbol's binary length plus its
  delimiter; `remaining_length_lt` therefore holds even for a zero head.
  `output_length` counts the two Boolean cells exactly, and `output_length_le`
  bounds the entire result by `s+1` for original rank-query length `s`.
- **Proof corrections:** output composition initially stopped at the local
  `remaining` encoding alias and `RankPredicates.outputFinEncoding`; unfolding
  both in the final `simpa` resolved it. The Boolean-length proof needs
  `encodeBool` unfolded. Adding `Nat.add_comm` to this simplification left
  `1+(1+n)=2+n`; the smaller `simp` set closes the original goal directly.
  An unnecessary following `omega` caused `No goals to be solved` in one full
  build and was removed. The subsequent complete build is the final evidence.
- **Verification:** final `lake build` passed (3168 jobs). All 258
  nonempty-format axiom reports use only `propext`, `Classical.choice`, and
  `Quot.sound`; all 38 project Lean files passed the comment/string-aware
  prohibited-code scan. Both new modules are warning-free, and
  `git diff --check` passed. README, theorem status, and new module
  correspondence are synchronized; `cor:all-different-csp` remains **Partial**.
- **Preservation:** active thesis status and binary diff exactly match the
  starting twelve-file snapshots. The read-only sibling is still clean at
  `4409f67`; its status and binary diff are unchanged. The dependency remains
  pinned to `ad20a2e`, with no toolchain changes.
- **Ending state and best next step:** this second increment is verified for
  commit and push. Build the finite repeated rank loop over the shrinking
  target/tail wire: handle empty lists, retain a binary or unary accumulator,
  use the checked predicate bits to increment, and charge all loop/control
  and accumulator costs. Prove agreement with `DomainSymbols.rank`, then
  compose with the retained compiler sections. Primal-edge deduplication,
  objective emission, and final prime-selection composition remain pending.
  No new missing upstream API was established; the blocker is the still
  unconstructed loop, rather than either local predicate or input staging.
- **Run time:** 2026-09-17 05:28 AEST (2026-09-16 19:28 UTC).


### 2026-09-18 — conditionally update the rank accumulator in linear time

- **Starting state:** clean `main` at
  `d88106f97672b44f6cfca86f0eff325ae0461ad8`; fetch and live remote lookup
  confirmed upstream parity. Read AGENTS, status, relevant README/source
  correspondence, prior log/memory, and the active all-different theorem and
  proof. The active thesis stayed at `f1107f5` with twelve existing dirty
  files; its binary diff SHA-256 is unchanged.
- **Read-only dependency review:** sibling `lean-np-hardness` started clean at
  `c0a50ea`. Its certificate-count initialization and zero test retain a framed
  binary count; that interface does not implement our source-order rank loop.
  Its separate task advanced it to `7f83b99` during this run, adding framed
  comparison with count retention. Reviewed that interface too; it still leaves
  traversal control separate. No sibling edits or dependency/toolchain changes
  were made here. Reused pinned `ad20a2e` encodings and machine APIs.
- **Checked increment:** added `AllDifferentCSPRankAccumulator.lean` and root
  import. `RankAccumulator.update` consumes membership and strict-order bits,
  retains the target/tail query, and adds one unary cell exactly for a smaller
  symbol absent from its tail. The concrete three-stack machine handles empty
  queries, zero tallies, both Boolean choices, ordering, and complete cleanup.
- **Declarations:** `RankAccumulator.input_length` and `output_length` charge
  all predicate bits, query cells, and unary tally cells. The headline
  `rankAccumulator_outputsInTime` and `rankAccumulatorComputableInPolyTime`
  prove a bound of `2s` finite-machine steps in the complete input wire length.
  This is the conditional update pass, not the runtime of the whole rank loop.
- **Proof corrections:** Lean rejects `simp [← unaryDecodeNat]` because a
  definition cannot be refolded by that modifier; used the checked
  `unaryEncodeNat_eq_replicate_true` lemma. The zero-count execution case
  needed `unaryEncodeNat` reduced before the machine-step simplifier.
  `convert` discharged the output configuration definitionally, so the next
  goal was the arithmetic time equation, not another configuration equality.
  Removed an extra `omega` after a closing `simp`, plus unused simp arguments.
  The first failed direct check was stopped after these errors appeared;
  failed-build axiom reports are not completion evidence.
- **Verification:** final `lake build` passed (3169 jobs). All 262 reported
  axiom lists use only `propext`, `Classical.choice`, and `Quot.sound`; the new
  module has no warnings. The comment/string-aware prohibited-code scan passed
  all 40 current project Lean sources, including the next unimported working
  module; only the accumulator increment is claimed checked here.
  `git diff --check` passed. README and THEOREM_STATUS are synchronized, with
  `cor:all-different-csp` still **Partial**.
- **Ending state and next target:** this increment is verified for commit and
  push. Compose the retained-accumulator predicate pass with this machine,
  prove the rank invariant and nonexpansion of the full serialized state, and
  connect its recursive specification to the semantic canonical rank. The
  finite repeated driver, empty-list control, and full compiler composition
  remain pending.
- **Run time:** 2026-09-18 01:20:47 UTC.


### 2026-09-18 — compose a complete rank iteration and prove its counting invariant

- **Starting state:** the preceding accumulator increment was committed and
  pushed as `4e54067bfd4b16c0d97086a5cbba731b962baca6`. Local HEAD,
  `origin/main`, and the live remote main ref agreed. Only this run's next
  untracked iteration module remained in progress.
- **Checked increment:** added `AllDifferentCSPRankIteration.lean` and root
  import. `rankIterationComputableInPolyTime` lifts the checked predicate
  machine over a retained unary accumulator with upstream
  `pairReductionComputableInPolyTime`, then composes the conditional update
  through `compositionComputableInPolyTime`. The source is the original
  nonempty target/symbol-list query paired with its tally; its output is
  exactly the target/tail query and updated tally. The polynomial charges
  preparation, both predicates, all copies, transfers, and reassembly.
  The preceding pass's `2s` bound is not claimed for this full iteration.
- **Semantic and size evidence:** `RankIteration.rank_invariant` preserves
  tally plus remaining canonical rank. `remaining_symbols_length` removes
  exactly one symbol. `output_length_balance` gives the exact equation
  `output + headBits + 1 = input + contribution`; `output_length_le` proves
  nonexpansion of the complete state including the tally. A counted zero head
  can leave the wire length equal, so termination uses remaining list length.
- **Executable loop specification:** `RankIteration.finish` tail-recursively
  applies this step and returns the tally for an empty list. `finish_add_one`
  proves its accumulator invariant; `finish_one_eq_rank` and
  `finish_extracted_eq_relabelValue` identify the result with canonical rank
  and the thesis compiler's relabelling. `finish_le_count_add_length` bounds
  the unary result by starting tally plus explicit occurrences, independently
  of symbol magnitude. Kernel-checked examples cover repetitions, zero values,
  and empty lists. These are semantic proofs for executable recursion, not a
  finite-machine running-time theorem for the whole repeated loop.
- **Verification and corrections:** the targeted module build passed on its
  first attempt (3142 jobs). Removed one unused `Nat.add_left_comm` simp
  argument; the final full `lake build` then passed (3170 jobs). All 269
  reported axiom lists use only `propext`, `Classical.choice`, and `Quot.sound`.
  Both new modules are warning-free. All 40 project Lean sources passed the
  comment/string-aware prohibited-code scan, and `git diff --check` passed.
  README and THEOREM_STATUS record the checked iteration and remaining driver
  boundary; the full `cor:all-different-csp` stays **Partial**.
- **Preservation:** the active thesis remains at `f1107f5`; its twelve dirty
  files and binary diff match the starting snapshot exactly. The separately
  advanced sibling is clean at `7f83b99` and was only read by this task.
  Dependency pin `ad20a2e` and all toolchains are unchanged.
- **Ending state and best next step:** this increment is verified for commit
  and push. Construct a finite repeated driver that initializes tally one,
  detects empty symbol lists while retaining the query, invokes the checked
  iteration otherwise, and returns the final tally. Use strict symbol-count
  decrease and the nonexpanding full-state bound to charge every repetition,
  transfer, branch, and cleanup. Then compose canonical relabelling with the
  retained compiler sections. Primal-edge deduplication, objective emission,
  and final prime-selection composition still remain. No new missing upstream
  API was established; the finite loop/control construction is still pending.
- **Run time:** 2026-09-18 01:24:22 UTC.


### 2026-09-19 — initialize the rank loop from the complete query

- **Starting state:** clean `main` at
  `21e5ef05f44d1ff0b5890c3d67a363402020b236`. Fetch, local tracking ref,
  and live remote main agreed. Read AGENTS, status, relevant README and Lean
  source correspondence, prior log/memory, and the active thesis statement
  and proof. The thesis was at `f1107f5` with twelve pre-existing dirty files;
  its binary diff SHA-256 was
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Read-only dependency review:** sibling `lean-np-hardness` was clean at
  `7f83b99`. Reviewed its certificate-count initialization/test and framed
  comparison interface: these retain an extracted binary certificate count,
  whereas our rank state has exhaustion-delimited source fields and a unary
  accumulator. They do not directly implement this rank control pass.
  Reused pinned `ad20a2e` encodings and machine APIs; made no sibling edits,
  dependency changes, or toolchain changes.
- **Checked increment:** added `AllDifferentCSPRankInitialization.lean` and
  its root import. `RankInitialization.seed` appends tally one to the complete
  target/symbol query. The concrete three-stack machine retains every query
  cell, restores source order, and clears its work stacks, including for the
  entirely empty encoding of target zero and no symbols.
- **Declarations:** `rankInitialization_outputsInTime` and
  `rankInitializationComputableInPolyTime` prove a `2s+2` bound in the actual
  query wire length. `RankInitialization.output_length` proves exactly one
  added cell; `finish_initialize` connects the constructed state to the
  already checked semantic canonical rank. This is initialization, not the
  full finite repeated loop.
- **Failed approach and correction:** Lean reserves the identifier
  `initialize` as a command; declaring `def initialize` produced parser errors
  and downstream unknown identifiers. Renamed it `seed`, then rebuilt.
  Removed an unnecessary `<;>` tactic linter warning. Failed-build axiom
  reports were discarded; only the subsequent successful audits count.
- **Verification:** targeted build passed (3143 jobs), then full `lake build`
  passed (3171 jobs). All 273 reported axiom lists contain only `propext`,
  `Classical.choice`, and `Quot.sound`. The new module has no warnings.
  The comment/string-aware prohibited-code scan passed all 42 project Lean
  sources (including the next unimported control module, not claimed checked
  here). `git diff --check` passed. README and THEOREM_STATUS agree with the
  build; `cor:all-different-csp` remains **Partial**.
- **Ending state and next step:** verified initializer ready for commit and
  push. Next check the empty-list control pass while retaining the complete
  target/symbol/tally state, especially zero-valued symbol fields. Repeated
  iteration, final tally output, and full compiler composition remain open.
- **Run time:** 2026-09-18 19:22:37 UTC (2026-09-19 05:22:37 AEST).


### 2026-09-19 — check rank-loop entry, empty-list testing, and tally exit

- **Starting state:** initializer committed and pushed as
  `0353503840b39778c075bb9e631857f62fbb348d`. Local HEAD, `origin/main`, and
  the live remote main ref agreed. Only the next untracked control module
  remained in progress.
- **Checked control increment:** added `AllDifferentCSPRankControl.lean`.
  `rankControl_outputsInTime` and `rankControlComputableInPolyTime` prove
  that the concrete three-stack machine emits a nonempty-symbol-list bit and
  the unchanged target/symbol/tally state in `2s+2` steps for its full encoded
  length `s`. All copies, order restoration, and work-stack cleanup are
  included. `RankControl.output_length` gives exactly one added output cell.
- **Branch correspondence:** `RankControlMachine.source_present` proves
  that detecting source-field tags computes the exact branch bit. A zero
  symbol has no binary payload but still has its delimiter; it must and does
  select the nonempty branch. `RankControl.nonempty_encode` identifies the
  retained nonempty wire definitionally with the existing checked iteration
  input. `inspect_nil` and `inspect_cons` specify both outcomes, including
  zero tallies and arbitrary target/symbol magnitudes.
- **Checked entry composition:** `rankEntryComputableInPolyTime` reuses the
  pinned upstream sequential-machine API to compose initialization and the
  test from the original target/symbol query. The composed polynomial includes
  the intermediate transfer; the local `2s+2` bounds are not claimed for this
  combined entry machine.
- **Checked exit increment:** added `AllDifferentCSPRankFinalization.lean`.
  `rankFinalization_outputsInTime` and
  `rankFinalizationComputableInPolyTime` project the unary tally and clear the
  complete query in `s+1` steps. `output_length_le` proves nonexpansion.
  `result_eq_finish_of_empty` connects that output to the recursive rank
  result only when the checked nonempty-list bit is false. Projecting an
  arbitrary nonempty state's tally is not claimed to compute its final rank.
- **Proof corrections:** removed one unused encoding abbreviation from the
  test's simp list. In the exit proof, simplification left
  `List.filterMap (fun _ => none) query` unevaluated under reverse/append.
  Proved this concrete discarded-query list equals `[]` using the standard
  `List.filterMap_eq_nil_iff` simplification, then supplied that equality to
  the final wire normalization. The subsequent successful audit excludes all
  failed-build axiom reports.
- **Verification:** targeted control build passed (3144 jobs), and the final
  exit module build passed (3145 jobs). Final full `lake build` passed
  (3173 jobs); all 283 reported axiom lists use only `propext`,
  `Classical.choice`, and `Quot.sound`. All three new modules are warning-free.
  The comment/string-aware prohibited-code scan passed all 43 project Lean
  sources; `git diff --check` passed. Root imports, README and THEOREM_STATUS
  are synchronized; the full `cor:all-different-csp` remains **Partial**.
- **Preservation:** thesis HEAD remains `f1107f5` and its binary diff SHA-256
  matches the starting snapshot exactly; all twelve unrelated dirty files
  are preserved. The sibling remains clean at `7f83b99`. Neither repository
  was edited by this task. Dependency pin `ad20a2e` and toolchains unchanged.
- **Ending state and best next step:** entry, nonempty testing, and tally exit
  are checked and ready for commit/push. Implement the finite driver that
  consumes the branch bit, invokes `rankIterationComputableInPolyTime` on
  the unchanged nonempty wire, transfers the resulting state back to the
  test, and calls finalization on the empty branch. Bound repetitions by
  strict symbol-count decrease and use the existing full-state nonexpansion
  to bound each pass and all transfers. No missing upstream API was newly
  established. Composition with retained compiler sections, primal-edge
  deduplication, objective emission, and prime selection remains afterward.
- **Run time:** 2026-09-18 19:27:14 UTC (2026-09-19 05:27:14 AEST).

### 2026-09-20 — execute a complete rank cycle inside finite loop control

- **Starting state:** clean `main` at `97f6f25e94c7356d6c66ee40a62cb5286a262f8a`;
  fetched `origin`, verified `0 0` ahead/behind and matching live remote main.
  Read AGENTS, current status/README, the Lean rank pipeline and supporting
  modules, prior log/memory, and the active thesis corollary/proof. Thesis
  HEAD is `f1107f5`, with twelve unrelated dirty files and binary diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Read-only sibling review:** `lean-np-hardness` is clean at `d7a1bc1`.
  Its new `CertificatePredecessor.natural_evalsToInTime` and
  `list_tail_evalsToInTime` preserve framed traversal data but do not supply
  this tagged rank loop. Reviewed the checked embedding, composition, transfer,
  and polynomial-monotonicity APIs. Kept dependency pin `ad20a2e`; neither
  sibling nor thesis was edited.
- **Increment:** added `AllDifferentCSPRankLoopMachine.lean`. Its finite
  controller reuses `rankIterationComputableInPolyTime` as its complete body.
  `body_run` proves exact execution with a reached body halt redirected to
  the live collection continuation. `enter_run` scans the preserved state,
  uses the existing `source_present` criterion (including zero delimiters),
  and loads the body in original order. `return_run` restores the body's
  output and clears its output/scratch stacks before the next scan.
  `iteration_cycle` checks the whole cycle in `P(s) + 2s + 2t + 4` steps for
  complete input/output wire lengths `s,t` and the existing body polynomial P.
  `exit_run` returns the exact unary tally from the empty branch in `2s+2`
  steps; every non-output stack is empty. Zero target/tally are covered.
- **Proof corrections:** used `stackContents` after accidentally reusing the
  reserved parser token `stacks`. Alphabet equivalences point from machine
  alphabets to encoded alphabets, so loading uses `.symm` and collection uses
  the forward equivalence. Dependent single-stack contents need the same
  equality transport as `initList`/`haltList`. For the return wire, explicitly
  typed `List.append` avoids an alias-related HAppend elaboration failure;
  `List.append_eq`, `List.map_id_fun'`, and `← List.map_reverse` normalize it.
  Unfold the two local encoding aliases before arithmetic compares lengths.
  Failed-check axiom reports were discarded; only successful audits count.
- **Verification:** direct module check and full `lake build` passed (3174
  jobs). All 286 reported axiom lists use only `propext`, `Classical.choice`,
  and `Quot.sound`; the new module is warning-free. Comment/string-aware
  prohibited-code scan passed all 44 project Lean sources; diff checks passed.
  Root imports, README, and THEOREM_STATUS synchronized. The full
  `cor:all-different-csp` remains **Partial**.
- **Ending state and next step:** checked finite cycles and exit ready for
  commit/push. Next induct on the remaining symbol list, reuse full-state
  nonexpansion and upstream polynomial monotonicity, charge every cycle and
  final scan, and package the complete repeated rank machine. Full compiler
  relabelling, edge deduplication, objective emission, and final prime
  selection composition remain afterward.
- **Run time:** 2026-09-19 19:25:11 UTC (2026-09-20 05:25:11 AEST).

### 2026-09-20 — prove total polynomial-time canonical rank

- **Starting state:** finite loop controller committed and pushed as
  `cf7fd08c41a3bad713fa7a6a27651c5509e402c3`; local HEAD, `origin/main`, and
  live remote main agreed. Worktree was clean before this increment.
- **Increment:** added `AllDifferentCSPRankLoop.lean`. `state_length` gives
  the exact target-bits/source-fields/unary-tally size. `symbols_length_le_state`
  charges every occurrence to its delimiter, including zero-valued fields.
  `RankLoop.run_bounded` inducts on the remaining symbol list and reuses
  `RankIteration.output_length_le` plus the upstream
  `MachineRuntime.polynomial_eval_mono`. This proves actual repeated finite
  execution, including every loaded body call and return to the next scan.
- **Total runtime:** `RankLoop.outputsInTime` and
  `rankLoopComputableInPolyTime` prove at most
  `(s+1) * (P(s) + 4s + 4)` steps from a complete encoded query/tally state
  of length `s`, where `P` is the already checked iteration polynomial.
  The bound includes all scans, loading, body calls, return transfers,
  final target disposal, and tally output. The number of symbols decreases
  strictly even when the full wire does not. Every work stack is empty at halt.
- **Canonical-rank composition:** `canonicalRankComputableInPolyTime`
  composes the initializer and full loop through the pinned checked sequential
  API. Its input is the original checked serialized `(target, symbols)` query;
  its output is the exact one-based rank in `unaryFinEncodingNat`.
  `canonicalRank_extracted_outputsInTime` specializes that actual machine
  execution to `ExplicitSystem.relabelValue` on the extracted domain symbols.
  Its full polynomial charges initialization and the intermediate transfer;
  the preceding `(s+1)*(P(s)+4s+4)` formula is specifically the state-loop bound.
  Empty lists, zero target/symbols/tallies, duplicates and arbitrary binary
  magnitudes are covered by the general execution proof.
- **Boundary:** the local rank machine is now complete. Its specialized
  theorem starts from an already serialized target/extracted-symbol query.
  It does not yet construct all queries from, or preserve and relabel, the
  complete compiler sections. Primal-edge deduplication, encoded objective
  emission, and final prime-selection composition also remain; the thesis
  `cor:all-different-csp` remains **Partial**.
- **Proof corrections:** the exact size equation needed `Nat.add_assoc`;
  after destructuring a state, `change symbols.length ≤ _` exposes the list
  projection to `omega`. The repeated finite-execution induction and its
  arithmetic runtime bound checked without a new API blocker. Discarded the
  earlier failed-check axiom reports. No new generic foundation was duplicated.
- **Verification:** direct new-module check and final full `lake build` passed
  (3175 jobs). All 292 reported axiom lists use only `propext`,
  `Classical.choice`, and `Quot.sound`. Both new modules are warning-free;
  comment/string-aware prohibited-code scanning passed all 45 project Lean
  sources and `git diff --check` passed. Root imports, README correspondence,
  theorem status, and rank pipeline source comments synchronized.
- **Preservation:** active thesis remains at `f1107f5`, with all twelve dirty
  files and the exact starting binary-diff hash preserved. Read-only sibling
  remains clean at `d7a1bc1`; dependency pin and toolchains are unchanged.
- **Ending state and best next step:** complete local rank theorem ready for
  commit/push. Build a query-staging pass over `CountedSymbolSections.Value`
  that copies each target with the retained complete symbol list, invokes
  `canonicalRankComputableInPolyTime`, and emits the relabelled indexed
  occurrence while preserving scopes, variable count, and remaining source.
  Charge copying and rank-output conversion and prove exact agreement with
  the existing canonical relabelled domains before full compiler composition.
- **Run time:** 2026-09-19 19:30:29 UTC (2026-09-20 05:30:29 AEST).

## 2026-09-21 — stage the next retained occurrence rank query

- **Starting commit:** `bd8f58806d8ade22aef0012268e79943b520bec7`; clean
  `main`, fetched `origin/main` unchanged. Read AGENTS, theorem status, README
  correspondence, active rank/encoding/section modules, prior log and memory,
  and the active thesis corollary/proof at `sudoku-via-padic-regression/body.tex`
  lines 530–537. Thesis HEAD remains `f1107f5` with twelve existing dirty files;
  initial binary-diff SHA-256 is
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Read-only upstream review:** sibling `lean-np-hardness` is clean at
  `181e969`, with a new ordered certificate-count transfer kernel. Its binary
  count layout does not supply CSP occurrence query staging. Reused the pinned
  `ad20a2e` pair codecs and machine composition/adapter APIs; no sibling edits,
  dependency changes, or duplicated generic composition foundations.
- **Checked increment:** added `AllDifferentCSPOccurrenceQuery.lean`.
  `OccurrenceQuery.inputFinEncoding` decoder-checks a nonempty occurrence list
  on exactly the existing occurrence/symbol wire. The seven-stack finite
  machine constructs `(value, fullSymbols)` and retains `(index, tail,
  fullSymbols)`. `occurrenceQuery_outputsInTime` and
  `occurrenceQueryComputableInPolyTime` prove `3s+6` steps in complete input
  length, including all copies, source-order restoration, and stack cleanup.
  `output_length` proves `output + 6 = input + symbols`; the complete output
  is at most `2s`. Zero indices/values, empty remaining records/symbol lists,
  repetitions, and arbitrary binary magnitudes are covered.
- **Verification:** full `lake build` passed (3176 jobs). The four new audits
  and all 296 reported axiom lists use only `propext`, `Classical.choice`, and
  `Quot.sound`. New module is warning-free; comment/string-aware project
  prohibited-code scan and `git diff --check` passed. README, theorem status,
  and root import synchronized; `cor:all-different-csp` remains **Partial**.
- **Failed approaches / useful API evidence:** unfolding `encodeNat` on
  symbolic values in the length proof exhausted 200000 heartbeats. Reused
  `DomainOccurrenceFieldBlock.outputEncode_eq_prefix` instead, leaving numeric
  fields opaque and closing the residual arithmetic with `omega`. Direct
  five-step unfolding stopped at `TM2.step`; replaced it with five explicit
  checked one-step transitions. Parenthesized the complete suffix passed to
  `header_run` to align append grouping. After `rw [input_length]`, `dsimp only`
  exposes tuple projections before `omega`. All failed-build audit reports
  were discarded; only the final successful build is evidence.
- **Ending state / next step:** query preparation is checked and ready for
  commit/push. Compose it with canonical rank through the existing pair-left
  adapter, retain scopes and the variable count, and prove the emitted rank
  agrees with thesis relabelling. Binary record emission and the outer
  occurrence loop, primal-edge deduplication, objective rows, and final
  prime-selection composition remain open.
- **Run time:** 2026-09-20 19:25 UTC (2026-09-21 05:25 AEST).

## 2026-09-21 — compute an occurrence rank while retaining complete sections

- **Starting commit:** `370f3777a67df62ba9ec64e0fbb2203c77d7e4c5`, the
  preceding verified query-staging increment. Its local HEAD, tracking ref,
  and live remote main were verified equal after push.
- **Checked increment:** added `AllDifferentCSPOccurrenceRank.lean`.
  `occurrenceRankComputableInPolyTime` composes preparation and the complete
  canonical-rank machine through the pinned generic pair-left adapter. It
  emits the exact unary rank while retaining the index, remaining occurrence
  stream, and complete source symbol list. `countedOccurrenceRankComputableInPolyTime`
  additionally preserves all scopes and the original variable count.
  `CountedOccurrenceRank.input_encode_eq_source` proves the input wire is
  exactly the existing nonempty counted-symbol-section encoding, without a
  preassembled query. `step_eq_relabelValue` proves exact index/rank agreement
  with the thesis compiler on its produced source sections.
- **Size and next-loop evidence:** `OccurrenceQuery.rank_le_length_add_one`
  bounds the tally by explicit symbols, independent of numeric magnitudes.
  `ranked_length_le` and the complete section `output_length_le` bound output
  by twice the input. `remaining_step` retains exactly the tail/symbols/scopes/
  count; `remaining_length` removes one occurrence. The stronger
  `remaining_encoded_length_balance` removes the head's index/value bit lengths
  plus six format cells, and `remaining_encoded_length_lt` proves strict wire
  decrease even for zero indices and values. These bounds concern the next
  source separately from any future accumulated emitted records.
- **Verification:** direct module checks passed without errors or warnings.
  Final full `lake build` passed (3177 jobs). The ten new audit commands report
  nine accepted axiom lists and one axiom-free declaration; all 305 reported
  axiom lists in the full build use only `propext`, `Classical.choice`, and
  `Quot.sound`. The comment/string-aware scan passed all 47 project Lean
  files; `git diff --check` passed. Concrete duplicate/zero examples also check.
- **Documentation:** root imports, README, theorem status, and semantic/
  encoding/rank source correspondence comments now describe the complete
  local rank and this one-occurrence composition. Corrected stale comments
  that still called the local rank machine unproved. The full corollary
  remains **Partial**, and the `3s+6` staging cost is explicitly separate from
  the complete composed polynomial and its adapter/transfer costs.
- **Failed approaches / blockers:** the second module, including the stronger
  retained-wire decrease lemma, checked on its first attempts. No new missing
  upstream API blocker was established. The rank is still unary; this result
  does not yet emit binary occurrence records or execute the outer loop.
- **Preservation:** thesis HEAD `f1107f5`, all twelve dirty-file statuses, and
  binary-diff hash match the initial snapshot exactly. The read-only sibling
  remains clean at `181e969`; the dependency pin and toolchains are unchanged.
- **Ending state / best next step:** verified second increment ready for
  commit/push; final ref parity is recorded in automation memory. Implement a
  finite pass that converts the unary rank to canonical binary, emits the
  exact `[3,0,index,rank]` record, and preserves the remaining counted sections.
  Then iterate using strict retained-source decrease, charging copied symbols
  and accumulated output against the initial source size. Primal-edge
  deduplication, objective rows, and final prime-selection composition remain.
- **Run time:** 2026-09-20 19:30 UTC (2026-09-21 05:30 AEST).

## 2026-09-22 — emit the computed rank as an exact binary occurrence

- **Starting commit:** `c1f7bc9a47901df51a6c463f4d4cc634fbaa56d3`; clean
  `main`, fetched upstream unchanged and live remote equal. Read repository
  instructions, theorem status, README correspondence, project module headers,
  active occurrence/rank/encoding/section proofs, automation memory/log, and
  the active thesis corollary/proof at `sudoku-via-padic-regression/body.tex`
  lines 530–537. Thesis remains `f1107f5` with twelve existing dirty files;
  binary-diff SHA-256 is
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Read-only sibling review:** `lean-np-hardness` is clean at `5cbd76f`.
  Reviewed its new in-place certificate decrement/transfer, unary interval
  counting, and pinned pair/composition APIs. The new decrement has a framed
  binary-count interface, not this ranked occurrence wire. Reused upstream
  canonical binary-successor correctness, natural bit-length bounds, checked
  pair encodings, and composition foundations. Kept dependency `ad20a2e`;
  no sibling edits or duplicated generic codec/composition API.
- **Checked increment:** added `AllDifferentCSPOccurrenceEmit.lean`.
  `occurrenceEmit_outputsInTime` and `occurrenceEmitComputableInPolyTime`
  convert the unary rank, retain the original variable index, and emit exactly
  `[3,0,index,rank]` while preserving all remaining occurrences and symbols.
  The concrete six-stack machine includes binary carry propagation, both
  bit-order restorations, source copying, and complete work-stack cleanup.
  Its bound is `12(s+1)^2` steps for complete ranked-input wire length `s`.
  Zero rank/index, empty retained source, and carry growth are covered.
- **Size evidence:** `OccurrenceEmit.output_length` identifies every output
  bit plus six record-format cells. `output_length_le` bounds the full result
  by input length plus six, using canonical binary length at most unary tally
  length; large original symbols are never charged by their numeric value.
- **Verification:** direct Lean check passed without warnings; all three new
  axiom audits use only `propext`, `Classical.choice`, and `Quot.sound`.
  Comment/string-aware scan passed all 47 current project Lean sources, and
  `git diff --check` passed. The full `lake build` is still rebuilding dependent
  modules; its final result will be recorded with the next increment.
  Root import, README, theorem status, and source correspondence synchronized;
  `cor:all-different-csp` remains **Partial**.
- **Failed approaches / exact proof evidence:** inline `apply mono (by simpa`
  continuation failed Lean's layout parser; moved the tactic onto an indented
  line. `rfl` does not prove `encodeNat 0 = []`; `simp [encodeNat, encodeNum]`
  does. `omega` initially treated local `index`/`source` lengths independently
  from their defining expressions; `dsimp [index, source]` exposes them.
  The corrected direct check passes. Failed-check axiom reports were discarded.
- **Next step:** compose query/rank/emission and preserve scopes/count through
  the checked pair adapter; prove exact replacement-size balance and thesis
  record correspondence. The outer occurrence loop, primal-edge deduplication,
  objective rows, and final prime-selection composition remain open.
- **Ending state:** the direct-checked emission increment is ready for commit
  and push; no source changes to the thesis or sibling repository. The full
  build remains in progress while the composition increment is prepared.
- **Run time:** 2026-09-21 19:31 UTC (2026-09-22 05:31 AEST).

## 2026-09-22 — compose a complete binary occurrence relabelling step

- **Starting commit:** `e11cb3955eb01363cfc7ad50309d3d8c4c3ce805`, the
  preceding emission increment. HEAD, `origin/main`, and the live remote ref
  agreed after push. Its subsequently completed full `lake build` passed
  (3178 jobs); all 308 reported axiom lists used only the three accepted
  standard axioms, with four further declarations reported axiom-free.
- **Checked increment:** added `AllDifferentCSPOccurrenceStep.lean`.
  `occurrenceStepComputableInPolyTime` composes query staging, the complete
  canonical rank machine, and binary record emission.
  `countedOccurrenceStepComputableInPolyTime` retains scopes and the original
  variable count via the pinned checked pair adapter. Its input is the
  existing decoder-checked nonempty counted-symbol-section wire; no supplied
  rank or preconstructed query is assumed. All transfer and adapter costs
  are included in the composed polynomial. The `12(s+1)^2` bound belongs
  only to the final emitter pass.
- **Semantic and size evidence:** `record_encode_eq` identifies exactly the
  thesis `[3,0,index,relabelValue value]` field block. `record_rank_bounds`
  places every actual emitted rank strictly between zero and
  `domainEntryPrime`. `record_eq_relabelValue_of_symbols` applies to later
  suffixes using the retained original symbol list; `remaining_symbols`
  preserves that invariant. `output_length_balance` proves that the only
  length change is replacement of the original value bits by rank bits.
  `output_length_le` bounds the whole result by `2s`, and
  `output_length_eq_record_add_remaining` splits that total exactly into the
  emitted block and remaining source. `record_encoded_length_le` bounds a
  single emitted block; the remaining source strictly decreases, losing
  exactly the original head's index/value bits and six format cells, while
  `remaining_length` removes one occurrence. These are useful loop bounds;
  no accumulated-output loop runtime theorem is asserted here.
- **Verification:** both direct module checks passed without warnings. All
  eleven new headline audits use only `propext`, `Classical.choice`, and
  `Quot.sound`. The comment/string-aware prohibited-code scan passes all 48
  project Lean files, and `git diff --check` passes. The final full `lake build`
  passed (3179 jobs); all 319 reported axiom lists use only the accepted
  standard axioms, with four additional declarations reported axiom-free.
  Both new modules are warning-free.
- **Proof experiments:** the smaller semantic experiment exposed a mismatch
  between `OccurrenceQuery.ranked` and its expanded tuple in `omega` atoms;
  unfolding that alias in both the length hypothesis and goal closed the
  exact balance. The composed declaration needed `outputsFun` on its own
  indented structure-update line for Lean's layout parser. All remaining
  size, retention, suffix-relabelling, and prime-bound lemmas checked without
  further errors. Failed-check axiom reports were discarded. No new upstream
  API blocker was established.
- **Documentation:** root imports, README, theorem status, and relevant source
  correspondence comments now describe the complete one-occurrence binary
  step. The full `cor:all-different-csp` remains **Partial**.
- **Best next step:** implement the finite outer occurrence loop with an
  emitted-record accumulator. Use strict remaining-source decrease to bound
  iterations and every query by the initial source; use the separate emitted
  record bound to charge accumulation and transfers. Prove exact relabelled
  domain correspondence, then address primal-edge deduplication, objective
  rows, and final prime-selection composition.
- **Preservation / ending state:** the thesis remains at `f1107f5`, with the
  same twelve dirty statuses and binary-diff hash as the starting snapshot.
  The read-only sibling remains clean at `5cbd76f`; dependency pins and
  toolchains are unchanged. The verified second increment is ready for
  commit/push; final ref parity and commit identity are recorded in the
  automation memory after pushing.
- **Run time:** 2026-09-21 19:42:49 UTC (2026-09-22 05:42:49 AEST).

## 2026-09-23 — retain ordered emitted occurrences with a finite accumulator

- **Starting commit:** `ee94d0bd377688931550c7780aac63984268f832`;
  clean `main`, fetched upstream unchanged, live remote equal. Read instructions,
  theorem status, relevant README correspondence, all project module summaries,
  active occurrence/rank/encoding proofs, automation memory/log, and the active
  thesis corollary/proof at `sudoku-via-padic-regression/body.tex` lines 530–537.
  Thesis HEAD remains `f1107f5`, with twelve existing dirty statuses and
  binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Read-only sibling review:** clean `lean-np-hardness` at `0e6e8a4`.
  Reviewed its certificate comparison/decrement composition, checked pair
  encoding and pair-left runtime, and polynomial composition. The certificate
  wire does not supply this CSP accumulator. Reused the pinned pair encoding;
  kept dependency `ad20a2e`, with no sibling edits or duplicated generic codec.
- **Checked increment:** added `AllDifferentCSPOccurrenceAccumulator.lean`.
  `occurrenceAccumulator_outputsInTime` and
  `occurrenceAccumulatorComputableInPolyTime` append the new binary occurrence
  after all prior emitted records while preserving the next occurrence/symbol
  source. The five-stack finite machine routes and restores all tagged cells
  in `2s+4` steps for complete input length `s`; every work stack is empty at
  halt. Empty accumulators/sources, duplicates, and zero fields are included.
  `OccurrenceAccumulator.output_length` proves exact size preservation.
- **Verification:** direct module check and full `lake build` passed (3180
  jobs). The three new axiom reports use only `propext`, `Classical.choice`,
  and `Quot.sound`. Comment/string-aware prohibited-code scan and diff checks
  passed. Root import, README, and theorem status describe the actual checked
  boundary; the full corollary remains **Partial**.
- **Proof experiments:** `stacks` is reserved syntax in this environment;
  renamed the local helper `stackContents`. The size equation needed explicit
  associativity. Final output simplification exposed erased-tag `filterMap`
  terms; an explicitly typed all-`none` projection lemma, as in the prior
  control proof, closes them without unfolding numeric encodings. Discarded
  all failed-check audit output; the final check is warning-free.
- **Ending state / next increment:** accumulator verified and ready for
  commit/push. An untracked traversal module is in progress, intentionally
  excluded from this increment. Compose the rank/emitter and accumulator,
  prove ordered full traversal and a quadratic bound on every accumulated
  state, then implement the repeated finite dispatcher and its total runtime.
  Primal-edge deduplication, objective rows, and prime composition remain.
- **Run time:** 2026-09-22 19:24 UTC (2026-09-23 05:24 AEST).

## 2026-09-23 — compose ordered rank iteration and bound all traversal states

- **Starting commit:** `ce302ebf38b1f24d484a0bd2980d558580e1b0f4`, the
  preceding verified accumulator increment. Local HEAD, `origin/main`, and
  live remote main agreed after its push. Its full 3180-job build passed;
  all 322 axiom lists used only the accepted standard axioms, with four
  further axiom-free reports.
- **Checked increment:** added `AllDifferentCSPOccurrenceIteration.lean`.
  `occurrenceIterationComputableInPolyTime` composes the complete occurrence
  rank/emitter with the ordered accumulator using the pinned pair-left and
  composition APIs. It retains all prior output, removes precisely one
  source occurrence, and preserves the full symbol list. The composed
  polynomial charges every adapter and transfer; `2s+4` belongs only to the
  final accumulator pass.
- **Size proof:** `step_length_balance` replaces exactly the old value bits
  by rank bits. `budget` adds to the full serialized state a reserve of
  `remaining occurrences * (symbol-list length + 1)`. `step_budget_le` shows
  that this reserve pays for output growth. `iterate_length_le_quadratic`
  bounds every executable traversal state by `2(s+1)^2` for original complete
  wire length `s`, even with a nonempty initial accumulator.
  `finish_encoded_length_le_quadratic` bounds the full final record stream
  against the original occurrence/symbol wire, including every binary field
  and record delimiter. This is a bit-size theorem, not a repeated-machine
  runtime theorem.
- **Semantic evidence:** `finish` executes the exact checked step recursively.
  `finish_eq_append_map` preserves indices, source order, and repetitions;
  `iterate_eq_finish` proves exhaustion after exactly one step per original
  occurrence. `finish_extracted_eq_relabelValue` agrees with the thesis
  compiler, and `finish_rank_bounds` puts every actual output rank strictly
  between zero and the checked domain-entry prime. Executable examples cover
  repeated shared symbols, zero-valued repeated occurrences, and empty input
  retaining previous output.
- **Verification:** final direct Lean check and full `lake build` passed
  (3181 jobs). Eight new axiom lists use only `propext`, `Classical.choice`,
  and `Quot.sound`; the exact-exhaustion theorem is axiom-free. All 330 lists
  reported by the final build use only the accepted axioms, with five further
  axiom-free reports. Comment/string-aware prohibited-code scan passes all
  51 project Lean files, and diff checks pass. Both new modules are
  warning-free. README, theorem-status catalogue/detail, and root imports
  are synchronized; `cor:all-different-csp` remains **Partial**.
- **Proof experiments:** `nlinarith` initially saw the expanded source and
  step encodings as different atoms from the length-balance hypothesis;
  stating the goal with those same encoding expressions using `change`
  resolved it. The output-size `omega` proof needed `dsimp only at h` for
  tuple projections after `iterate_eq_finish`. Broad composition `simpa`
  unfolded only one side's pair encoding; `simpa only` with the composition
  and step definitions retained definitional agreement. One intermediate
  build failed before the tuple-projection correction; only the subsequent
  successful checks/audits are completion evidence. No missing upstream API
  blocker was established.
- **Next target:** wrap this complete body in a finite scan/load/return/exit
  dispatcher. Its state alphabet is `Sum (Sum (Option Bool) (Option Bool))
  (Option Bool)`; `.inl (.inl _)` detects remaining occurrences, including
  zero fields, and `.inr _` carries emitted output. Reuse the local checked
  rank-loop embedding design, and bound each full cycle at the uniform
  `B = 2(s+1)^2` using the decreasing budget. A prospective total bound is
  `(s+1)*(P(B)+4B+4)`; it is not yet proved for this loop. Then add the
  empty-accumulator entry and lift the complete traversal over scopes/count.
  Primal-edge deduplication, objective emission, and final prime composition
  remain separate obligations.
- **Preservation / ending state:** thesis HEAD, twelve dirty statuses, and
  binary-diff hash match the initial snapshot. The sibling remains clean at
  `0e6e8a4`; dependency pins and toolchains are unchanged. The verified second
  increment is ready for commit/push; final ref parity is recorded in
  automation memory after pushing.
- **Run time:** 2026-09-22 19:28 UTC (2026-09-23 05:28 AEST).

## 2026-09-24 — finite dispatcher for complete occurrence relabelling

- **Starting commit:** `5abf42e92b744ed3a15b439879d08b57c09e49d3`;
  clean `main`, fetched upstream unchanged, HEAD/tracking/live remote agree.
  Read instructions, current theorem status/correspondence, active Lean
  traversal and rank-loop proofs, recent journal/memory, and the active thesis
  corollary/proof in `sudoku-via-padic-regression/body.tex`.
- **Read-only context:** thesis remains `f1107f5` with twelve dirty files and
  binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
  Sibling `lean-np-hardness` is clean at `0360035`; reviewed its new certificate
  membership accumulation, checked pair-left polynomial adapter and composition
  APIs. It provides no reusable complete occurrence dispatcher. Reused the
  existing pinned APIs and local rank-loop design; dependency stays `ad20a2e`.
- **Checked increment:** `AllDifferentCSPOccurrenceLoopMachine.lean` wraps the
  checked rank/binary-emission/accumulation body in finite scan/load/collect/
  restore/exit control. `source_present` detects remaining occurrences by
  their tagged cells, including zero-field delimiters. `body_run` embeds the
  body with its exact checked cost. `iteration_cycle` includes every scan and
  transfer in `P(s)+2s+2t+4`, for full input/output bit lengths `s,t`.
  `exit_run` returns all accumulated binary records in `2s+2`, preserving
  source order, discarding retained symbols, and clearing all work stacks.
  Empty source/output and prior nonempty accumulation are included.
- **Verification:** direct module check and full `lake build` pass (3182 jobs).
  Four new axiom audits use only `propext`, `Classical.choice`, `Quot.sound`;
  every reported build audit uses only these standard axioms. The
  comment/string-aware project Lean scan and diff check pass. No new warnings.
  Root imports, README and theorem-status catalogue/detail are synchronized;
  full `cor:all-different-csp` stays **Partial**.
- **Failed approach / useful evidence:** arithmetic automation treated the
  nonempty state and body-input wire lengths as different atoms. An explicit
  definitional equality between these lengths resolves the cycle bound.
  Failed intermediate audit output is not completion evidence; the corrected
  check and full build are the evidence above. No missing upstream API blocker.
- **Ending state / next target:** finite cycle/exit verified, ready for commit
  and push. The separate untracked full-runtime module is in progress and
  excluded from this increment. Use the decreasing budget to bound every
  state at `B=2(s+1)^2`, then charge at most `s+1` passes at `P(B)+4B+4`.
  Compiler entry, retained scopes/count, primal-edge deduplication, objective
  rows and final prime composition remain afterward.
- **Run time:** 2026-09-23 19:21 UTC (2026-09-24 05:21 AEST).

## 2026-09-24 — polynomial runtime for the complete occurrence loop

- **Starting commit:** `f804ffb5d000196d33f61dcc197909b0d0c142dd`;
  preceding dispatcher increment pushed, local/tracking/live remote agree.
- **Checked increment:** `AllDifferentCSPOccurrenceLoop.lean` proves actual
  repeated finite execution, including every body call and transfer.
  `run_bounded` inducts on the remaining occurrences while carrying a bound
  on the decreasing size budget. It does not assume wire lengths decrease:
  ranks can require more bits than the original values. `outputsInTime` and
  `occurrenceLoopComputableInPolyTime` charge at most `s+1` passes at
  `P(B)+4B+4`, where `s` is original complete input bit length,
  `B=2(s+1)^2`, and `P` is the already checked whole-body polynomial.
  The output is exactly prior accumulated records followed by the ordered
  canonical-rank mapping. Empty input preserves prior accumulated output.
- **Verification:** standalone Lean check and full `lake build` pass
  (3183 jobs), with five new accepted axiom audits. All 339 build axiom lists
  use only `propext`, `Classical.choice`, `Quot.sound`; five further reports
  are axiom-free. Project prohibited-code scan and diff checks pass; no new
  warnings. Root imports, README and theorem-status catalogue/detail agree.
  Full `cor:all-different-csp` remains **Partial**.
- **Proof approach:** the budget invariant made the runtime induction check
  on its first attempt. Polynomial composition supplies the uniform quadratic
  size substitution without turning a semantic operation count into runtime.
  No new failed approach or missing API blocker. Corrected the previous log's
  manually entered minute to its observed run time.
- **Ending state / next target:** verified complete traversal ready for commit
  and push. A separate untracked initializer is in progress and excluded.
  Add the finite empty-accumulator initializer, compose it with the loop,
  retain scopes/count using the existing pair adapter, and connect the
  actual Boolean compiler input. Then construct deduplicated primal edges,
  objective rows, and final prime composition.
- **Run time:** 2026-09-24 05:23:35 AEST.

## 2026-09-24 — compose complete relabelling from Boolean compiler input

- **Starting commit:** `19d571b82ba835e40da0e92e14661e5b0c33ca12`;
  preceding runtime increment pushed, local/tracking/live remote agree.
- **Checked increment:** `AllDifferentCSPOccurrenceInitialization.lean` tags
  the existing occurrence/symbol wire into the exact loop state with an empty
  accumulator. `occurrenceInitialization_outputsInTime` and its polynomial
  witness include both copying passes and cleanup in `2s+2`; wire length is
  preserved, including completely empty input.
- **Compiler composition:** `AllDifferentCSPRelabelling.lean` composes entry
  and the complete traversal, then uses the pinned pair-left adapter to
  retain scopes and the original variable count. The headline
  `runtimeCompilerRelabelledSectionsComputableInPolyTime` starts at actual
  Boolean `RuntimeCompilerInput.finEncoding`, internally prepares source and
  symbols, relabels every domain occurrence, and returns the existing checked
  `CountedSections.finEncoding`. All preparation and adapter transfers belong
  to the composed polynomial, beyond the loop's own displayed bound.
- **Correspondence:** `domains_ofRuntimeSystem` gives the exact ordered map
  to `C.toExplicitSystem.relabelValue`. Scopes, variable count, occurrence
  order and repetitions survive; `recordCount_ofRuntimeSystem` retains the
  exact occurrence-plus-scope count. `rank_bounds` proves every output rank
  positive and below `domainEntryPrime`. `relabel_encoded_length_le` gives
  the quadratic output-size bound. Checked examples include shared/repeated
  symbols, empty intermediate domains, repeated scope entries, and a wholly
  empty occurrence list retaining the original variable count.
- **Verification:** targeted initialization build, direct relabelling check,
  and final full `lake build` pass (3185 jobs). Twelve new audits and all 351
  build axiom lists use only `propext`, `Classical.choice`, `Quot.sound`;
  five further reports are axiom-free. All four new modules are warning-free.
  Existing upstream prime-selector and three unchanged structural-module
  linter warnings remain; they also occur in the preceding build. The
  comment/string-aware scan passes all 55 project Lean source/config files,
  and `git diff --check` passes. Root imports, README, theorem-status
  catalogue/detail and stale source correspondence comments are synchronized.
  Full `cor:all-different-csp` remains **Partial**.
- **Failed approaches / useful evidence:** the initializer's adapted run
  proof left an empty-list append equality before the arithmetic goal.
  Normalize that equality separately, then use arithmetic; applying a
  no-progress simplifier to every goal fails. Removed one unnecessary
  `change` tactic flagged by the linter. A final audit script initially
  rejected all project warnings, then confirmed the three structural-module
  warnings were unchanged before narrowing the new-module warning check.
  Failed intermediate audits/builds were discarded; only final successful
  checks count. No unresolved API blocker.
- **Preservation:** thesis HEAD, twelve dirty statuses and binary-diff hash
  match the starting snapshot. Sibling remains clean at `0360035`.
  Dependency pins and toolchains are unchanged; no sibling edits.
- **Ending state / next target:** three coherent verified increments complete;
  this compiler-composition increment is ready for commit/push. Next build
  deduplicated primal edges from retained scopes, with increasing endpoints
  and exact agreement with `ExplicitSystem.primalEdges`. Objective emission
  must also sort/deduplicate each relabelled domain to match `pinningRows`,
  which uses a sorted finite set rather than the occurrence stream. Then
  compose residual-row emission and the already checked prime-selection
  machine into the final corollary. Final ref parity is recorded in run memory.
- **Run time:** 2026-09-24 05:30:22 AEST.

## 2026-09-25 — ordered primal-edge enumeration from retained scopes

- **Starting commit:** `ee324a7a7aef4491ac45062e63c66a446ec5a3cf`;
  clean `main`, fetched upstream unchanged, local/tracking/live remote agree.
  Read instructions, status, relevant README and Lean sources, recent log and
  automation memory, and the active thesis corollary and proof in
  `sudoku-via-padic-regression/body.tex`.
- **Read-only context:** active thesis remains `f1107f5`, with twelve dirty
  statuses and binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
  Sibling `lean-np-hardness` is clean at `d0e4df6`; reviewed its count-controlled
  certificate membership loop, pair encoding/exchange/adapters and existing
  binary nested-list codec. The new loop has preloaded count/query inputs and
  a framed certificate body, not a serialized two-endpoint scope scanner.
  No generic foundations duplicated or sibling files edited; pin stays `ad20a2e`.
- **Checked increment:** `AllDifferentCSPPrimalEdges.lean` defines the executable
  co-occurrence predicate and bounded lexicographic pair scan. The scan tests
  each pair once and keeps only increasing endpoints sharing a scope, avoiding
  an extra sorting/deduplication pass. `enumerate_eq_sorted_primalEdges` proves
  exact ordered agreement with the semantic compiler, not just equal sets.
  `enumerate_nodup`, `enumerate_length_le` and `enumerate_relabelledSections`
  check uniqueness, at most `n^2` output records, and the retained-section
  input boundary. The result also matches the total semantic front end on
  out-of-range scope indices; repeated/overlapping scopes, repeated entries,
  self-pairs, empty scopes and zero variables are covered.
- **Verification:** standalone Lean check and full `lake build` pass (3186 jobs).
  Four new standard-axiom audits and one axiom-free audit pass; all 355 build
  axiom lists use only `propext`, `Classical.choice`, `Quot.sound`, with six
  axiom-free reports. Comment/string-aware scan passes all 56 project Lean
  sources/configs; new module has no warnings; `git diff --check` passes.
  Root import, README and theorem-status catalogue/detail are synchronized.
  The full `cor:all-different-csp` remains **Partial**.
- **Failed approaches / useful APIs:** `List.Pairwise.imp` has implicit element
  arguments when used as a term. An unrestricted simplifier with `Fin.lt_def`
  and `Fin.le_def` looped against the reverse default simp lemmas; restricted
  `simp only` followed by definitional equality closes the order bridge.
  `Finset.map_sort`, `List.toFinset_sort` and strict `Pairwise.nodup` prove exact
  order without changing the executable scan to semantic finite-set sorting.
  Failed intermediate checks do not count as evidence.
- **Ending state / next target:** verified increment ready for commit/push.
  Add the checked serialized negative-row target and its actual bit-size bound;
  then realize the bounded pair/co-occurrence scan as a finite machine. The
  list-length bound is not a runtime theorem. Sorted/deduplicated domain rows,
  complete objective emission and final prime composition also remain open.
- **Run time:** 2026-09-24 19:21 UTC (2026-09-25 05:21 AEST).

## 2026-09-25 — reuse the checked finite machine for negative residual rows

- **Starting commit:** `ddedc17642dcf193778ce42a742d18e9bc258bfb`;
  preceding edge-enumeration increment pushed, with local/tracking/live remote
  ref parity verified.
- **Checked increment:** `AllDifferentCSPNegativeRows.lean` gives endpoint-pair
  and negative-row sections checked `FinEncoding`s over the existing raw
  bit/delimiter alphabet. Decoders reuse counted-row and scope parsing, then
  verify exact pair arity. `negativeRows_outputsInTime` and
  `negativeRowsComputableInPolyTime` reuse `ScopeSectionMachine.computer`
  unchanged: source fields `[2,i,j]` become `[3,1,i,j]`, the exact negative
  residual-row format, in `20(s+1)^2` finite-machine steps for supplied edge
  input length `s`. All copying, row-length updates and cleanup are included;
  empty streams and arbitrary binary endpoint magnitudes are supported.
- **Correspondence and size:** `NegativeRows.rows_enumerate_eq` and
  `outputEncode_enumerate_eq` prove exact ordered agreement with semantic
  `unequalRows`, including its negative-row constructor/tag.
  `pinningWeight_eq_edgeCount` proves emitted edge count plus one equals the
  semantic positive pinning weight. `outputEncode_length` counts exactly two
  additional cells per edge. `compiler_output_length_le_cubic` bounds the
  complete raw negative-row section by `9(s+1)^3` in the original Boolean
  compiler input length, charging every endpoint bit and delimiter.
- **Verification:** final full `lake build` passes (3187 jobs). Seven new
  headline audits pass; all 362 build axiom lists use only `propext`,
  `Classical.choice`, `Quot.sound`, with six additional axiom-free reports.
  The comment/string-aware scan passes all 57 project Lean sources/configs.
  Both new modules are warning-free; the three existing structural-module
  linter warnings and existing dependency warnings are unchanged. Diff checks
  pass. Root imports, README, theorem-status catalogue/detail and relevant
  source correspondence notes are synchronized. Full corollary stays **Partial**.
- **Failed approaches / useful APIs:** preserve the induction hypothesis's
  `mapM` shape with `change` before simplification; unfold `Function.comp_def`
  when simplifying maps of row encoders. Kernel `rfl`/`decide` cannot reduce
  the pinned natural encoding or `Nat.size` constants directly. Reuse
  `BinaryNatLists.encodeNat_length_eq_size`, `Nat.size_pow`, `Nat.size_bit`
  and `Nat.size_one`; use checked decoder round-trip lemmas for malformed-wire
  examples instead of kernel evaluation through opaque parsers. Final full
  build/audits supersede every failed exploratory check. No new machine
  implementation or generic-codec duplication was needed for row emission.
- **Precise remaining boundary:** this emitter starts with an already
  enumerated edge list. The executable pair scan's `n^2` candidate count is
  bounded by the original compiler input, but an unrestricted
  `CountedSections.Value` carries `n` only in binary. A finite scan over every
  pair cannot assume numeric `n` is bounded by that intermediate wire length.
  Retain a unary variable count from the original domain rows (including empty
  rows), or use another checked bounded interface, before the outer scan.
  Useful existing implementation: `StructuralRowCountMachine.run rows` and
  `runTime_le rows` already work for arbitrary counted rows, with quadratic
  bit cost. They are private in `AllDifferentCSPRowCount.lean`; a CSP-specific
  domain-count specialization in that file can reuse them without duplicating
  a counter or modifying the read-only sibling. Then implement the two-endpoint
  scope co-occurrence scan and bounded pair loop, compose the negative emitter,
  and finish sorted/deduplicated positive domain rows, objective assembly and
  the already checked prime selector.
- **Preservation / ending state:** thesis remains at `f1107f5` with the same
  twelve dirty statuses and binary-diff hash as at startup; sibling remains
  clean at `d0e4df6`. Dependency/toolchain pins unchanged. Two verified increments
  completed; this second increment is ready for commit/push. Final ref parity
  is recorded in automation memory after pushing.
- **Run time:** 2026-09-24 19:31 UTC (2026-09-25 05:31 AEST).

## 2026-09-26 — derive a unary variable count from original domain rows

- **Starting commit:** `780f10298ec2e75ec3af59dd23151ef2d53f80c2`;
  clean `main`, fetched upstream unchanged; local/tracking/live remote agree.
  Read instructions, current status/README, relevant Lean modules, recent log
  and automation memory, and the active thesis corollary and proof.
- **Read-only context:** thesis remains `f1107f5`, with twelve dirty statuses
  and binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
  Sibling `lean-np-hardness` is clean at `b089c13`; reviewed its complete
  encoded-certificate membership machine and checked pair adapters. Membership
  still expects a preloaded binary query and framed certificate, rather than
  the raw two-endpoint scope interface. Existing pinned adapters suffice for
  this increment; dependency/toolchain unchanged, sibling unedited.
- **Increment:** extended `AllDifferentCSPRowCount.lean` with
  `DomainCountedPayload.finEncoding` and `retain`, preserving original rows
  and their exact unary length. `domainVariableCount_outputsInTime` and
  `domainVariableCountComputableInPolyTime` reuse the unchanged existing
  finite row counter in `20(s+1)^2` steps for raw payload length `s`.
  `completeDomainVariableCountComputableInPolyTime` includes the checked
  outer-header removal. Empty domains contribute one mark each; no domain
  value or boundary is lost. `encode_retain_length_le` bounds the complete
  pair by `2s`, charging the unary tally to explicit row fields.
- **Verification:** direct Lean check and full `lake build` pass (3187 jobs).
  Five new headline audits contain only `propext`, `Classical.choice`, and
  `Quot.sound`. Final build audit and comment/string-aware prohibited-code
  scan pass; all 57 project Lean source/config files checked. No warnings in
  the changed module; existing dependency/structural linter warnings remain.
  `git diff --check` passes. README and theorem-status catalogue/detail are
  synchronized; full `cor:all-different-csp` remains **Partial**.
- **Failed approaches / APIs:** no failed Lean approach or unresolved API
  blocker. The row counter's private `run` and `runTime_le` are reusable
  within their existing file. `ScopeFieldSection.rowPayloadEncode_eq_block_inputs`
  exposes the row delimiter needed to charge even empty domains. The initial
  automation-memory read found `CODEX_HOME` unset; used the explicit supplied
  `/Users/gregb/.codex/automations/daily-all-different-csp-formalization` path.
- **Ending state / next target:** verified increment ready for commit/push.
  Carry this computed unary tally and untouched scopes through the complete
  domain-relabelling path, and prove the bounded pair grid is quadratic in
  that actual intermediate wire length. The edge scanner, sorted positive
  rows, complete objective assembly and final prime composition remain open.
- **Run time:** 2026-09-26 05:22:20 AEST.

## 2026-09-26 — retain the unary bound through complete relabelling

- **Starting commit:** `cebf8393675b72c0af860eeedf6f233570b9fb56`;
  the preceding domain-counter increment was pushed, and local HEAD,
  tracking branch and live remote ref parity were verified.
- **Increment:** added `AllDifferentCSPBoundedSections.lean`. Its checked
  nested-pair encodings carry `((domain occurrences, unary variable count),
  raw scopes)`. `boundedSourceSectionsComputableInPolyTime` attaches the
  computed tally before expansion. `domainPayloadRelabellingComputableInPolyTime`
  composes existing domain expansion, symbol extraction and the complete
  canonical rank traversal. Two existing pair adapters retain the tally and
  every scope cell; no generic finite-machine implementation is duplicated.
- **Headline:** `runtimeCompilerBoundedRelabelledSectionsComputableInPolyTime`
  starts at actual Boolean `RuntimeCompilerInput.finEncoding` and constructs
  the complete bounded intermediate internally, including all preparation,
  transfer, relabelling and cleanup costs in the composed polynomial.
  `toCountedSections_ofRuntimeSystem` proves exact equality with established
  relabelling semantics. Empty domains, zero variables and an empty occurrence
  stream are explicitly covered by checked examples.
- **Size boundary:** `encode_length` charges every domain and scope cell plus
  every unary mark. `variableCount_le_encode_length` holds for all intermediate
  values, without any provenance hypothesis. `candidates_length_le_square`
  bounds the entire candidate grid by actual wire length squared;
  `negativeRows_length_le_cubic` bounds its negative-row target by `9(s+1)^3`.
  `edges_ofRuntimeSystem` connects to the exact semantic edge enumeration.
  These are size/correspondence results, not a runtime proof for the absent
  finite edge scanner.
- **Verification:** direct module check and final full `lake build` pass
  (3188 jobs). Ten new audits comprise eight standard-axiom reports and two
  axiom-free reports. All 375 final build axiom lists use only `propext`,
  `Classical.choice`, `Quot.sound`; eight further reports are axiom-free.
  Comment/string-aware scan passes all 58 project Lean source/config files.
  Both changed Lean modules are warning-free; existing upstream and three
  structural-module warnings remain. Root import, README and theorem-status
  catalogue/detail are synchronized; `git diff --check` passes. Full
  `cor:all-different-csp` remains **Partial**.
- **Failed approach / exact API evidence:** the first `encode_length` proof
  left `CountedNatRows.rowPayloadFinEncoding.encode` folded and addition
  associated differently. Unfolding `DomainFieldSection.rowPayloadFinEncoding`
  and normalizing with `Nat.add_assoc` closed the goal; the scope alias then
  became an unused simp argument and was removed. Final successful build and
  audits supersede failed exploratory output. No unresolved API blocker.
- **Preservation / ending state:** thesis HEAD, twelve dirty statuses and
  binary-diff hash remain unchanged; sibling stays clean at `b089c13`.
  Dependency/toolchain pins unchanged. Two verified increments completed;
  this second increment is ready for commit/push. Final ref parity is recorded
  in automation memory after pushing.
- **Best next target:** implement the serialized two-endpoint co-occurrence
  query and bounded pair loop on `BoundedRelabelledSections.finEncoding`.
  It carries raw counted scopes and unary `n`, with `n` bounded by input
  length for every intermediate value. Preserve the relabelled occurrences
  for positive rows, then compose the existing negative-row emitter. Sorted
  and deduplicated positive domain rows, complete objective assembly and
  final prime-selector composition still remain.
- **Run time:** 2026-09-26 05:25:28 AEST.

## 2026-09-27 — construct both serialized endpoint queries for one scope

- **Starting commit:** `b1bd7015f929e0daba782f685fe29c2c3e3d2ec3`;
  clean `main`, fetched upstream unchanged, local/tracking/live remote agree.
  Read instructions, current status/README, relevant Lean modules, recent log
  and automation memory, and the active thesis corollary and proof.
- **Read-only context:** thesis remains `f1107f5` with twelve dirty statuses and
  binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
  Sibling `lean-np-hardness` is clean at `b089c13`; reviewed complete certificate
  membership, generic pair encodings/adapters, and Boolean aggregation. Its
  newer membership dispatcher expects a preloaded query and framed certificate;
  the already pinned local serialized raw-field membership API fits this scope
  interface directly. Dependency/toolchain unchanged; sibling unedited.
- **Increment:** added `AllDifferentCSPScopeQueries.lean` with checked nested-pair
  input/output `FinEncoding`s. A four-stack finite machine routes binary
  endpoints separately and duplicates the complete raw scope. It restores both
  query orders and clears every work stack. `scopeQueries_outputsInTime` and
  `scopeQueriesComputableInPolyTime` prove construction in at most `3s+3` steps
  for complete input length `s`. Zero endpoints, empty scopes, arbitrary binary
  magnitudes and repeated scope entries are covered by the general proof.
  `ScopeQueries.output_length` charges one extra copy of the scope exactly;
  `output_length_le` bounds the paired output by `2s`.
- **Verification:** direct Lean check passes with four headline axiom reports
  using only `propext`, `Classical.choice`, `Quot.sound`. Final `lake build`
  passes (3189 jobs); all 379 axiom lists use only these three axioms, with
  eight further axiom-free reports. Comment/string-aware prohibited-code scan
  passes all 59 project Lean source/config files; `git diff --check` passes.
  The new module is warning-free; existing dependency/structural warnings remain.
  README, theorem-status catalogue/detail and root imports are synchronized.
  The full `cor:all-different-csp` remains **Partial**.
- **Failed approaches / useful APIs:** `input_length` needed `Nat.add_assoc`.
  Routing simplification left constant-none `filterMap`s; a helper specialised
  to `Bool` did not match the still-folded encoding alphabet. A polymorphic
  `List α → List β` constant-none helper closes both projections. The first
  direct checks and exploratory full build failed on these proof details;
  their placeholder-containing audit output is discarded. Only the final
  successful checks count as evidence. No unresolved API blocker.
- **Ending state / next target:** query preparation is verified; next compose
  both existing serialized membership calls and finite Boolean conjunction
  into a same-scope co-occurrence predicate. Parsing successive counted scopes,
  the bounded pair loop, positive rows, full objective assembly and prime
  composition remain open. Final push parity is recorded in automation memory.
- **Run time:** 2026-09-26 19:23:05 UTC (27 September AEST).

## 2026-09-27 — compose checked same-scope co-occurrence

- **Starting commit:** `fcfdae2d763b473cba27b1ada14f56fea60cc6ab`;
  preceding query-preparation increment pushed, with local/tracking/live remote
  ref parity verified.
- **Increment:** added `AllDifferentCSPScopeCooccurrence.lean`.
  `scopeCooccurrenceComputableInPolyTime` composes preparation, both existing
  serialized membership calls through the pinned pair-left/pair-right APIs,
  and a fixed finite conjunction of their two result cells. The standard
  `TM2ComputableInPolyTime` polynomial includes every copy, transfer and cleanup;
  neither membership queries nor their answers are externally supplied.
  `scopeCooccurrence_correct` identifies the result with the singleton-scope
  predicate of the exact primal-edge enumeration.
- **Correspondence and size:** `ScopeCooccurrence.evaluate_eq_true` says both
  endpoints belong to that same scope; `adjacent_cons` and `adjacent_eq_any`
  specify the future outer OR over scopes. `scope_length_le_payload` charges
  each scope's raw fields to its complete counted section. `query_length_le`
  bounds a query for bounded endpoints and any retained scope by twice the
  entire bounded-intermediate encoding length `s`. `scopeCooccurrence_steps_le`
  uses polynomial monotonicity to bound actual composed predicate steps by
  its polynomial at `2s`. This does not include the still-unimplemented scope
  extraction or traversal. Checked examples cover zero/equal endpoints, empty
  scopes, repeated entries, large binary endpoints, and the crucial rejection
  when the endpoints occur only in two different scopes.
- **Verification:** direct Lean check passes, with seven headline audits using
  only `propext`, `Classical.choice`, `Quot.sound`; no new module warnings.
  Final `lake build` passes (3190 jobs); all 386 axiom lists use only these
  three axioms, with eight additional axiom-free reports. Comment/string-aware
  prohibited-code scan passes all 60 project Lean source/config files.
  `git diff --check` passes. Existing dependency and three structural-module
  linter warnings remain unchanged.
  Root imports, README, theorem-status catalogue/detail are synchronized.
  Full `cor:all-different-csp` remains **Partial**.
- **Failed approaches / exact API evidence:** Lean parses unparenthesized
  `a = b || c` as a Boolean OR containing a coerced equality, not the intended
  equality to the OR. Parenthesized the entire right side of `adjacent_cons`
  and used restricted simplification. `EvalsToInTime` extends `EvalsTo`, so a
  flat tuple literal was wrong; named `steps`, `evals_in_steps`, `steps_le_m`
  fields construct it correctly. The one-step conjunction proof uses `change`
  to expose the concrete machine step before simplification, avoiding a stuck
  lifted `Option.bind`. Failed exploratory audit output is discarded; only
  the successful final checks count. No unresolved API blocker.
- **Preservation / next target:** sibling stays clean at `b089c13`; thesis stays
  at `f1107f5` with the same twelve dirty statuses and binary-diff hash recorded
  above. Dependency/toolchain pins unchanged. Next implement extraction of one
  count-prefixed scope while retaining both endpoints and the remaining scopes,
  then a finite OR traversal and bounded pair driver. Existing
  `ScopeSectionMachine.values_run` / `row_run` demonstrate counted copying with
  preserved tails, but are private in their module. Upstream
  `countedRowPayload_outputsInTime` removes an outer count from a whole section;
  it is not a one-row splitter. Preserve relabelled occurrences for positive
  rows and compose the checked negative-row emitter after enumerating edges.
  Sorted/deduplicated positive rows, full objective assembly and final prime
  composition remain open. Final push parity is recorded in automation memory.
- **Run time:** 2026-09-26 19:29:10 UTC (27 September AEST).

## 2026-09-28 — extract one counted scope with the existing parser

- **Starting commit:** `9b563c720b1410c571eab84389c80f199467fce6`;
  clean `main`, fetched upstream unchanged, local/tracking/live remote agree.
  Read instructions, theorem status and relevant README/Lean sections, recent
  automation log/memory, and the active thesis corollary and proof.
- **Read-only context:** thesis stays at `f1107f5`, with twelve dirty statuses
  and binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
  Sibling `lean-np-hardness` is clean at `8fd9e1c`. Reviewed its newer serialized
  membership loader and quadratic full-input bound, plus pinned pair adapters
  and counted-row removal. The framed membership loader does not replace the
  raw-field scope interface. Sibling unedited; dependency/toolchain unchanged.
- **Increment:** added `ScopeHead.inputFinEncoding` and `outputFinEncoding`
  in `AllDifferentCSPSourceSections.lean`. The checked input is one contiguous
  nonempty row payload, not an externally provided split. Reused the existing
  source parser with only its entry label changed to `startRow`: the initially
  empty outer counter sends control to suffix copying after exactly one scope.
  `scopeHead_outputsInTime` and `scopeHeadComputableInPolyTime` prove exact
  head/tail separation in at most `20(s+1)^2` bit-level steps, with every work
  stack cleared. No binary countdown or generic machine body is duplicated.
- **Size/progress:** `ScopeHead.output_length` proves no cell is added or lost;
  only the finite alphabet tags change. `tail_length_lt` proves strict progress
  even for an empty first scope. Arbitrary binary values, empty tails and
  repeated entries/rows are covered by the general machine proof.
- **Verification:** direct module check passes; five new headline axiom audits
  use only `propext`, `Classical.choice`, `Quot.sound`. The module is warning-free.
  Full `lake build` passes (3190 jobs); all 391 axiom lists use only
  these three standard axioms, with eight further axiom-free reports.
  Comment/string-aware prohibited-code scan and `git diff --check` pass.
  README and theorem-status catalogue/detail are synchronized; the full
  `cor:all-different-csp` remains **Partial**.
- **Failed approaches / useful API evidence:** strict tail shrinkage needed
  `omega` after simplifying lengths. Composing the reused suffix/restore runs
  left the head/tail encoding folded; unfolding the pair encoding and the
  local reversed head closed both output equality and cost accounting.
  Failed exploratory audit output is discarded; only final successful checks
  count. No unresolved blocker.
- **Ending state / next target:** this splitter is ready for commit/push.
  Next remove the isolated scope count using the pinned header-removal machine
  and preserve both endpoints through the split. The finite OR traversal,
  bounded pair loop, sorted/deduplicated positive rows, full objective assembly
  and final prime composition remain open. Push parity goes in automation memory.
- **Run time:** 2026-09-27 19:34:34 UTC (28 September AEST).

## 2026-09-28 — retain endpoints through complete one-scope extraction

- **Starting commit:** `4fda2712a19f04ee394998349774972c1381d6a7`; the preceding counted-scope splitter
  was pushed, with local/tracking/live remote ref parity verified.
- **Increment:** added `AllDifferentCSPScopePayload.lean`. It reuses the
  pinned `countedRowPayloadComputer` without changing or duplicating its
  program. The existing public theorem accepts whole sections of rows;
  `scopePayload_outputsInTime` and `scopePayloadComputableInPolyTime` instead
  check the same machine on one counted scope with arbitrary entry fields.
  The exact output removes only the length field and takes at most `2s+1`
  steps, including empty scopes, reversal and scratch cleanup.
- **Composition:** added `AllDifferentCSPScopeExtraction.lean`.
  `scopeHeadPayloadComputableInPolyTime` composes the counted split and
  pair-left header removal, preserving the exact remaining section.
  `scopeExtractionComputableInPolyTime` then applies the pinned pair-right
  adapter to preserve both binary endpoints. It starts at the contiguous
  nonempty scope payload, including the endpoints in its input length, and
  includes all parsing, copying, transfer and cleanup in a standard
  `TM2ComputableInPolyTime` witness.
- **Progress/correspondence:** `output_length_balance` charges precisely the
  removed count bits and delimiter; `remaining_length_lt` proves strict
  shrinkage even for empty scopes, and `query_length_le` bounds the pending
  membership query by the actual original state length. `adjacent_step`
  identifies the same-scope answer and unchanged tail question with the exact
  primal-graph recurrence. Checked examples include empty scopes, zero and
  repeated entries, large endpoints, and endpoints in separate scopes.
  These lemmas do not claim that query routing or the repeated OR driver
  has been implemented.
- **Verification:** direct module checks and targeted payload build pass.
  Final full `lake build` passes (3192 jobs); all 400 axiom lists use
  only the three standard axioms, with eight further axiom-free reports.
  Nine new headline audits use only `propext`, `Classical.choice`, `Quot.sound`
  (the recurrence uses only `propext` and `Quot.sound`). Both new modules are
  warning-free; existing dependency and three structural-module warnings
  remain. The comment/string-aware forbidden-code scan passes all 62 project
  Lean source/config files; `git diff --check` passes. Root imports, README
  and theorem-status catalogue/detail are synchronized. The full
  `cor:all-different-csp` remains **Partial**.
- **Failed approaches / exact APIs:** `stacks` is a reserved Lean token;
  renamed the local configuration helper `stackContents`. The pinned TM2
  configuration has no `TM2.Cfg.ext`, and no public
  `MachineComposition.evalsToInTimeMono` is available here. Definitional
  reduction followed by constructor congruence proves imported transitions;
  a structure update of `steps_le_m` weakens the time bound. Query-size
  simplification needed `Nat.add_assoc`. Broad simplification of composition
  witnesses expanded only one side's tagged pair encoding; returning the
  already definitionally equal witness directly (`exact composed/lifted`)
  avoids the mismatch. Only final successful checks/audits count as evidence.
- **Preservation / ending state:** sibling stays clean at `8fd9e1c`; thesis
  stays at `f1107f5` with the same twelve dirty statuses and binary-diff hash
  recorded above. Pins unchanged. Two verified increments completed; this
  second increment is ready for commit/push. Final parity goes in automation memory.
- **Best next target:** route the extracted endpoint/head/tail state into a
  same-scope query and retained endpoint/tail state, duplicating the endpoints
  with a checked finite pass. Compose the existing co-occurrence predicate,
  Boolean OR accumulator and empty/nonempty control into an actual scope loop;
  then build the bounded pair driver. Sorted/deduplicated positive rows, full
  objective assembly and final prime selection composition remain open.
- **Run time:** 2026-09-27 19:36:13 UTC (28 September AEST).

## 2026-09-29 — route and test one scope from the counted source

- **Starting commit:** `00e1dab5f5c402116b622b54b60b19e8467bbda2`;
  clean `main`, fetched upstream unchanged. Read instructions, current theorem
  status, relevant README/Lean sources, recent automation memory/log, and the
  active thesis corollary and proof.
- **Read-only context:** thesis remains `f1107f5`, with twelve dirty statuses
  and binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
  Sibling `lean-np-hardness` is clean at `453022e`; reviewed its checked
  pair-left/pair-right composition and newer canonical membership cleanup.
  The latter uses the framed certificate interface and does not provide this
  raw scope router. Reused the pinned pair adapters and composition unchanged;
  sibling, thesis, dependency pin and toolchain are untouched.
- **Increment:** added `AllDifferentCSPScopeRouting.lean`. Its concrete
  four-stack finite machine duplicates the two binary endpoints and routes
  the intact extracted scope and exact counted tail to the predicate and
  continuation respectively. `scopeRouting_outputsInTime` and
  `scopeRoutingComputableInPolyTime` prove `3s+3` steps, including all copying,
  order restoration and scratch cleanup. `ScopeRouting.output_length` charges
  exactly one extra endpoint copy; full output is at most `2s`.
- **Composition:** added `AllDifferentCSPScopeTest.lean`.
  `scopeTestComputableInPolyTime` composes extraction, routing and the existing
  one-scope predicate using the pinned pair-left adapter. It starts with the
  original contiguous nonempty counted scope section and both endpoints;
  no split, copied endpoint or answer is assumed as an external input.
  `result_eq_true` and `adjacent_step` establish exact same-scope semantics.
  `output_length_balance` shows the complete result replaces the first counted
  scope with one Boolean cell, hence never grows even for empty scopes.
  Checked examples cover empty scopes, zero/repeated/large endpoints, and
  rejection of endpoints occurring only in different scopes.
- **Verification:** direct module checks and targeted routing build pass.
  Full `lake build` passes (3194 jobs). Nine new headline audits pass;
  all 409 build axiom lists use only `propext`, `Classical.choice`, `Quot.sound`,
  with eight additional axiom-free reports. Comment/string-aware scan passes
  all 64 project Lean source/config files; `git diff --check` passes. New
  modules are warning-free; pre-existing warnings remain. Root imports,
  README and theorem-status catalogue/detail are synchronized. The full
  `cor:all-different-csp` remains **Partial**.
- **Failed approaches / useful APIs:** no proof/API blocker. Removed three
  redundant simp arguments for reducible encoding aliases. An initial direct
  dependent check ran before the routing build produced its `.olean`; reran
  after successful dependency completion. Only successful final checks count.
- **Ending state / next target:** verified increment ready for commit/push;
  parity is recorded in automation memory. Next compose Boolean OR
  accumulation with this test, proving a strictly shrinking complete iteration,
  then implement finite empty/nonempty control and repeated scope traversal.
  Bounded pair scanning, positive/full objective assembly and final prime
  selection composition remain open.
- **Run time:** 2026-09-28 19:20:53 UTC (29 September AEST).

## 2026-09-29 — compose one complete scope iteration with Boolean accumulation

- **Starting commit:** `370aaa6c62a449e195c50829bddeb610cd839f69`; the preceding
  routing/test increment was pushed, with local/tracking/live remote parity
  verified and a clean worktree before this increment.
- **Increment:** added `AllDifferentCSPScopeAccumulator.lean`. Its concrete
  three-stack finite machine consumes the old and tested Boolean answers,
  combines them with OR, restores the exact endpoint/tail state in order,
  and halts with cleared scratch stacks. `scopeAccumulator_outputsInTime`
  and `scopeAccumulatorComputableInPolyTime` prove a `2s+3` bound in complete
  input wire length; `output_length_balance` proves exactly one cell is removed.
- **Composition:** added `AllDifferentCSPScopeIteration.lean`.
  `scopeIterationComputableInPolyTime` lifts the complete one-scope test through
  the pinned pair-right adapter, preserving the old answer, then runs the
  accumulator. This includes extraction, all endpoint copies, both membership
  calls, transfers and cleanup. `nonempty_encode` proves an ordinary nonempty
  loop state already has the exact required wire format. `adjacent_invariant`
  preserves the accumulated answer OR the remaining primal-edge question.
  `output_length_balance` accounts for precisely the complete counted head
  removed; `output_length_lt` proves strict progress even for empty scopes.
- **Semantic boundary:** executable `finish` recursively applies the checked
  step. `finish_false_eq_adjacent` proves exact agreement with primal-edge
  co-occurrence. Examples distinguish matches in one scope from endpoints in
  different scopes, cover repeated entries and empty scopes, and preserve a
  previously true answer. This recursion is not yet a finite repeated
  dispatcher or a total runtime proof; the full corollary remains **Partial**.
- **Verification:** direct iteration check and targeted accumulator build pass.
  Full `lake build` passes (3196 jobs); all 418 axiom lists use only `propext`,
  `Classical.choice`, `Quot.sound`, with eight additional axiom-free reports.
  Nine new headline audits pass. Comment/string-aware forbidden-code scan
  passes all 66 project Lean source/config files; `git diff --check` passes.
  New modules are warning-free; existing warnings remain. Root imports,
  README and theorem-status catalogue/detail are synchronized. Clarified two
  routing comments to call its second output the continuation.
- **Failed approaches / exact proof evidence:** commutative rewriting before
  simplification left the trivial length goal `1 + (1 + n) = 2 + n`; removing
  the unnecessary commutativity arguments let the standard simp set close it.
  A following `omega` was then redundant and removed. For iteration lengths,
  `omega` treated lengths under reducible `ScopeTest.inputFinEncoding` and
  `ScopeExtraction.inputFinEncoding` (and the output aliases) as different
  atoms. Explicit `dsimp only` of those encoding aliases before arithmetic
  resolved this. Failed exploratory axiom output containing `sorryAx` is not
  evidence; every final successful audit uses only the three standard axioms.
  No unresolved API blocker.
- **Preservation / ending state:** sibling remains clean at `453022e`; thesis
  remains at `f1107f5`, with the same twelve dirty statuses and binary-diff hash
  recorded above. Pins unchanged. This verified increment is ready for
  commit/push; final parity is recorded in automation memory.
- **Best next target:** implement the finite scope dispatcher using this
  iteration witness. Scan the `Bool × (endpoint pair × counted scope payload)`
  wire for scope-tagged cells; even an empty first scope has a delimiter.
  Use `nonempty_encode` to load the body without an external split, reuse the
  checked loop/transfer pattern, and charge every cycle using strict length
  shrinkage. Exit must retain or emit the accumulated Boolean and clear all
  endpoint/work stacks. Then initialize the scan for each bounded pair and
  compose the existing negative-row emitter. Positive-row construction,
  complete objective assembly and final prime composition remain open.
- **Run time:** 2026-09-28 19:27:22 UTC (29 September AEST).

## 2026-09-30 — finite repeated scope traversal and total runtime

- **Starting commit:** `f7360d802ebb30a36eba67c4a8aa7d8509b5f18e`;
  clean `main`, fetched upstream unchanged. Read repository instructions,
  theorem catalogue, relevant README/Lean, active thesis corollary/proof,
  and recent automation memory/log before choosing this increment.
- **Read-only context:** sibling `lean-np-hardness` is clean at `1856a95`.
  Reviewed its new framed membership polynomial witness, pair adapters and
  checked composition/runtime APIs. The framed interface does not replace
  this raw counted-scope dispatcher; reused the pinned iteration and polynomial
  monotonicity without changing dependency `ad20a2e` or the toolchain. The local
  rank loop provides the checked control/transfer pattern; no reusable generic
  scope dispatcher was found upstream. Thesis remains at `f1107f5` with twelve
  dirty statuses and binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Declarations/files:** added `AllDifferentCSPScopeLoopMachine.lean` with
  finite scope-cell detection, body embedding, ordered entry/return transfers,
  `iteration_cycle` and `exit_run`. `source_present` proves a counted empty
  scope cannot be confused with an exhausted list. The body's halt returns
  to the dispatcher; final exit emits the exact Boolean and clears every
  endpoint, scratch and body stack.
- Added `AllDifferentCSPScopeLoop.lean`: `scopes_length_le_state`,
  `run_bounded`, `outputsInTime`, `scopeLoopComputableInPolyTime` and
  `scopeLoop_adjacent_outputsInTime`. Every iteration strictly shrinks the
  complete wire. Total runtime is `(s+1) * (P(s)+4s+4)` for original encoded
  length `s` and the checked iteration polynomial `P`, including all scans,
  calls, transfers and cleanup. With a false accumulator the exact result is
  existential co-occurrence in one scope. No numeric-magnitude/unit-cell
  substitution is made. README, theorem status, root imports and iteration
  correspondence comments are synchronized; the full corollary is **Partial**.
- **Checks:** direct module checks, targeted dispatcher build, and full
  `lake build` pass (3198 jobs). Ten new headline audits use only `propext`,
  `Classical.choice`, `Quot.sound`; full build has 428 standard-only axiom lists
  and eight axiom-free reports. Comment/string-aware prohibited-code scan
  passes all 68 project Lean source/config files; `git diff --check` passes.
  New modules are warning-free; existing dependency/structural warnings remain.
- **Failed experiment:** the scope-count induction initially left tuple
  projections unreduced, so `omega` treated the tail's scope count as a
  separate arithmetic atom. `dsimp only at tail` and the goal before arithmetic
  resolves it. Removed redundant alias simp arguments. Only the successful
  final checks/audits count as evidence; no unresolved API blocker.
- **Ending state / next:** verified increment ready for commit/push; remote
  parity is recorded in automation memory. Next construct the false initial
  state from the bare endpoint/counted-scope query and compose it with this
  loop. The bounded pair driver, positive rows, complete objective assembly,
  and final prime-selection composition remain open.
- **Run time:** 2026-09-29 19:20 UTC (30 September AEST).

## 2026-09-30 — initialized complete adjacency queries

- **Starting commit:** `d536401d757ce3a15b383586d368d1a75210e02e`;
  the preceding dispatcher/runtime increment was pushed, with clean tree and
  local HEAD, tracking ref and live remote main all equal before this increment.
- **Increment:** added `AllDifferentCSPScopeInitialization.lean`. Its finite
  two-pass machine preserves the complete endpoint/counted-scope query and
  prepends a false Boolean accumulator. `scopeInitialization_outputsInTime`
  and `scopeInitializationComputableInPolyTime` prove `2s+2` steps with every
  scratch stack cleared; `ScopeInitialization.output_length` proves exactly
  one cell is added, even for zero endpoints and an empty scope section.
- **Composition:** `scopeAdjacencyComputableInPolyTime` composes initialization
  and the complete finite loop through the pinned generic composition API.
  It computes `PrimalEdgeEnumeration.adjacent` from the bare serialized pair
  and counted scopes, including all queries, scope tests, transfers and cleanup.
  No externally supplied answer, scope split or prepared query is assumed.
- **Bounded-call interface:** `scopeAdjacency_query_length_le` bounds the
  entire query by twice the retained `BoundedRelabelledSections` wire length,
  for endpoints below its unary variable tally. `scopeAdjacency_steps_le`
  bounds each complete call by the composed polynomial at that doubled length.
  These lemmas support the next pair scan; they do not supply its query-copying
  or repeated-driver machines. Checked examples distinguish separate-scope
  occurrences from a shared scope and cover empty lists/scopes, zero/equal
  endpoints, repeated entries and a large binary endpoint.
- **Verification:** direct module check and final full `lake build` pass
  (3199 jobs). Seven new audits pass; full build has 435 standard-only axiom
  lists and eight axiom-free reports, using only `propext`, `Classical.choice`,
  `Quot.sound`. Comment/string-aware prohibited-code scan passes all 69 project
  Lean source/config files; `git diff --check` passes. New modules have no
  warnings; the existing dependency/three structural warnings remain.
  Root imports, README, theorem-status catalogue/detail and one-scope
  correspondence comments are synchronized. Full corollary stays **Partial**.
- **Failed approaches / useful API:** no proof/API blocker. Replaced a
  redundant `<;>` from the local initialization template with a direct `omega`
  proof; final build is warning-free in the new module. Reused upstream
  `compositionComputableInPolyTime`, `polynomial_eval_mono` and the checked
  binary length bound, with no sibling/dependency edits.
- **Preservation / ending:** sibling remains clean at `1856a95`; thesis remains
  `f1107f5` with the same twelve dirty statuses and binary-diff hash recorded
  above. Verified increment ready for commit/push; final parity is recorded in
  automation memory.
- **Best next target:** build the finite outer candidate-pair scan on
  `BoundedRelabelledSections`: construct/copy each endpoint/scope query while
  retaining the unary bound, full scopes, scan counters and emitted pairs;
  call this adjacency witness, filter increasing endpoints, and advance the
  bounded grid. Then compose negative-row emission. Positive-row construction,
  full objective assembly and final prime-selection composition remain open.
- **Run time:** 2026-09-29 19:25 UTC (30 September AEST).


## 2026-10-01 — construct both candidate queries and retain the full scan state

- **Starting commit:** `bde860ebaee405ae9a731ffc74294fe36ffd51db`;
  clean `main`, fetched upstream unchanged, local/tracking/live main equal.
  Read instructions, theorem status, relevant README/Lean, the active thesis
  corollary/proof, and recent automation memory/log before this increment.
- **Read-only review:** sibling `lean-np-hardness` is clean at `0e178bb`.
  Its new `BooleanCopy.whole_word` restores a separately loaded Boolean
  certificate and ends at a live continuation, not canonical `haltList`.
  It does not supply this mixed-alphabet CSP routing contract. Reused existing
  pair encodings, composition/runtime APIs and local routing proof patterns;
  dependency remains `ad20a2e`, with no sibling edits. Active thesis remains
  `f1107f5` with twelve dirty statuses and unchanged binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Increment:** added `AllDifferentCSPPairQueries.lean`.
  `PairQueries.inputFinEncoding` checks binary candidate endpoints, ranked
  domain occurrences, the unary variable bound, intact scopes and accumulated
  edge rows. `pairQueries_outputsInTime` and `pairQueriesComputableInPolyTime`
  construct both strict-comparison and complete counted-scope queries while
  retaining that entire state, in at most `4s+4` finite-machine steps.
  All copies, ordered restoration, exhaustion transitions and scratch cleanup
  are included. `output_length` charges two extra endpoint copies and one
  scope-section copy; `output_length_le` bounds complete output by `3s`.
- **Verification:** direct module check, targeted build (3175 jobs), and full
  `lake build` (3200 jobs) pass. Six new audits pass: five use only `propext`,
  `Classical.choice`, `Quot.sound`, and retention is axiom-free. The full build
  has 440 standard-only axiom lists and nine axiom-free reports. Prohibited-code
  scan and `git diff --check` pass. Root import, README and both theorem-status
  correspondence locations are synchronized. New module warning-free; existing
  dependency/structural warnings remain. Full corollary stays **Partial**.
- **Failed approaches / blockers:** no proof/API failure in this increment.
  The generic sibling copy kernel has a different input alphabet and endpoint
  contract; no dependency upgrade or generic foundation duplication was needed.
- **Ending state / next:** this verified increment is ready for commit/push;
  parity is recorded in automation memory. The separate candidate-test module
  is in progress and excluded from this commit. Next compose binary comparison,
  full adjacency and conjunction while retaining state, then implement bounded
  pair advancement and conditional edge emission. Positive rows, complete
  objective assembly and final prime-selection composition remain open.
- **Run time:** 2026-09-30 19:22 UTC (1 October AEST).


## 2026-10-01 — compose the complete candidate-edge filter with state retention

- **Starting commit:** `96bfbf2920815b3af56454d2ef0eeaad7fa9ce1a`;
  query-routing increment pushed and local/tracking/live main parity verified.
  Only the separately identified candidate-test work remained uncommitted.
- **Increment:** added `AllDifferentCSPPairTest.lean`.
  `pairQueryTestComputableInPolyTime` composes the existing serialized binary
  strict comparison, complete initialized adjacency traversal, and finite
  conjunction using the pinned pair adapters. `pairTestComputableInPolyTime`
  composes query construction and retains all original scan state, so no
  comparison, adjacency answer or duplicated source is supplied externally.
  Preparation, all scope iterations, every transfer and cleanup are charged
  in the standard `TM2ComputableInPolyTime` witness.
- **Semantics and size:** `accept_eq_true` requires increasing endpoints in
  one common scope; `accept_iff_mem_enumerate` identifies the exact existing
  edge filter for bounded candidates. `accept_ofRuntimeSystem` connects it
  directly to the thesis primal graph on compiler-produced sections.
  `retained_eq` preserves the whole input, and `output_length` charges exactly
  one added answer cell. `state_length_le_cubic` proves `12(s+1)^3` cells for
  a bounded candidate with at most `n^2` bounded accumulated edges, measured
  against immutable section length `s`; `pairTest_bounded_steps_le` bounds a
  complete call by its polynomial at that cubic argument. These hypotheses
  must still be established by the future outer dispatcher.
- **Verification:** direct module check and full `lake build` pass (3201 jobs).
  Ten new headline audits pass; nine use only `propext`, `Classical.choice`,
  `Quot.sound`, while retention is axiom-free. Full build has 449 standard-only
  axiom lists and ten axiom-free reports. The comment/string-aware prohibited
  code scan passes all 71 Lean source/config files; `git diff --check` passes.
  Examples cover separate scopes, overlapping/repeated scopes, empty scopes,
  reverse/self-pairs, a large binary endpoint and an entirely empty state.
  New modules warning-free; existing warnings unchanged. Root import, README,
  theorem-status catalogue/detail and log synchronized. Corollary **Partial**.
- **Failed approach / exact error:** the empty-state example's `by decide`
  failed to synthesize `Decidable (evaluate ... = ...)` through the nested
  output abbreviation. Its equality reduces definitionally, so `rfl` closes
  the example without a new instance or computational shortcut. Removed an
  unnecessary integer square hypothesis from the cubic natural-number proof;
  bare `nlinarith` passes. No unresolved API blocker; failed exploratory
  output is not counted as audit evidence.
- **Preservation:** sibling remains clean at `0e178bb`; thesis remains
  `f1107f5` with its same twelve dirty statuses and binary-diff hash above.
  Dependency and toolchain unchanged. Verified increment ready for commit/push;
  final remote parity is recorded in automation memory.
- **Best next target:** build initialization and bounded pair advancement on
  `PairQueries.Input`, with an empty-accumulator seed and explicit zero-variable
  exit. Add conditional ordered edge-row emission from `PairTest.evaluate`,
  then a finite repeated dispatcher maintaining bounded counters, at most
  `n^2` accumulated rows, and a decreasing grid budget. Compose the existing
  negative-row emitter only after that enumeration machine is checked.
  Positive rows, complete objective assembly and final prime composition remain.
- **Run time:** 2026-09-30 19:25 UTC (1 October AEST).


## 2026-10-02 — initialize the bounded pair scan from the actual compiler input

- **Starting commit:** `2fa57d87ebfe4f63bc08bc1c68824ac5112be8b7`, clean
  `main`, fetched upstream unchanged (0/0 ahead/behind). Read repository
  instructions, theorem status, relevant README/Lean, active thesis corollary
  and proof, and recent automation memory/log.
- **Read-only review:** sibling `lean-np-hardness` is clean at `560f0c3`.
  `PreservingMembership.whole_list` retains a preloaded Boolean certificate
  at a live continuation; loading and repeated dispatch remain absent. It
  does not supply this mixed-alphabet CSP initial-state conversion. Reused
  pinned encodings and checked composition APIs; dependency remains `ad20a2e`.
  Active thesis remains `f1107f5` with twelve dirty files and unchanged
  binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Increment:** added `AllDifferentCSPPairInitialization.lean`.
  `pairInitialization_outputsInTime` and `pairInitializationComputableInPolyTime`
  construct `((0,0), value, [])` with all original sections retained, in
  `2s+2` finite-machine steps. Both copying passes, exhaustion checks and
  canonical halt are charged; all scratch stacks are empty. Zero endpoints
  and the empty accumulator add no cells. `zero_edges` covers zero variables
  even with out-of-range scope entries. The composed
  `runtimeCompilerPairInitializationComputableInPolyTime` starts at the actual
  Boolean compiler input and includes preparation and domain relabelling.
- **Verification:** direct Lean check and six headline axiom audits pass;
  only `propext`, `Classical.choice`, `Quot.sound` occur, with retention
  axiom-free. Full `lake build` passes (3202 jobs), the comment/string-aware prohibited-code
  scan passes all 72 project Lean source/config files, and `git diff --check`
  passes. New module warning-free; existing warnings unchanged. Root imports, README and both status
  correspondence locations synchronized; corollary remains **Partial**.
- **Proof repair:** simplification left `encodeNum 0` and the empty raw
  `rowFields` encoding opaque. Explicitly unfolding `encodeNum`,
  `CountedNatRows.rowFields` and `SourceOrderRawFields.encode` closes both
  wire equalities. Failed exploratory diagnostics are not audit evidence.
- **Next:** implement and verify bounded pair advancement and conditional
  edge emission, then repeated finite dispatch. Positive rows, full objective
  assembly and final prime composition remain open. No unresolved API blocker.
- **Run time:** 2026-10-01 19:22 UTC (2 October AEST; rounded to minute).


## 2026-10-02 — prove the bounded scan invariant and exact ordered edge output

- **Starting commit:** `506204c10fa66ef0dcc4aad18143af75b0dfa183`;
  initialization increment pushed, with HEAD/tracking/live main parity verified.
- **Increment:** added `AllDifferentCSPPairAdvance.lean`. `afterTest` consumes
  the actual retained-state Boolean test result, conditionally appends the
  current pair, and advances the row-major binary endpoint values.
  `afterTest_invariant` preserves bounded counters, at most one emitted row
  per visited candidate, sound edge membership and strict lexicographic order.
  `advance_budget` decreases the remaining grid budget by exactly one.
  `run_position`, `run_exhausted`, `run_budget` and `run_stable` prove the
  executable traversal visits exactly `n^2` candidates and then stays fixed.
- **Exact semantics:** `run_pair_at` identifies the unique visit for every
  bounded pair. `run_edges_eq` proves exact ordered list equality with
  `BoundedRelabelledSections.edges`, not just inclusion; `run_ofRuntimeSystem`
  connects this to the existing thesis primal-edge correspondence. Empty and
  singleton grids, self/reverse pairs, overlapping/repeated scopes and
  out-of-range scope entries are included. Terminal `(n,0)` requires no test.
- **Bit-size / complexity boundary:** generalized the existing estimate to
  `PairTest.state_length_le_cubic_of_le`, preserving its strict-bound API.
  `iterate_length_le_cubic` now bounds every reached state by `12(s+1)^3`,
  including terminal and zero-variable states, without supplied invariant
  assumptions. `iterate_test_steps_le` supplies the full checked predicate
  call bound at that cubic argument. `iterations_le_wire_square` bounds the
  candidate count by `s^2` using the retained unary variable tally.
  These are semantic iteration and size/call bounds, not a finite machine
  for counter advancement, conditional emission or repeated dispatch.
  The full corollary remains **Partial**.
- **Verification:** direct Lean check and thirteen new module headline audits
  pass; the generalized bound adds one audit. All use only `propext`,
  `Classical.choice`, `Quot.sound`. The targeted initialization/dependency build
  passes (3177 jobs). Full `lake build` passes (3203 jobs); all 73 project Lean
  source/config files pass the prohibited-code scan; `git diff --check` passes.
  Final build axiom lists contain only the three standard axioms above, with
  no warnings in the new/changed pair modules. Root imports, README and both
  status locations synchronized.
- **Proof repairs:** a conditional projection needed explicit branch splitting
  rather than `simp`; membership in a singleton needed `List.mem_singleton.mp`
  before substitution. `omega` treated a let-bound state and an unannotated
  inferred invariant as different arithmetic atoms; annotating `Invariant state`
  fixed the alignment. For exact candidate visits, rewrite `Nat.min_eq_left`
  before unfolding `ordinal`; unfolding first hides the syntactic rewrite
  target. The final conditional uses the normalized endpoint bound `hb.1`.
  Failed diagnostics are excluded from successful axiom evidence. No unresolved
  Lean API blocker; no repeated failed approach from earlier runs.
- **Next:** realize `PairAdvance.afterTest` as a finite serialized transition:
  route/copy endpoint fields, append `[2,i,j]` only for a true result, increment
  the inner endpoint or reset it while incrementing the outer endpoint, and
  retain domains, unary bound and full scopes. Add serialized exhaustion
  control and the repeated dispatcher, reusing the proved invariant, exact
  output and grid budget. Then compose the checked negative-row emitter.
  Positive rows, complete objective assembly and final prime composition remain.
- **Preservation / ending:** sibling and active thesis are read-only; dependency
  and toolchain unchanged. This verified increment is committed/pushed after
  final checks; final hashes and remote parity are recorded in automation memory.
- **Run time:** 2026-10-01 19:30 UTC (2 October AEST; rounded to minute).


## 2026-10-03 — finite conditional edge emission with complete state retention

- **Starting commit:** `c25b4387c08fa2be4b9b9ed7a0ab36b636826d54`, clean
  `main`; fetched upstream unchanged, 0/0 ahead/behind. Read instructions,
  status, relevant README and Lean modules, active thesis proof and recent
  automation log/memory. `CODEX_HOME` was unset in the command environment;
  read the supplied automation directory at `/Users/gregb/.codex/automations`.
- **Read-only review:** sibling `lean-np-hardness` is clean at `24d007a`.
  Its new `ReusableMembership.whole_query` extracts a framed Boolean query,
  preserves a certificate and clears its workspace at a live continuation.
  It supplies no mixed-alphabet conditional CSP edge-row emitter. Reused the
  pinned pair encodings/runtime/composition APIs; dependency stays `ad20a2e`.
  Thesis remains `f1107f5`, with the same twelve dirty files and binary-diff
  SHA-256 `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Increment:** added `AllDifferentCSPPairEmit.lean`. `PairEmit.emit` consumes
  the tested answer and conditionally appends exactly the counted `[2,i,j]`
  edge row, retaining endpoints, domains, unary count, scopes and old edges.
  `PairEmit.afterTest_eq` identifies the result with the retained portion of
  the existing abstract advancement step. `pairEmit_outputsInTime` and
  `pairEmitComputableInPolyTime` implement this with a concrete finite machine
  in `4s+5` steps for the complete tested-state wire length. All copying,
  endpoint restoration, delimiters, exhaustion transitions and scratch cleanup
  are charged. `output_length` gives exact growth; `output_length_le` bounds
  the entire output by `2s+5`. Empty binary words and both answer branches
  are included; no supplied endpoint bound is required by the emitter.
- **Verification:** direct module check and six new headline audits pass;
  retention/abstract-step correspondence are axiom-free, the others use only
  `propext`, `Classical.choice`, `Quot.sound`. Full `lake build` passes
  (3204 jobs); comment/string-aware prohibited-code scan passes all 74 project
  Lean/config sources, and `git diff --check` passes. New module warning-free.
  Root import, README, both status locations and abstract-step notes updated.
  Full corollary remains **Partial**.
- **Proof repairs:** inferring a branch-joined `Run` through metavariables fixed
  its start state to `false`; specifying the complete start/end/time type
  before splitting the flag resolves it. Heterogeneous `++` inference failed
  with `HAppend (List PairQueries.inputFinEncoding.Γ) (List Output)`; explicit
  `List.append (α := Output)` resolves the reducible alphabet. `encodeNat 2`
  is not definitionally `[false,true]`; rewrite `Num.ofNat'_bit/ofNat'_one`.
  A polymorphic constant-none filter lemma clears discarded tagged sections.
  Failed exploratory diagnostics are excluded from audit evidence.
- **Next / ending:** commit/push this verified increment, then compose the
  computed candidate test with emission and prove the reached-state size/call
  bounds. Counter advancement, exhaustion control, repeated finite dispatch,
  positive rows, full assembly and final prime composition remain open.
  Post-push parity is recorded in automation memory.
- **Run time:** 2026-10-02 19:26 UTC (3 October AEST; rounded to minute).


## 2026-10-03 — compose computed candidate filtering with edge emission

- **Starting commit:** `36faa1d36052ff6826c02f1f79d8c0a49447f7f7`;
  conditional-emission increment pushed, HEAD/tracking/live main parity checked.
- **Increment:** added `AllDifferentCSPPairFilter.lean`.
  `pairFilterComputableInPolyTime` composes the complete existing candidate
  test with the finite emitter using the pinned checked composition API.
  It starts with the serialized candidate state; comparison, full scope
  traversal, answer construction, transfers, emission and cleanup are internal.
  `mem_rows_iff_primalEdges` says precisely that each output row was already
  accumulated or is the current pair accepted by the thesis primal graph.
  `afterTest_eq` isolates the remaining counter change. `exhausted_eq` checks
  unchanged terminal `(n,0)` states, including zero variables.
- **Size/runtime:** `output_length_le_cubic` uses the proved abstract invariant
  to bound the complete emitted state by `12(s+1)^3` before counter advance.
  `pairFilter_iterate_steps_le` bounds all complete filter/emission calls along
  the semantic scan by the checked composition polynomial at that cubic input
  bound. This is not a finite repeated-dispatch or counter-advance theorem.
  Full corollary remains **Partial**.
- **Verification:** direct module check passes, then full `lake build` passes
  (3205 jobs). Eight new audits use only standard axioms, two are axiom-free;
  full build reports 478 standard-only axiom lists and 15 axiom-free reports.
  All 75 project Lean/config sources pass the comment/string-aware prohibited
  code scan, and `git diff --check` passes. Both new modules are warning-free.
  Examples cover separate scopes, overlapping/repeated scopes, accepted pairs
  and the empty state. Root import, README and both status locations updated.
- **Failed approaches:** no proof/API failure in this composition increment;
  removed a redundant simplifier argument flagged by the linter. No unresolved
  Lean API blocker. Sibling remains clean at `24d007a`; active thesis dirty
  diff is byte-for-byte unchanged, SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Next / ending:** implement the serialized row-major `nextPair` operation
  and exhaustion check against the retained unary variable count, then build
  repeated finite dispatch using `PairAdvance`'s invariant, decreasing budget,
  exact output theorem and the checked filter/emission body. Compose the
  existing negative-row emitter afterward. Positive rows, objective assembly
  and final prime composition remain. Commit/push this verified increment;
  final ref parity and clean-tree evidence are recorded in automation memory.
- **Run time:** 2026-10-02 19:29 UTC (3 October AEST; rounded to minute).

## 2026-10-04 — checked inner and outer binary counter actions

- **Starting commit:** `8f8c29ec1de73e3092b434fa3a3dc3ac1904756d`;
  clean main, fetched upstream unchanged, local/tracking/live refs equal.
  Read instructions, theorem status, current pair modules and relevant README,
  recent log/memory, and the active thesis corollary/proof.
- **Reuse review:** sibling `lean-np-hardness` read-only, clean at `f90d512`.
  Its latest retained query-count work is for certificate membership, not this
  mixed-alphabet counter state. Reused binary successor, pair-left, pair-right
  and sequential composition at the existing pinned dependency `ad20a2e`;
  no sibling/dependency changes. Active thesis stays at `f1107f5`, its twelve
  dirty files preserved; binary-diff SHA-256 is
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Increment:** added `AllDifferentCSPPairCounters.lean`.
  `pairCounterReset_outputsInTime` and `pairCounterResetComputableInPolyTime`
  prove the concrete three-stack reset removes precisely the second endpoint
  in `2s+2` steps, retaining all other bits in order and clearing scratch space.
  `pairInnerCounterComputableInPolyTime` increments the second binary endpoint;
  `pairOuterCounterComputableInPolyTime` resets it and increments the first.
  Both reuse the checked successor kernel and adapters, including transfers.
  `resetSecond_length` gives exact deleted length; `inner_length_le` and
  `outer_length_le` bound growth by one cell. `nextPair_eq` identifies both
  actions with the abstract branches. No branch-selection/loop claim yet.
- **Verification:** direct module check and full `lake build` pass (3206 jobs).
  Nine new audits are standard-only or axiom-free. All 76 project Lean/config
  sources pass the comment/string-aware prohibited-code scan; diff check passes.
  Examples cover carry across 7 to 8, retained empty scopes and prior edges.
  Root import, README, both status locations and correspondence comment updated;
  full corollary remains **Partial**. No failed proof approach or unresolved API
  error; standalone unary-to-binary conversion was not found in the pinned API,
  so no unverified conversion was assumed for branch selection.
- **Next / ending:** compose filtering with each counter action and relate the
  complete branches to `afterTest` and `advance`. Choosing between them from the
  retained bound, exhaustion control, repeated finite dispatch, positive rows,
  objective assembly and final prime composition remain. Commit/push this
  checked increment; remote parity is checked immediately after the push.
- **Run time:** 2026-10-03 18:23 UTC (4 October AEDT; rounded to minute).


## 2026-10-04 — compose complete candidate-step branches

- **Starting commit:** `29d41cf52b1b3b5e295464533d11b07d09d47359`;
  first counter increment pushed, clean tree and HEAD/tracking/live main parity
  verified. Corrected that entry's rounded run timestamp from 18:26 to 18:23 UTC.
- **Increment:** added `AllDifferentCSPPairStepBranches.lean`.
  `pairInnerStepComputableInPolyTime` and `pairOuterStepComputableInPolyTime`
  compose the complete computed candidate test and conditional emitter with
  each checked counter action. No predicate answer or intermediate state is
  supplied externally to either machine. Each is an unconditional branch
  implementation; selecting the appropriate one is still a machine obligation.
  `afterTest_eq`, `advance_eq_inner`, `advance_eq_outer` and `run_succ_eq`
  connect the branches exactly to the existing scan specification.
  `inner_invariant`, `outer_invariant`, `budget` and `run_succ_length_le`
  preserve the invariant, exact one-candidate budget decrease and `12(s+1)^3`
  reached-state wire bound under the appropriate branch condition.
  `final_outer` proves that the last active outer call reaches `(n,0)` with
  exactly the complete ordered edge list for every positive variable count.
  Separate singleton examples check the last call's rejecting self-pair case.
- **Runtime:** both complete branch calls have uniform bounds given by their
  checked composition polynomials evaluated at `12(s+1)^3` for original
  retained-section length `s`. All comparison, scope traversal, emission,
  arithmetic and transfer costs are internal. This does not claim free branch
  selection, a finite repeated driver or its full runtime.
- **Verification:** direct new-module check and full `lake build` pass (3207
  jobs). Eleven new headline audits contain only propext/Classical.choice/
  Quot.sound or are axiom-free; the full build reports 495 standard-only axiom
  lists and 18 axiom-free declarations. All 77 project Lean/config files pass
  the comment/string-aware prohibited-code scan; diff check passes. Both new
  modules are warning-free. README, both status locations, root import and
  correspondence comments synchronised; corollary stays **Partial**.
- **Failed approach / repair:** direct `nlinarith` could not infer that the last
  candidate's second endpoint is `n-1` from `i*n+j = n^2-1`. A smaller explicit
  equality `i*n+j+1 = n^2` proved by `omega`, plus
  `Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)`, closes the arithmetic proof.
  The failed diagnostic's `sorryAx` output is excluded from successful audits;
  no source placeholder or unresolved Lean error remains.
- **Boundaries / ending:** sibling remains clean and unchanged at `f90d512`;
  active thesis dirty diff has the same SHA-256 recorded above. Commit/push
  this second verified increment and check all three refs; final ref/clean-tree
  evidence is recorded in automation memory.
- **Best next step:** implement finite selection of the row-major branch from
  `j+1 < n` and exhaustion from `i < n`, using the retained unary variable
  bound and existing binary arithmetic. Then implement the repeated dispatcher
  using these complete branch machines, the decreasing budget, cubic wire
  invariant and exact final edge theorem; compose negative-row emission.
  Positive rows, objective assembly and final prime composition remain open.
- **Run time:** 2026-10-03 18:29:31 UTC (4 October AEDT).

## 2026-10-05 — compute a retained binary bound for pair-scan control

- **Starting commit:** `5c030f5ecf84d4149c595cbf5303e7e712196a71`, clean
  main, fetched upstream unchanged, HEAD/tracking/live main equal. Read
  instructions, theorem status, relevant README/Lean sources, recent log and
  memory, and the active thesis corollary and proof.
- **Read-only review:** sibling `lean-np-hardness` is clean at `0cdd680`.
  Its new membership outer-decrement kernel does not provide this CSP bound
  conversion. The pinned `ad20a2e` APIs supply binary arithmetic, pair adapters
  and sequential composition; dependency and sibling unchanged. Found the
  required unary counting proof in our existing `StructuralBinaryHeaderMachine`;
  reuse its complete machine with empty payload rather than duplicate arithmetic.
  Active thesis remains at `f1107f5`, twelve dirty files preserved; binary diff
  SHA-256 `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Increment:** `UnaryBoundEncoding` supplies checked unary-tagged and raw
  binary natural encodings. `unaryBound_outputsInTime` and
  `unaryBoundComputableInPolyTime` reuse the structural-header machine in
  `8(n+1)^2` steps, including zero and all binary carry cases.
  New `AllDifferentCSPPairBound.lean` copies the actual retained unary field in
  `3s+3` steps without changing any original state cell. The composed
  `pairBoundComputableInPolyTime` returns the binary bound paired with the exact
  original state, charging all transfers and scratch cleanup. `binary_length`
  is exact; `binary_length_le` bounds the complete output by `2s+1`.
- **Verification:** direct header and pair-bound checks pass; full `lake build`
  passes (3208 jobs). Nine new audits are standard-only or axiom-free. The
  comment/string-aware scan passes all 78 project Lean/config sources; diff
  check passes. README, both status locations and root import synchronized;
  `cor:all-different-csp` remains **Partial**.
- **Failed diagnostic:** an initial dependent-module check ran before the
  updated header `.olean` finished building, so new declarations were unknown.
  Awaiting the dependency build and rerunning resolves all diagnostics without
  proof changes. Failed output is excluded from successful axiom evidence.
- **Next / ending:** use the computed bound to construct retained comparison
  queries for `i<n` and `j+1<n`, then implement conditional/repeated finite
  dispatch. Positive rows, complete objective assembly and final prime
  composition remain open. Commit/push this verified increment and check
  local/tracking/live ref parity before continuing.
- **Run time:** 2026-10-04 18:24 UTC (5 October AEDT; rounded to minute).

## 2026-10-05 — finite continuation and exhaustion predicates

- **Starting commit:** `273e82b5fabaf9ff36ddd29785517ca5f60029a3`;
  bound-conversion increment pushed, clean tree and HEAD/tracking/live main
  parity verified before this second increment.
- **Increment:** added `AllDifferentCSPPairControl.lean`. A finite six-stack
  router copies the selected endpoint and reverses the computed raw bound into
  the checked binary-comparison input while retaining every original state
  cell. `pairControlRoute_outputsInTime` bounds all routing and cleanup by
  `5s+5` for its complete bound-bearing input.
  `pairActiveComputableInPolyTime` computes `i<n` from the original pair state;
  `pairContinuesComputableInPolyTime` computes `j+1<n`. Both include unary-bound
  construction, all routing, successor where needed, binary comparison,
  transfers and cleanup through the pinned composition/pair-adapter APIs.
- **Correspondence/runtime:** each test adds exactly one answer cell and retains
  the original state unchanged. `PairControl.advance_eq` identifies the two
  computed answers with the existing exact step recurrence; `run_active_iff`
  proves that the active answer holds exactly for the first `n^2` semantic
  cycles, including zero variables. Both `*_iterate_steps_le` theorems bound
  complete control calls by their composition polynomials at `12(s+1)^3` for
  original retained-section length `s`, without new invariant assumptions.
  Kernel-reduced examples cover empty/singleton bounds, row wrapping, binary
  carry, retained edges and an endpoint far beyond the supplied bound.
- **Verification:** direct new-module checking and full `lake build` pass
  (3209 jobs). Ten new headline audits are standard-only or axiom-free; the
  complete build reports 512 standard-only axiom lists and 20 axiom-free
  declarations. Comment/string-aware prohibited-code scan passes all 79
  project Lean/config sources; diff check passes, and new modules are warning
  free. Root import, README, both status locations and older pair-module
  correspondence comments are synchronized. Corollary remains **Partial**.
- **Proof repair:** tuple-valued examples did not synthesize `Decidable` through
  the output abbreviation. Their equalities reduce definitionally, so `rfl`
  checks them directly; no decidability instance or evaluation axiom added.
  The finite-machine and recurrence proofs passed without an API blocker.
- **Preservation / ending:** sibling stays clean at `0cdd680`, no dependency
  change. Active thesis dirty diff retains SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
  Commit/push this verified increment, then verify HEAD, tracking and live main;
  final parity and clean-tree evidence are recorded in automation memory.
- **Next:** implement the finite conditional dispatcher: test active, halt with
  retained state if false, otherwise test continuation and invoke the checked
  inner/outer complete step. Repeat using the decreasing `PairAdvance.budget`,
  cubic reached-state bound and original-input call bounds. Then compose the
  existing negative-row emitter. Positive rows, complete objective assembly
  and final prime composition remain open.
- **Run time:** 2026-10-04 18:32 UTC (5 October AEDT; rounded to minute).

## 2026-10-06 — checked conditional calls on retained pair state

- **Starting commit:** `3ecf599edbc52844cafbfb0410975918d598ba78`;
  clean main, fetched upstream unchanged, local/tracking/live main equal.
  Read instructions, theorem status, relevant README and Lean sources, recent
  log/memory, and the active thesis corollary and proof.
- **Read-only review:** sibling `lean-np-hardness` clean at `02422be`.
  Its latest count-controlled membership loop offers a useful halt-redirection
  pattern, but no conditional-call API for this CSP state. Reused the pinned
  `ad20a2e` finite-machine interfaces and generic output-size polynomial;
  sibling and dependency unchanged. Active thesis remains at `f1107f5`, twelve
  dirty files preserved; binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Increment:** added `AllDifferentCSPPairGate.lean`. Its finite controller
  reads the actual tagged Boolean and either invokes a checked state transformer
  or restores every input cell without entering it. `source_present` checks
  that only the answer cell triggers the call. `skip_run` costs `2s+2`;
  `call_run` adds `2s+2t+4` transfer/control steps to the original body runtime,
  for complete input/output lengths `s,t`. Both clear all work stacks.
  `outputsInTime` and `computableInPolyTime` use the existing generic output-size
  polynomial to bound all transfers. This is a conditional-call primitive;
  concrete continuation/exhaustion composition is the next increment.
- **Verification:** direct module check and full `lake build` pass (3210 jobs).
  Five new headline audits use only propext/Classical.choice/Quot.sound; the
  full successful build reports 517 standard-only lists and 20 axiom-free
  declarations. Comment/string-aware prohibited-code scan and diff check pass.
  New module warning-free; README, both status locations and root import
  synchronized. Full corollary remains **Partial**.
- **Diagnostics:** adapting the existing local call embedding initially left
  partial function applications in simp lists, which must instead name the
  declarations to unfold. Formatting also exposed application-parenthesis and
  tactic-layout errors; these were repaired without changing the machine or
  its bound. All failed-build axiom reports were excluded from audit evidence.
  No unresolved Lean error remains in this increment.
- **Ending / next:** commit and push this checked conditional controller, then
  compose both branch gates with the actual continuation/exhaustion predicates
  and a checked answer-erasure pass. A draft dispatcher is deliberately excluded
  from this commit until its own build/audits pass. Repeated finite dispatch,
  negative-row composition, positive rows, objective assembly and final prime
  composition remain. Final ref parity is checked after the push.
- **Run time:** 2026-10-05 18:26 UTC (6 October AEDT; rounded to minute).

## 2026-10-06 — complete finite selection and exhaustion dispatch

- **Starting commit:** `6ad77e87f705f43a177c3416985847ff21f46457`;
  conditional-controller increment pushed, local/tracking/live main parity
  verified. The only draft was this run's untracked dispatcher.
- **Increment:** added `AllDifferentCSPPairDispatch.lean`.
  `PairDecisionEraseMachine.outputsInTime` and
  `pairDecisionEraseComputableInPolyTime` remove precisely the temporary
  Boolean answer in `2s+2` steps while preserving every state cell in order
  and clearing scratch storage.
  `PairDispatch.selectedComputableInPolyTime` computes continuation and applies
  complementary gates around the existing complete inner/outer branches.
  Both retain the original choice, so exactly one body is invoked.
  `PairDispatch.computableInPolyTime` additionally computes exhaustion and
  skips that whole active step when finished, implementing exactly
  `PairAdvance.advance` on every checked input, with no externally supplied
  predicate, reached-state invariant or endpoint-bound assumption.
- **Runtime / next-step contract:** `iterate_steps_le` and
  `run_step_outputsInTime` bound complete dispatched calls by the checked
  composition polynomial at `12(s+1)^3`, for original retained-section bit
  length `s`. The latter returns exactly `PairAdvance.run value (k+1)` from
  `run value k`; all tests, calls, arithmetic, row emission, transfers and
  cleanup are charged. These are single-call results, not a repeated-machine
  or full compiler runtime theorem.
- **Verification:** direct dispatcher check and full `lake build` pass (3211
  jobs). Six new headline audits are standard-only. The full successful build
  reports 523 standard-only axiom lists and 20 axiom-free declarations.
  Comment/string-aware prohibited-code scan passes all 81 Lean/config sources;
  diff check passes. New modules warning-free. Kernel-reduced examples cover
  zero/singleton bounds, binary carry, row wrapping, repeated/empty scopes,
  retained prior edges and an exhausted out-of-range pair that would otherwise
  pass the edge predicate. Root import, README, both status locations and
  pair-module correspondence comments synchronized; corollary stays **Partial**.
- **Diagnostic:** the first composition check needed record-field tactic
  indentation after `outputsFun := ...`; both compositions then checked
  without a type/API or mathematical blocker. Failed diagnostic axiom reports
  are excluded from the successful audit. The final full build passed after
  correspondence-comment updates, checking the committed sources exactly.
- **Preservation:** sibling remains clean at
  `02422be8f0acac7775e4b6f56f0a8c780c6b293b`; pinned dependency unchanged.
  Active thesis dirty diff retains SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Ending / best next step:** commit/push this complete single-step machine,
  then implement the repeated finite driver using computed active tests,
  `PairDispatch.run_step_outputsInTime`, `PairAdvance.budget`, the cubic
  reached-state bound and the exact final edge theorem. Charge the final
  exhausted test and every inter-call transfer. Compose negative-row emission
  afterward. Positive rows, objective assembly and final prime composition
  remain open. Final clean-tree and three-ref parity are recorded in automation
  memory after pushing.
- **Run time:** 2026-10-05 18:30:32 UTC (6 October AEDT).

## 2026-10-07 — finite repeated pair-scan controller

- **Starting commit:** `00aa630cccaf4a7446a169e66b6749186b8477f5`, clean
  `main`; fetch and live remote check confirmed all three refs agree.
  Read instructions, status, relevant README/Lean modules, recent automation
  log/memory and the active thesis corollary/proof.
- **Read-only upstream review:** sibling `lean-np-hardness` is clean at
  `b450a5a`; its counted membership loop supplies a useful halt-redirection
  pattern but no generic checked loop for this CSP state. Reused the pinned
  `ad20a2e` composition and runtime APIs and the existing local scope-controller
  proof pattern. No sibling or dependency edits. The active thesis's twelve
  dirty files remain untouched, with binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Increment:** new `AllDifferentCSPPairLoopMachine.lean` implements the
  repeated finite controller. `body` composes answer erasure, the complete
  dispatcher and recomputation of active control. `source_present` ensures
  only the tagged answer chooses repetition; payload bits cannot select it.
  `body_run` embeds the checked body and redirects its halt to collection.
  `iteration_cycle` includes all body steps plus `2s+2t+4` routing/control
  steps for its complete input/output wire lengths. `exit_run` removes the
  false answer and returns every terminal state cell in `2s+2` steps, with
  every scratch stack empty. No semantic iteration count is treated as a
  machine runtime theorem.
- **Verification:** direct module check and full `lake build` pass (3212
  jobs). Five new headline audits use only `propext`, `Classical.choice` and
  `Quot.sound`. Comment/string-aware source scan and `git diff --check` pass.
  Root import, README and both status locations synchronized; full corollary
  remains **Partial**.
- **Failures/blockers:** none in the controller check. Total repeated runtime
  and actual-input composition are being checked as a separate increment;
  that draft is excluded from this commit.
- **Next:** use `run_active_iff`, the decreasing remaining grid budget and
  cubic reached-wire bound to charge all cycles and the final exit, then
  construct the entry control bit from the actual compiler input. Edge
  projection/negative-row composition, positive rows, full objective assembly
  and final prime composition remain afterward.
- **Run time:** 2026-10-06 18:21 UTC (7 October AEDT; rounded to minute).

## 2026-10-07 — complete polynomial-time pair enumeration

- **Starting commit:** `c90610e5639771637d8d27980f2575e581bed483`, first
  controller increment pushed with local/tracking/live ref parity. The only
  uncommitted work is this run's next increments.
- **Increment:** new `AllDifferentCSPPairLoop.lean` checks the entire repeated
  driver. Its `inputFinEncoding` decodes and checks the exact canonical seed
  and active answer, with one extra cell over the retained sections.
  `run_eq_result` identifies the terminal counters, retained data and ordered
  edge list. `flagged_length_le` bounds every complete reached state.
  `run_bounded` inducts on the remaining grid budget, calls the actual finite
  controller, and charges every body/transfer cycle and the final false exit.
- **Runtime / actual input:** `outputsInTime` and `computableInPolyTime` give
  `(s^2+1)*(P(B)+4B+4)`, with `B=12(s+1)^3+1` and actual checked entry length
  `s`; `P` is the complete body polynomial. `entryComputableInPolyTime`
  constructs zero endpoints, empty edges and active control internally.
  `pairEnumerationComputableInPolyTime` includes that entry work.
  `runtimeCompilerPairEnumerationComputableInPolyTime` composes from the
  actual Boolean compiler input to terminal `(n,0)`, all ranked sections and
  exactly the deduplicated semantic primal graph. No budget, predicate bit or
  reached-state invariant is assumed from a caller; the displayed loop bound
  is not substituted for the complete composed machine's polynomial.
- **Verification:** direct module check and full `lake build` pass (3213
  jobs); nine new headline audits use only standard axioms. Source scan and
  diff checks pass. Root import, README, both status locations and pair-path
  source comments synchronized. Full corollary remains **Partial**.
- **Diagnostics / resolutions:** naive equality synthesis for the nested
  `PairTest.Output` failed, even after unfolding aliases. A minimal trace
  identified the exact reason: instance-result size `160 >= 128`, not a
  missing equality decision. Caching the smaller section `DecidableEq`
  instance locally lets standard executable equality synthesize, without
  classical decision or a raised global limit. Encoding round-trip uses the
  actual `outputFinEncoding.decode_encode` field, not a nonexistent
  `FinEncoding.decode_encode` constant. Explicitly typing the final monotone
  runtime target prevents metavariable inference from retaining the smaller
  source bound. Failed diagnostic axiom reports are excluded from evidence.
  No unresolved Lean error remains.
- **Next:** project the terminal counters away and compose the existing
  negative-row machine, retaining ranked sections. That separate draft has
  passed its direct check but is excluded until its own full build/commit.
  Positive rows must match the semantic sorted, deduplicated per-variable
  domains; compute the exact `edges.length + 1` pinning weight before emitting
  them. Positive rows, full objective assembly and prime composition remain.
- **Ending:** complete repeated scan verified; commit/push with three-ref parity checked afterward. Full build reports 537 standard-only axiom lists and 20 axiom-free declarations.
- **Run time:** 2026-10-06 18:41:34 UTC (7 October AEDT).

## 2026-10-07 — exact negative rows from the actual compiler input

- **Starting commit:** `6ee7501b436fe1b5abed94d2fdaf27cf8099b814`, complete
  pair-enumeration increment pushed with local/tracking/live ref parity.
- **Increment:** new `AllDifferentCSPPairFinalization.lean`.
  `PairFinalizationMachine.outputsInTime` and
  `pairFinalizationComputableInPolyTime` project away only the scan endpoints
  in `2s+2` steps, preserve the complete ranked sections and edge stream in
  order, and clear scratch stacks. `runtimeCompilerGraphSectionsComputableInPolyTime`
  composes the full graph construction and that projection from the actual
  Boolean compiler input.
  `runtimeCompilerNegativeSectionsComputableInPolyTime` then reuses the pinned
  generic pair-right adapter and existing negative-row emitter, preserving all
  ranked sections while turning the constructed edges into negative rows.
  It does not require a supplied edge list, control bit or semantic invariant.
- **Correspondence / size:** `GraphSections.negative_encode` identifies the
  exact paired output with retained ranked data plus the semantic compiler's
  ordered `unequalRows`, including every row tag, count and binary endpoint.
  `negative_length_le_cubic` bounds the complete paired output by
  `10(s+1)^3` in the retained-section input length `s`, not merely a row count.
  This is a raw negative section; positive rows, complete objective headers,
  final framing and prime composition remain separate.
- **Verification:** isolated projection and complete-module Lean checks pass;
  full `lake build` passes (3214 jobs). Six new headline audits use only
  `propext`, `Classical.choice` and `Quot.sound`. All 84 Lean/config sources
  pass the comment/string-aware prohibited-code scan; diff checks pass.
  Root import, README and both status locations synchronized; the full
  corollary stays **Partial**.
- **Diagnostics / resolutions:** an output-alphabet alias through
  `retainedFinEncoding.Γ` prevented synthesis of `HAppend` for the projected
  list; the transparent `Sum PairQueriesMachine.Bounded (Option Bool)` alias
  makes the same checked alphabet explicit. A minimal `nlinarith` experiment
  could not prove `s ≤ (s+1)^3`; the proof now uses `Nat.le_pow` and linear
  arithmetic. A temporary module cache used for checking during the full
  rebuild initially shadowed other modules in the same namespace; supplying
  its sibling object links fixed the isolated check. The final full build
  uses the normal project cache. Failed diagnostic audits are excluded.
  No unresolved Lean error remains.
- **Preservation:** sibling remains clean at
  `b450a5afce5eaabfe0297a1612677c1cc8e386b8`; pinned dependency unchanged.
  Active thesis remains at `f1107f5` with its original twelve dirty files and
  binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Ending / best next step:** checked graph and negative-row construction now
  compose from actual compiler input, preserving the ranked sections. Count
  the checked edge rows to construct `edges.length + 1`, using
  `NegativeRows.pinningWeight_eq_edgeCount`, and build positive-row emission
  against the semantic sorted, deduplicated per-variable domains. Repeated
  stored occurrences must not become duplicate positive rows. Then assemble
  the full objective with the existing selected-prime machine and framing.
  Commit/push and final clean-tree/three-ref parity are verified afterward and
  recorded in automation memory.
- **Full audit:** 543 standard-only axiom lists and 20 axiom-free declarations; new module warning-free.
- **Run time:** 2026-10-06 18:43:40 UTC (7 October AEDT).

## 2026-10-08 — exact edge counting from actual compiler input

- **Starting commit:** `bc3392b601d3a13e21ec137522b01bbe1f63579f`, clean
  `main`. Fetch confirmed no upstream advance, with ahead/behind 0/0.
  Read instructions, status, relevant README/Lean modules, recent automation
  log/memory, and the active thesis corollary and proof (lines 530–537).
- **Read-only foundation review:** sibling is clean at
  `62c73ce7079465944cca5456762f14963a6558e6`; its latest serialized repeated
  membership loader is a future membership primitive, not a graph counter or
  sorting API. Reused the pinned `ad20a2e` pair-right and sequential composition
  APIs, plus the existing checked local row counter. No sibling/dependency
  changes. Active thesis remains at `f1107f5`, with twelve dirty files and
  binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Increment:** new `AllDifferentCSPEdgeCount.lean`. `EdgeCount.outputsInTime`
  uses the existing binary-countdown row machine on exact two-endpoint rows,
  retaining every endpoint and producing one unary mark per edge in
  `20(s+1)^2` steps for actual edge-stream bit/delimiter length `s`.
  `encode_retain_length_le` bounds the whole output by `2s` cells.
  `runtimeCompilerCountedGraphSectionsComputableInPolyTime` includes actual
  Boolean-input graph construction and preserves every ranked section.
  `CountedGraphSections.count_eq` identifies the generated count plus one
  with the semantic pinning weight. Empty edges and repeated-scope examples
  are kernel checked; the counting pass itself preserves supplied duplicates,
  while the composed graph constructor already deduplicates edges.
- **Verification:** direct module check and full `lake build` pass (3215
  jobs). Six new headline audits use only `propext`, `Classical.choice` and
  `Quot.sound`. Comment/string-aware prohibited-code scan and `git diff --check`
  pass. README, both status locations, root import and previous negative-row
  correspondence comment synchronized; full corollary remains **Partial**.
- **Failures/blockers:** none in this increment. A binary-weight follow-on
  passed its separate direct Lean check but is excluded from this commit.
  The correspondence-comment edit rebuilt the downstream dependency chain;
  temporary isolated checks did not replace the required full build.
- **Ending / next step:** commit/push exact counting with three-ref parity,
  then construct the binary `edgeCount + 1` field and retain it through
  negative-row emission. Positive-row sorting/deduplication, final objective
  headers/framing and selected-prime composition remain open. The follow-on
  will reuse the checked binary-header counter and pair adapters.
- **Run time:** 2026-10-07 18:31:02 UTC (8 October AEDT).

## 2026-10-08 — binary pinning weight and weighted negative sections

- **Starting commit:** `926699844b6ec1eaabf2c9d2bdc18ad6133de6ee`, exact
  edge-count increment pushed with local/tracking/live main parity. The only
  uncommitted work was this run's binary-weight follow-on.
- **Increment:** new `AllDifferentCSPPinningWeight.lean`. The finite
  preparation machine preserves all edge cells, retags unary count marks for
  the existing binary-header counter, appends one mark, restores wire order,
  and clears scratch stacks in `2s+2` steps. The existing checked pair-right
  adapter and binary-header machine implement
  `pinningWeightBinaryComputableInPolyTime`, including every binary carry.
  `pinningWeightComputableInPolyTime` first runs the row counter, so the caller
  supplies neither an edge count nor a weight. The output is a checked raw
  reversed binary field with its delimiter, ready for later assembly.
- **Actual input / correspondence:**
  `runtimeCompilerWeightedNegativeSectionsComputableInPolyTime` composes from
  actual Boolean compiler input through graph construction, edge counting,
  binary weight construction and negative-row emission. All ranked sections
  are retained. `WeightedGraphSections.encode_eq` proves exact correspondence
  with semantic ordered `unequalRows` and `pinningWeight`; no semantic
  invariant is supplied externally. The complete composed polynomial includes
  graph construction and all inter-machine transfers, beyond the local
  preparation bound.
- **Size / edge cases:** `PinningWeight.binary_length_le` charges every graph
  bit, weight bit and delimiter within `2s+2` cells of the edge input length.
  `WeightedGraphSections.encode_length_le_cubic` bounds the whole retained
  section/negative-row/weight output by `11(s+1)^3+2` in retained-section wire
  length. Kernel examples cover empty graphs (weight one), repeated and
  overlapping scopes, repeated values, empty domains, and the carry from
  three edges to binary weight four. These total syntax examples do not assert
  the semantic theorem's nonempty-domain premise for empty-domain instances.
- **Verification:** corrected standalone module check and full `lake build`
  pass (3216 jobs). Nine new headline audits use only `propext`,
  `Classical.choice`, `Quot.sound`; the full build reports 558 standard-only
  lists and 20 axiom-free declarations. All 86 Lean/config sources pass the
  comment/string-aware prohibited-code scan, and `git diff --check` passes.
  New module warning-free. Root import, README and both status locations
  synchronized. `cor:all-different-csp` remains **Partial**.
- **Diagnostics:** the first direct check left only the size-equation goal
  `a + (b + 1) = a + b + 1`; adding `Nat.add_assoc` closes it. Failed axiom
  reports are excluded from verification evidence. For the cubic bound,
  `Nat.pow_le_pow_left` followed by `Nat.pow_le_pow_right` supplies the small
  square-to-cube inequality. The temporary isolated-cache runner initially
  searched `/tmp`, while macOS `tempfile` used its per-user temporary directory;
  resolving it with `tempfile.gettempdir()` fixed the runner. Final full build
  used the normal cache. No unresolved Lean error remains.
- **Preservation:** sibling remains clean at `62c73ce`; no dependency edits.
  The active thesis's twelve dirty files and binary-diff SHA-256 remain
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Ending / best next step:** commit/push weighted negative sections with
  three-ref parity checked afterward. Next construct positive rows in exactly
  `ExplicitSystem.pinningRows` order: increasing variable, then increasing
  distinct relabelled value. `DomainSymbols.relabeled_domain` supplies the
  exact per-variable set correspondence and
  `CountedRelabelledSections.domains_ofRuntimeSystem` supplies the retained
  occurrence correspondence. Emitting every stored occurrence would duplicate
  positive rows; prove normalization before emission. Complete objective
  headers/row assembly, final framing, and selected-prime composition remain.
- **Run time:** 2026-10-07 18:33:38 UTC (8 October AEDT).


## 2026-10-09 — ordered distinct positive-row enumeration

- **Starting commit:** `44aa76683d7544208d815c5ba16f17b2dc234e22`, clean
  `main`; fetch confirmed local/tracking/live refs agree, with no advance.
  Read instructions, status, relevant README and Lean sources, recent log and
  automation memory, and the active thesis corollary/proof.
- **Sibling and preservation:** reviewed `lean-np-hardness` read-only at
  `67a9332`. Its new canonical repeated-membership output includes backup
  cleanup and a serialized-bit bound, but supplies no ranked pair membership
  or positive-row scan. Existing pinned pair/composition APIs remain reused;
  no dependency changes. Active thesis remains at `f1107f5`; twelve dirty
  files and binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`
  are preserved.
- **Increment:** `AllDifferentCSPPositiveEnumeration.lean` defines a
  rectangular variable/rank scan, bounded by stored occurrence count rather
  than original symbol magnitude. `retained_mem` and `values_eq_sorted_domain`
  identify its membership and increasing order with the semantic domains.
  `rows_eq_pinningRows` proves exact ordered positive rows, including the
  existing computed edge count plus one as weight. Repetitions are removed
  without a sorting pass; empty domains preserve later indices.
- **Bounds:** `enumerate_nodup` and `enumerate_length_le` prove no duplicate
  pairs and no increase in row count; `enumerate_eq_filter` relates the
  executable scan to its explicit candidate grid, and
  `candidates_length_le_wire_quadratic` bounds the grid by `s(s+1)` in full
  retained-section encoded length. This is not a finite-machine runtime proof
  for the positive scan. The corollary remains **Partial**.
- **Verification:** direct Lean check and full `lake build` pass (3217 jobs).
  Seven new headline axiom audits use only `propext`, `Classical.choice`, and
  `Quot.sound`. Comment/string-aware source scan and `git diff --check` pass;
  new module has no warnings. Kernel examples include repeated and unsorted
  symbols, shared ranks, intervening/trailing empty domains, repeated scopes,
  no occurrences, and zero variables. Root import, README and both theorem
  status locations are synchronized.
- **Diagnostics:** this pin lacks `List.Subset.length_le`,
  `List.Nodup.length_le_of_subset`, and `List.flatMap_congr_left`; use finset
  cardinality monotonicity and `List.flatMap_congr`. An offset lower-bound
  lemma excludes later occurrences from the current empty/initial row.
  The grid/filter identity needs `Function.comp_def` after `List.filter_map`;
  the initial full build exposed that omitted unfolding. Corrected build
  passes; failed axiom diagnostics are excluded from validation evidence.
- **Ending / next step:** commit/push this complete specification and
  correspondence increment, then finish the separately developed local positive
  row emitter. Its finite block check has passed but it is not included here.
  The next whole-machine task is membership testing over retained ranked pairs,
  rectangular iteration with the proved occurrence-count bound, and shared
  binary-weight staging. Full objective assembly/framing and prime composition
  remain afterward.
- **Run time:** 2026-10-08 18:27:00 UTC (9 October AEDT).


## 2026-10-09 — finite positive-row emitter and checked complete section

- **Starting commit:** `a8e0eb8529c28c2fdbf7b4a67f1ad36f88b33e1a`, the
  enumeration increment pushed with local/tracking/live main parity. Only
  this run's positive-emitter follow-on was untracked.
- **Finite machine:** `AllDifferentCSPPositiveBlock.lean` adds checked
  three-field input and `[4,0,index,rank,weight]` output encodings.
  `positiveBlock_outputsInTime` and `positiveBlockComputableInPolyTime` prove
  a concrete three-stack finite machine copies all arbitrary binary fields,
  emits the exact constant header, restores source order and clears work
  stacks in `2s+2` steps. `outputEncode_eq_row` identifies its output with the
  existing counted residual-row wire; exactly five cells are added. This is
  a domain-specific emitter, not a new generic machine foundation.
- **Complete raw target:** `AllDifferentCSPPositiveRows.lean` concatenates
  those blocks and supplies a round-tripping `FinEncoding` for the whole
  positive list. The decoder rejects negative tags and wrong arities.
  `rows_ofRuntimeSystem` and `outputEncode_ofRuntimeSystem` identify the
  construction from actual weighted ranked sections with the semantic
  compiler's exact ordered pinning rows, including the internally computed
  weight. `outputEncode_length_le_wire_quadratic` charges the entire section
  within `11(s+1)^2` in complete weighted-section wire length, for every value
  of that input type. Every index, rank and weight bit is included.
- **Boundary:** this is a genuine machine runtime theorem for one block, plus
  complete list encoding, correspondence and output-size theorems. Repeated
  positive membership selection, shared-weight copying and emission still
  lack their composed finite machine. No runtime is inferred from the size
  or candidate-count bounds. The full corollary remains **Partial**.
- **Verification:** direct block check, targeted block build (3114 jobs), and
  final full `lake build` (3219 jobs) pass. The nine new headline audits use
  only `propext`, `Classical.choice`, `Quot.sound`; final build reports 574
  standard-only axiom lists plus 20 axiom-free declarations. All 89 project
  Lean/config sources pass `python3 /tmp/csp_verify_sources.py`, which removes
  comments/strings before scanning prohibited tokens and also rejects native
  decision/compiler-trust bypasses. `git diff --check` passes; all three new
  modules are warning-free. Kernel examples exercise malformed count/tag/arity,
  complete section round trips, binary weight four, empty output/domains,
  repeated values/scopes and shared ranks. Empty-domain examples concern total
  syntax and do not assert the semantic nonempty-domain premise.
- **Diagnostics:** `stacks` is a reserved parser token in this import context;
  renamed the helper `stackContents`. The first dependent direct check ran
  before the block `.olean` existed; building that prerequisite resolved it.
  Bare function arguments do not unfold under `simp`; use
  `List.flatMap_congr` and simplify each block explicitly. Broad `simp` on
  `mapM` fused the mapped decoder and hid the induction hypothesis; targeted
  `simp only` preserves it. After decoder round-trip rewriting, apply
  `parseRows` directly so the `Option` bind reduces definitionally. Failed
  diagnostics are not counted as audit evidence. No Lean error remains.
- **Preservation / ending:** sibling is still clean at
  `67a9332095a3bd938fa71ac708a63d6cc911ff30`; active thesis still has the same
  twelve dirty files and binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
  No dependency edits. Root imports, README and both status locations are
  synchronized. Commit/push this verified increment and check three-ref parity.
- **Best next step:** reuse the existing counted-row machine to retain a
  unary occurrence tally; implement exact membership of `(index,rank)` in
  retained ranked records, then a rectangular finite driver over variables
  and ranks through that tally. Stage the shared binary weight for each
  accepted pair and invoke the checked block emitter. Reuse the existing
  pair adapters and finite-call/loop patterns, charging all transfers and
  cleanup. Complete objective headers, row assembly/framing and selected-prime
  composition remain afterward.
- **Run time:** 2026-10-08 18:34:16 UTC (9 October AEDT).


## 2026-10-10 — compute the positive scan occurrence bound

- **Starting commit:** `8f9a6d309cab790f0b0e7efe84d8fb78decaa1f6`, clean
  and synchronized after fetch. Read instructions, theorem status, relevant
  README/Lean sources, previous automation entries and the active thesis
  corollary/proof. Active thesis remains at `f1107f5` with twelve user-modified
  files, binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Read-only sibling review:** `lean-np-hardness` is clean at `5f74efd`.
  `CanonicalQueryMembership.computableInPolyTime` now packages repeated natural
  membership from `FramedNatListQueries.finEncoding`. It does not directly
  consume our tagged `(variable,rank)` occurrences. Reused the pinned counted
  row machine and generic pair/composition APIs; no sibling or dependency edits.
- **Increment:** added `AllDifferentCSPOccurrenceCount.lean`.
  `OccurrenceCount.occurrenceWire_eq_rows` identifies the exact occurrence wire
  with counted tagged rows; `outputsInTime` and `computableInPolyTime` reuse
  the existing finite traversal in `20(s+1)^2` steps, retaining every bit and
  counting repeated entries separately. Scratch stacks are empty at halt.
  `runtimeCompilerCountedPositiveSectionsComputableInPolyTime` composes from
  actual Boolean compiler input through weight/negative-row construction,
  preserving unary variable count, scopes, negative rows and binary weight.
- **Correspondence/bounds:** `CountedPositiveSections.count_eq` proves the
  tally is exactly `domainEntryCount`. `positiveRows_eq` preserves exact ordered
  semantic positive rows; the whole retained output at most doubles input
  size. `gridSize_le_wire_quadratic` bounds the rectangular candidate count
  by `s(s+1)` for every encoded intermediate value. This candidate bound is
  not the positive scan's runtime. The full corollary remains **Partial**.
- **Verification:** direct module check and full `lake build` pass (3220 jobs).
  Eight new headline audits use only standard axioms; final full build has
  582 standard-only axiom lists and 20 axiom-free reports. Final module
  build is warning-free. `git diff --check` and comment/string-aware source
  scan pass. Kernel examples cover empty domains and repeated/shared values.
  Root import, README and both theorem-status locations are synchronized.
- **Diagnostics:** a tagged-pair wire's length is not definitionally the sum
  of component lengths; replace `rfl` with the checked pair-encoding length
  simplification. Removed unused simp arguments. Earlier failed diagnostics
  are excluded from the accepted axiom evidence; no Lean error remains.
- **Ending / next step:** commit and push this verified increment, then check
  local/tracking/live ref parity. A separate untracked weight-staging machine
  is under validation and is excluded from this commit. Next implement exact
  pair membership and rectangular traversal, preserving the common weight
  across accepted rows; final objective/framing/prime composition remains.
- **Run time:** 2026-10-10 00:06:55 UTC.


## 2026-10-11 — stage and retain each positive row's common weight

- **Starting commit:** `5dbe730489a5df8a2346abd988443c3fe32fbb04`, on
  `main`, matching fetched `origin/main`. The prior run left only the untracked
  `AllDifferentCSPPositiveWeight.lean` draft; resumed it within this task.
  Read instructions, status, relevant README/Lean sources, automation memory
  and log, and active thesis corollary/proof. Thesis remains at `f1107f5`
  with twelve user-modified files and binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Read-only sibling review:** clean `lean-np-hardness` at `a2e19f3`;
  repeated natural-membership and reusable-certificate APIs do not directly
  consume our tagged variable/rank records. Reused the pinned pair-left,
  composition and runtime-monotonicity APIs. No sibling/dependency edits.
- **Increment:** repaired and integrated `AllDifferentCSPPositiveWeight.lean`.
  `positiveWeightPrepare_outputsInTime` copies/restores the binary weight,
  stages both endpoint delimiters, and clears scratch stacks in `3s+5` steps.
  `positiveRowWithWeightComputableInPolyTime` composes the checked local emitter
  while retaining the original weight. `PositiveWeight.row_encode` identifies
  the exact counted pinning row; `output_length_le` gives `2s+7` for the full
  row/weight output; `positiveRowWithWeight_steps_le` bounds every bounded
  candidate's complete call using the retained positive-section wire length.
- **Verification:** direct module check, full `lake build` (3221 jobs), source
  prohibited-declaration/bypass scan and `git diff --check` pass. Seven new
  audits use only `propext`, `Classical.choice`, `Quot.sound`. The final new
  module is warning-free. Root import, README and both theorem-status locations
  are synchronized; the corollary remains **Partial**.
- **Diagnostics:** the inherited draft's nested `seq` calls disagreed only in
  output-list append association; normalize `List.append_assoc` before composing.
  The final conversion creates both structural and arithmetic goals; solve
  arithmetic first or simplify the structural goal. Unconditional `simp` or
  a subsequent tactic after a closed goal caused diagnostic-only failures.
  Earlier error/sorryAx output is excluded from accepted audit evidence.
- **Ending / next step:** commit and push this verified weight increment;
  verify local/tracking/live ref parity. The new untracked membership-extraction
  module is still being checked and is excluded. Next retain the candidate
  while extracting one complete ordered occurrence, then implement exact pair
  comparison and repeated traversal. Objective/framing/prime composition remains.
- **Run time:** 2026-10-10 18:15:55 UTC.


## 2026-10-11 — exact membership contract and retained occurrence extraction

- **Starting commit:** `94476e17cfce2a1ef99bf4089610530cb1bb17a6`, pushed
  with local/tracking/live main parity. Continued the same run's read-only
  sibling/thesis review; no dependency or external repository writes.
- **Increment:** added `AllDifferentCSPPositiveMembership.lean`.
  `PositiveMembership.contains_cons` requires both query fields to match one
  occurrence, and `enumerate_eq_filter` connects this exact predicate to the
  existing ordered positive enumeration. `input_length_le_sections` charges
  both canonical binary query words and the entire retained occurrence stream
  to the original positive-section encoding.
- **Finite-machine reuse:** checked nonempty-stream and ordered-record codecs
  identify the existing occurrence wire with counted rows `[0,index,rank]`.
  `PositiveOccurrenceHead.computableInPolyTime` reuses the already-checked
  counted-row extractor and count-removal machine, unchanged. The generic
  pair-right adapter yields `positiveMembershipExtractionComputableInPolyTime`,
  preserving both candidate fields and every remaining occurrence.
  `output_length_balance` removes exactly three count cells;
  `remaining_length_balance` charges both removed binary fields plus six
  header/delimiter cells and implies strict progress even for zero fields.
  `contains_step` gives the exact OR recurrence for the future controller.
- **Evidence boundary:** this is polynomial-time extraction, not yet a
  polynomial-time pair-membership decision or repeated positive scan. The
  corollary remains **Partial**; root imports, README and both theorem-status
  locations record the precise boundary.
- **Verification:** full `lake build` succeeds (3222 jobs), all 92 project
  Lean/config files pass the comment/string-aware prohibited-declaration and
  bypass scan, and `git diff --check` passes. Eleven new headline audits pass;
  the full build reports 600 standard-only axiom lists and 20 axiom-free
  declarations. Both new modules are warning-free. Kernel examples distinguish
  same-record matches from cross-record false positives, repeated occurrences,
  empty input and zero fields; codec examples reject wrong tags and arities.
- **Diagnostics:** pointwise `contains` simplification is needed beneath the
  filter function (`congr 1; funext query`); add `Nat.add_assoc` for tagged-pair
  lengths. `encodeNat 0` and `encodeNat 3` do not reduce by `rfl` through
  `Num.ofNat'`; use `Num.ofNat'_zero`, `_bit`, and `_one` before simplification.
  These exact constants close the size balances. Diagnostic failures are not
  counted as audit evidence, and no Lean error remains.
- **Preservation / ending:** sibling remains clean at `a2e19f3`; thesis retains
  its twelve dirty files and unchanged binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
  Commit and push this complete extraction increment and check three-ref parity.
- **Best next step:** route the extracted ordered fields into two equality
  calls, combine the answers with AND, and then implement the OR traversal
  over occurrence records. Reuse the upstream query-preserving equality kernel
  and existing finite-call/loop patterns. The candidate grid must visit each
  variable/rank pair once, preserve the shared weight, and call the now-checked
  row-with-weight emitter only on hits. Full objective/row framing and prime
  composition remain afterward.
- **Run time:** 2026-10-10 18:18:20 UTC.

## 2026-10-12 — exact ordered-pair comparison from the extracted record

- **Starting commit:** `ffa076d1e8a8e2679ff2babbddd85db423417f00`, clean
  `main`, matching fetched `origin/main`; no fast-forward was needed. Read
  instructions, theorem status, relevant README/Lean sources, automation memory
  and log, and the active thesis corollary/proof. Thesis remains at `f1107f5`
  with the same twelve user edits and binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
- **Read-only sibling review:** clean `lean-np-hardness` at `c443dcd`.
  Inspected the reusable certificate/repeated natural-membership interfaces
  and query-preserving binary equality kernel. The newer packed-literal loader
  does not consume our ordered occurrence wire; reused the already-pinned
  equality, pair adapters and composition APIs. No sibling/dependency edits.
- **Increment:** added `AllDifferentCSPPositiveRouting.lean` and
  `AllDifferentCSPPositiveComparison.lean`. The existing finite scope router
  duplicates the candidate and retains the exact tail in `3s+3` steps.
  A finite four-stack parser builds two distinct singleton membership queries
  from `[0,index,rank]` in another `3s+3` steps, removing exactly the zero-tag
  delimiter. The existing membership machine calls upstream preserving binary
  equality once per singleton. `positivePairMatchComputableInPolyTime` composes
  both calls and the checked Boolean AND, including transfers and cleanup.
  `PositivePairQuery.equal_eq_true` proves exact ordered-pair equality.
- **Verification:** direct comparison check and full `lake build` pass
  (3224 jobs). Twelve new headline axiom audits use only `propext`,
  `Classical.choice` and `Quot.sound`. New modules are warning-free. Kernel
  examples cover zero coordinates, swapped fields, unequal ranks and million-
  valued fields. Prohibited-declaration/bypass scan and `git diff --check`
  pass. README, root imports and both status locations are synchronized;
  `cor:all-different-csp` remains **Partial**.
- **Diagnostics:** `matches` is reserved Lean syntax, so the predicate is
  named `equal`. A local `phase` definition shadowed the state component in
  case analysis; unfold it and split `currentPhase` instead. The scan proof
  needs explicit reversal of zero/singleton `Option.toList`; field-prefix
  routing also needs the empty-suffix specialization and flatMap normalization.
  All diagnostics are resolved; failed-run axiom output is excluded.
- **Ending / next:** commit and push this verified comparison increment and
  verify local/tracking/live parity. The untracked test/iteration modules are
  subsequent work and excluded. Next compose extraction, routing and comparison
  with OR accumulation to consume exactly one occurrence. The repeated
  dispatcher, positive grid/emission and final objective/prime assembly remain.
- **Run time:** 2026-10-11 18:23 UTC (12 October AEDT).

## 2026-10-12 — complete one-occurrence test and membership iteration

- **Starting commit:** `ac6158bcc76856fcfda164a16e4d6c6419795fba`, pushed
  with HEAD/tracking/live main parity. Continued the same read-only sibling and
  active-thesis review; no external repository or dependency edits.
- **Increment:** added `AllDifferentCSPPositiveTest.lean` and
  `AllDifferentCSPPositiveIteration.lean`. `positiveTestComputableInPolyTime`
  composes counted-record extraction, candidate routing and exact pair
  comparison from the original contiguous nonempty occurrence stream. It
  returns one Boolean plus the unchanged candidate and exact tail.
- **Accumulation:** `positiveAccumulator_outputsInTime` reuses the existing
  finite OR machine on the identical wire alphabet in `2s+3` steps.
  `positiveIterationComputableInPolyTime` composes the entire iteration with
  the old answer retained through testing. `output_length_balance` charges
  precisely the two removed head words and six structural cells. Every
  iteration strictly shrinks, including a zero/zero head.
- **Semantics:** `PositiveIteration.contains_invariant` preserves accumulated
  answer OR remaining membership. `finish_false_eq_contains` verifies the
  executable recurrence, including empty and repeated records and rejection
  of cross-record false positives. This is not yet the repeated finite
  dispatcher or its runtime theorem; the corollary remains **Partial**.
- **Verification:** targeted test build, direct iteration check and final
  full `lake build` pass (3226 jobs). Sixteen new audits pass (one axiom-free;
  the others standard-only); the final build reports 627 standard-only axiom
  lists and 21 axiom-free declarations. All four new modules are warning-free.
  The comment/string-aware scan covers all 96 project Lean/config sources,
  with no prohibited declarations or proof bypasses; `git diff --check` passes.
  README, both status locations and root imports are synchronized.
- **Diagnostics:** `omega` initially treated the abbreviated test input
  encoding and extraction encoding as different length atoms; explicitly
  unfold `PositiveTest.inputFinEncoding` before arithmetic. Removed unused
  simp arguments from the accumulator's encoding-reuse proofs. No errors
  remain; earlier diagnostic axiom output is not accepted evidence.
- **Preservation / ending:** sibling remains clean at `c443dcd`; the thesis
  retains its twelve dirty files and unchanged binary-diff SHA-256
  `b6318d9412925b69a2affddec98bd9c09d0dabd6b2924882dab0cd2408c582ac`.
  Commit and push this complete increment, then verify local/tracking/live
  main equality and a clean working tree.
- **Best next step:** instantiate a finite repeated membership controller
  using the checked scope-loop call/return pattern. `nonempty_encode` already
  identifies each nonempty loop state with the complete iteration input;
  `output_length_lt` gives a uniform original-bit-length bound on all calls.
  Detect occurrence cells, return to the scan after each call, clear query
  fields at exit and construct the initial false accumulator. Then implement
  the bounded variable/rank grid, weight-retaining positive emission and final
  objective/framing/selected-prime composition.
- **Run time:** 2026-10-11 18:26 UTC (12 October AEDT).


## 2026-10-12 — daily automation handover from udara to raksasa

- **Synchronization:** safely fast-forwarded the clean local `main` from
  `ffa076d1e8a8e2679ff2babbddd85db423417f00` to udara's clean, fully pushed
  `aa6c2d77a0d2c3fcf8b899ab0515d43e0ac5a616`. Udara had no uncommitted or
  unpushed work and no executing run of this automation.
- **Automation:** migrated `daily-all-different-csp-formalization`
  ("Daily all-different CSP formalization") to the local Codex project at
  `/home/gregb/devel/phd-thesis-lean`. Preserved the full prompt, daily
  05:15 Australia/Sydney schedule, `gpt-6-astra` model, `xhigh` reasoning,
  local execution, and default notification behavior; changed only the
  prompt's host-specific project and read-only sibling paths.
- **Continuity:** copied the complete automation `memory.md` from udara,
  verifying its original SHA-256 as
  `9c15886124be037667e1de02f6b76082518f88fdc5063a64468a2d19ee2878e1`,
  then appended a local handover note. Cloned the read-only review sibling
  `/home/gregb/devel/lean-np-hardness` at
  `1acf1d301fa8afc493d5bd5c2c97f8e428990d1a`, matching udara's current
  sibling checkout. The thesis project's pinned dependency remains
  `ad20a2e92ec5eb85379ac31df255671416f83b3d`; no dependency versions changed.
- **Verification:** restored the pinned package cache and ran a successful
  full `lake build` locally (3226 jobs) with Lean `4.27.0-rc1`. Verified the
  local automation's configuration and scheduler database agree on the
  prompt, project, active status, and next scheduled date (13 October).
  Activated it locally before pausing udara's copy. Backed up udara's
  original configuration and scheduler row, then verified its configuration
  and database both report `PAUSED` with no next run. Existing run history
  remains on udara.
- **Boundary / next:** this is an operational handover, with no new
  mathematical claim. `cor:all-different-csp` remains **Partial**. Resume the
  finite repeated membership controller from the preceding research entry;
  the complete one-occurrence iteration and its strict wire shrinkage are
  already checked.

## 2026-10-13 — repeated finite positive-membership traversal

- **Starting commit:** `46ca14975b6b286e5f4e0500fb1aa39df8114153`, clean
  `main`, matching fetched `origin/main`; no fast-forward was needed. Read
  instructions, status, relevant README/Lean sources, automation log/memory,
  and the active thesis corollary/proof. The active local thesis is now
  `ca5ce9aa141bd02f5db17f5372e8961edb65d2da`, with no tracked diff and two
  pre-existing untracked paths (`proofs/.lake/`, `things-to-read.txt`).
- **Read-only sibling review:** local and live remote `lean-np-hardness` both
  remain `1acf1d301fa8afc493d5bd5c2c97f8e428990d1a`, clean. Reviewed the
  certificate membership loop, finite machine control/runtime, encoding and
  composition APIs. The certificate loop requires a different preloaded wire;
  reused the pinned `ad20a2e` composition/runtime APIs and our existing CSP
  controller. No sibling, thesis or dependency edits.
- **Increment:** factored the existing scope controller into
  `AllDifferentCSPRecordLoopMachine.lean`. Its statement lifting and transition
  program are unchanged apart from the explicit body parameter. Scope and
  positive loops now share scan, load, component execution, return, and cleanup
  proofs. `AllDifferentCSPScopeLoopMachine.lean` retains the existing scope
  execution interface and downstream polynomial results.
- **New checked declarations:** `PositiveLoopMachine.iteration_cycle` and
  `exit_run` instantiate this controller for ordered occurrence tests.
  `PositiveLoop.run_bounded`, `outputsInTime`, and
  `positiveLoopComputableInPolyTime` prove complete repeated execution with
  bound `(s+1)*(P(s)+4s+4)` for original state length `s` and checked body
  polynomial `P`. `positiveLoop_contains_outputsInTime` returns exact ordered
  pair membership from an initially false accumulated answer, including empty
  streams, repeated occurrences and zero fields. All body transfers and final
  query/scratch cleanup are included.
- **Verification:** targeted loop build and full `lake build` pass. All twelve
  new headline axiom audits use only `propext`, `Classical.choice`, `Quot.sound`.
  The new/refactored modules are warning-free. The comment/string-aware scan
  passes all 99 project Lean/config sources; `git diff --check` passes. Root
  imports, README and both status locations are synchronized; the corollary
  remains **Partial**.
- **Resolved diagnostics:** generalized `fill_run` with an empty scratch list
  needs an explicit `body` argument. Applied definitions are not valid simp
  lemmas; retain bare definition names in simp lists. After controller
  specialization the input already unfolds to the nonempty output encoding,
  so rewriting `nonempty_encode` backwards is unnecessary. All are resolved;
  failed-check axiom output was discarded.
- **Ending / next:** commit and push this verified traversal increment, then
  reuse the exact false-bit initializer and compose membership from the
  original serialized query. The bounded variable/rank grid, retained-weight
  positive-row emission and final objective/framing/prime assembly remain.
- **Run time:** 2026-10-12 18:29 UTC (13 October AEDT).

## 2026-10-13 — initialized serialized positive-membership decision

- **Starting commit:** `28a6698ef0e064d52d4a61e0c936d78427b9a6a2`, verified
  pushed with equal local HEAD, tracking branch and live remote main. Continued
  the same reviewed thesis/sibling context without external repository edits.
- **Increment:** added `AllDifferentCSPPositiveInitialization.lean`.
  `positiveInitialization_outputsInTime` reuses the existing scope initializer
  on the identical tagged alphabet, constructing the false accumulator in at
  most `2s+2` steps and adding exactly one encoded cell.
  `positiveMembershipComputableInPolyTime` composes initialization and complete
  repeated occurrence testing from the original serialized candidate/list.
  The caller supplies neither an answer bit nor extracted/split records.
- **Correspondence and call bound:** `PositiveInitialization.result_ofRuntimeSystem`
  proves that acceptance on the actual counted positive sections is exactly
  membership in the queried variable's canonical relabelled domain.
  `positiveMembership_steps_le` bounds all bounded candidate calls by one
  polynomial evaluated at the complete retained positive-section wire length.
  Query construction and retention for the next grid point remain separate.
- **Verification:** targeted module build and final full `lake build` pass
  (3230 jobs). All nine new headline audits use only `propext`,
  `Classical.choice`, `Quot.sound`; the final build has 647 standard-only axiom
  reports and 21 axiom-free reports. The new module is warning-free. Kernel
  examples cover empty input, zero/zero records, repetitions, swapped fields,
  large binary fields and rejection of cross-record false positives.
  Comment/string-aware prohibited/bypass scan passes all 100 project Lean/config
  sources; `git diff --check` passes. README, both status locations and root
  imports are synchronized. No failed approach or unresolved Lean diagnostic
  occurred in this increment.
- **Preservation:** sibling remains clean at `1acf1d3`; the thesis retains
  its two pre-existing untracked paths and no tracked diff. No dependency
  changes. `cor:all-different-csp` remains **Partial**.
- **Ending / best next step:** commit and push this initialized decision and
  verify three-ref parity. Implement a positive-query constructor that copies
  `(index, rank)` and the occurrence stream while retaining the complete
  `CountedPositiveSections` state. Compose this checked membership decision
  and the weight-retaining row emitter inside a finite rectangular scan over
  `index < variableCount`, `rank ≤ occurrenceCount`. Preserve one visit per
  candidate and emit only on hits; then assemble/frame the whole objective
  and selected-prime header. Existing `PairQueries`, `PairGateMachine`, binary
  counter and pair-adapter APIs are useful starting points.
- **Run time:** 2026-10-12 18:31 UTC (13 October AEDT).

## 2026-10-14 — positive candidate query construction with complete retention

- **Starting commit:** `01435824df1aec08855e3341a85b804525e1e6f5`, clean
  `main`, equal to fetched `origin/main`; no fast-forward was needed. Read
  instructions, status, relevant README and Lean sources, recent automation
  log/memory and the active thesis corollary/proof. Active thesis remains at
  `ca5ce9a`, with no tracked diff and the two existing untracked paths
  `proofs/.lake/` and `things-to-read.txt`; preserved.
- **Read-only sibling review:** local `lean-np-hardness` is still clean at
  `1acf1d3`; live remote main has advanced to
  `6f67a37303cb5e03083c908ce4ee616f43c38c96`. Reviewed its checked pair encoding,
  pair-left adapter and machine-composition runtime APIs locally; they already
  provide the needed composition. Did not fetch into or edit the sibling, and
  the project dependency remains pinned at `ad20a2e`.
- **Increment:** added `AllDifferentCSPPositiveCandidateQueries.lean`.
  `positiveCandidateQueries_outputsInTime` and
  `positiveCandidateQueriesComputableInPolyTime` construct the exact binary
  candidate/count-prefixed occurrence query and retain the complete input.
  Both unary bounds, scopes, negative rows, binary weight and accumulated
  positive rows survive unchanged. The four-stack finite machine costs at
  most `3s+3` in full state length; output adds exactly one query copy and is
  bounded by `2s`. All scratch stacks are empty at halt.
- **Verification:** targeted build and full `lake build` pass (3231 jobs).
  Seven new audits pass, one axiom-free and six using only `propext`,
  `Classical.choice`, `Quot.sound`; the new module is warning-free. The
  comment/string-aware scan passes all 101 Lean/config sources; diff check
  passes. Root imports, README and both status locations are synchronized;
  `cor:all-different-csp` remains **Partial**.
- **Resolved diagnostics:** `PositiveQueries.Output`, `prepare` and the
  corresponding machine names already exist in the coordinate-comparison
  module. Renamed the new interface to `PositiveCandidateQueries`; no old
  declaration was modified. `variables` is reserved syntax, so use
  `variableCount` in case patterns. The query-length simplifier closes the
  goal directly; removed an unnecessary following `omega`. All diagnostics
  resolved; failed-run axiom reports are excluded from evidence.
- **Ending / next:** commit and push this checked increment and verify local,
  tracking and live-ref agreement. Next compose query construction with the
  already checked complete membership machine through the generic pair-left
  adapter, preserving all state and proving exact domain acceptance and a
  uniform polynomial bound for future bounded-grid calls.
- **Run time:** 2026-10-13 18:24 UTC (14 October AEDT).

## 2026-10-14 — complete positive candidate test with retained state

- **Starting commit:** `a9ef713d41b7e6b26d55bd3eb7f3848c76637ba2`, confirmed
  pushed with equal HEAD, tracking branch and live remote main. Continued the
  same reviewed thesis/sibling context without external repository changes.
- **Increment:** added `AllDifferentCSPPositiveCandidateTest.lean`.
  `positiveCandidateTestComputableInPolyTime` composes the exact query
  constructor with complete serialized membership through the pinned generic
  pair-left adapter. It returns `(acceptance, original state)`, adding exactly
  one answer cell and retaining candidates, both bounds, scopes, negative
  rows, common weight and accumulated positive rows. Query copying, false
  initialization, all occurrence comparisons, transfers and cleanup are
  included in the genuine finite-machine polynomial witness.
- **Correspondence and bounds:** `accept_ofRuntimeSystem` proves acceptance
  exactly when the queried rank belongs to this variable's canonical
  relabelled domain, without a candidate-bound hypothesis. `filter_eq_enumerate`
  recovers the existing ordered positive enumeration. `rows_length_le` charges
  all three binary fields and eight structural cells per stored row.
  `state_length_le_cubic` gives `16(s+1)^3` in complete immutable-section wire
  length for closed candidate bounds and at most a grid of bounded rows with
  the shared weight. `positiveCandidateTest_bounded_steps_le` gives one
  original-section polynomial bound for complete tests under those invariants.
  Proving their preservation in a repeated finite scan remains outstanding.
- **Verification:** direct module check and final full `lake build` pass
  (3232 jobs). All ten new audits use only `propext`, `Classical.choice`,
  `Quot.sound`; both new modules are warning-free. Kernel examples cover
  empty input, zero coordinates, repeated occurrences, a retained positive
  row, swapped fields, million-valued binary fields and cross-record false
  positives. Comment/string-aware scan passes all 102 project Lean/config
  sources; `git diff --check` passes. Root imports, README and both status
  locations are synchronized; the corollary remains **Partial**.
- **Resolved diagnostics:** the filter correspondence requires explicit
  enumeration arguments so Lean can infer the lambda's retained section.
  For the binary-weight length bound, `dsimp` expands pair encodings beyond
  the named length lemma; use `simp only` on encoding definitions and the
  pair-length/weight-length equations instead. Both errors resolved; failed
  diagnostic audit output was discarded.
- **Preservation / ending:** sibling remains clean at `1acf1d3`; active thesis
  retains its two existing untracked paths and no tracked diff. No dependency
  changes. Commit and push this verified increment, then verify three-ref
  agreement and a clean worktree. The automation memory records the resulting
  final commit and successful push.
- **Best next step:** conditionally append the exact counted pinning row on
  this computed acceptance bit, using the retained binary weight and existing
  `positiveRowWithWeightComputableInPolyTime`/`PositiveBlock` emitter. Preserve
  the complete `PositiveCandidateQueries.Input`, then implement rectangular
  counter advance (`index < variableCount`, `rank ≤ occurrenceCount`), seed,
  finite gate/loop and reached-state invariants. Existing pair-scan gates and
  counters are checked patterns, but the positive scan has unequal dimensions
  and inclusive rank bound. Whole objective framing and selected-prime
  composition remain afterward; do not redo completed membership proofs.
- **Run time:** 2026-10-13 18:27 UTC (14 October AEDT).

## 2026-10-14 — parallel Claude campaign: taxonomy-chapter propositions

- **Context:** Greg asked for a broad parallel formalisation push over the
  active thesis while the nightly Codex loop continues on
  `cor:all-different-csp`. Fast-forwarded local `main` to `ccf4695` first.
  Coordinator integrates each agent module after review: root imports,
  README, THEOREM_STATUS, this log, full `lake build`, hygiene scan, commit.
- **Increment:** added `PhdThesisLean/ResidualMedoid.lean`
  (`prop:chapter-residual-medoid`, `cor:chapter-monotone-update`) and
  `PhdThesisLean/StrictRefinement.lean` (`prop:strict-refinement`) from the
  e-commerce taxonomy chapter. The residual medoid is proved in multiset,
  indexed-family and finset forms; the monotone update is proved for the
  additive binary-tag model over arbitrary finite row/tag types with the exact
  decomposition `loss_update_eq`. Strict refinement is proved in valuation and
  norm forms with nonzero tails.
- **Verification:** both modules pass `lake env lean` warning-free; axiom
  audits report only `propext`, `Classical.choice`, `Quot.sound`. A new
  "Supporting-statement formalisations" table in `THEOREM_STATUS.md` records
  non-catalogue results as they land.
- **Same campaign, second batch:** added
  `PhdThesisLean/PolynomialResidualHardness.lean`
  (`cor:sudoku-polynomial-dyadic-hardness`, now **Partial** with the full
  semantic reduction, snapping, degree bounds and row count checked at every
  prime and specialised to `p = 2`; NP-hardness transfer external) and
  `PhdThesisLean/NestedEasyHardEasy.lean` (`thm:nested-easy-hard-easy`, now
  **Partial**: multiset nesting, Stage 1 unique optimum, Stage 2 loss formula
  and cardinality, Stage 3 grid characterisation and closed-form optimum for
  every `L ≥ 1`; the Stage 2 hardness clause awaits the Max-Cut module). Both
  modules pass `lake env lean` warning-free with standard-only axiom audits.
- **Same campaign, third batch:** added `PhdThesisLean/FixedPrimeMaxCut.lean`
  (`lem:local-boolean-snapping`, `thm:fixed-prime-hardness`,
  `lem:intercept-pinning`, `cor:affine-hardness`; the two headline rows move
  from Pending to **Partial** with the complete reduction, snapping, both
  semantic directions, pinning gadget and `{0,1}` row families of `5|E|+2n`
  and `10|E|+4n+1` rows checked for every prime; complexity transfer external),
  `PhdThesisLean/NestedEasyHardEasyHardness.lean` (coordinator-written link:
  the Stage 2 loss of the nested family is `maxCutLoss`, so its minimisers are
  exactly the maximum cuts), `PhdThesisLean/PolynomialCorollary.lean`
  (`poly-corollary`, `poly-approxy`, `cor:residual-simple-roots`,
  `cor:residual-rational-roots`, `thm:widespread-equioptimal`; the last makes
  the implicit hypotheses `1 ≤ n` and `c ≠ 0` explicit) and
  `PhdThesisLean/ClauseErasure.lean` (`prop:3sat-hole-filling` with an
  explicit `4Δ < α` domination hypothesis for the "trivial problem" clause, and
  the approximate-negation lemma). All pass `lake env lean` warning-free with
  standard-only axiom audits.
- **Same campaign, fourth batch:** added
  `PhdThesisLean/EquidistributedSumRefinesMax.lean`
  (`thm:equidistributed-sum-refines-max`, now **Complete**; the Lean proof is
  purely finite — a counting lemma for nonzero affine functions on `𝔽_p^d` and
  an average over `p` intercept shifts — replacing the thesis's compactness and
  Haar-measure steps, and the no-exact-fit hypothesis turns out to be unused)
  and `PhdThesisLean/SparseJunta.lean` (the sparse-junta corollary of the
  medoid representation theorem, with the valuation and divisibility forms of
  non-expansiveness proved equivalent). Both warning-free, standard axioms.
- **In progress:** `SudokuSpecialCase.lean`, `SudokuDiagnostics.lean` and
  `LargePrime.lean` are being written by further agents and will be reviewed,
  wired in and committed in subsequent batches.
- **Same campaign, fifth batch:** added `PhdThesisLean/SudokuSpecialCase.lean`
  (`cor:sudoku-special-case` and `cor:sudoku-differences`, now **Complete**:
  the 81-cell deduplicated peer graph, the degree-20 bound by kernel `decide`
  over the `81 × 81` peer relation, the unit-separated digit domains for
  `p > 9`, the exact unfolding of the minimal objective, and the instantiation
  of `all_different_correctness`; in a valid completion every unit contains
  every digit once) and `PhdThesisLean/SudokuDiagnostics.lean`
  (`prop:sudoku-locator-fingerprint` over any finite field, as a counting bound
  `#{τ | Λ'(τ) = Λ_x(τ)} ≤ D` with the probability form, and
  `prop:sudoku-robust-decoding` with Mathlib's `hammingDist`). Both
  warning-free with standard-only axiom audits.
- **Same campaign, sixth batch:** added `PhdThesisLean/LargePrime.lean`
  (`lem:large-prime-unit-residuals`, `lem:large-prime-stability`). The module
  first proves a rank-general independent-contact refinement
  (`rank_refinement`, no non-degeneracy hypothesis, via `affineRank` and
  rational interpolants of maximal independent sets), builds the thesis's
  prime-independent finite family `candidateFamily` with `|ℋ| ≤ C(k, d+1)`,
  gives the explicit bound `primeBound`, and proves unit residuals, attainment
  in the family, and stability of optimality across all large primes.
  Warning-free, standard-only axiom audits.
- **Same campaign, seventh batch:** added `PhdThesisLean/MaxObjective.lean`
  (`thm:max-polytime`, Pending → **Partial**): the minimum defining `ρ_max`
  is attained for arbitrary `p`-adic data (proper space + closed
  finite-dimensional range), an optimal coefficient vector may be chosen in
  `ℚ^n` (density of `ℚ^n` in the open sublevel set when `ρ_max > 0`, and a
  dual-functional base-change argument `exists_rat_solution_of_padic_solution`
  when `ρ_max = 0`), the sup norm is `GL_m(ℤ)`-invariant, denominator clearing
  preserves minimisers, and the summed objective is shown not invariant by a
  `2×2` example. Polynomial time and the Smith-normal-form algorithm remain
  external. Warning-free, standard-only axiom audits.
- **Same campaign, eighth batch:** added
  `PhdThesisLean/RegularisedCandidates.lean` (`lem:reg-finite-candidates`,
  via a weighted norm-monotone homogeneous contact toolkit that ports the
  Chapter 2 perturbation argument to nonnegative weights and arbitrary
  per-point losses, folding the slope penalty into a seventh row),
  `PhdThesisLean/RowSwapLocality.lean` (`lem:row-swap-locality`, the exact
  integer identity for the change of the duplicated unit-scope objective, with
  the sharper single-box case), `PhdThesisLean/PowersOfTwoLandscape.lean`
  (`lem:pow2-landscape`, including the orders of 2 modulo the six sweep primes
  by kernel `decide`, the `p > 255` case, and the `p = 7` inversion example
  with exact values) and `PhdThesisLean/PrefixConsensus.lean`
  (`prop:medoid-prefix-consensus` from the Athanasius chapter, with the series
  proved convergent and the capped rational-prediction remark). All pass
  `lake env lean` warning-free with standard-only axiom audits.
- **Same campaign, ninth batch:** added `PhdThesisLean/PublishedMaxCut.lean`
  (published `thm:main` at `p = 2` with uniform `M = m + 1`, and its lemmas
  `lem:toobig`, `lem:binary`, `lem:magnitude`, `lem:rounding`, the value
  formula `L(s) = Mn + m − cutsize(s)`, a Boolean optimum, the Max-Cut
  recovery and the `K`-decision form; `homogeneousLoss_publishedRows` ties the
  objective to the explicit `{0,1}` instance with `m + 2Mn` rows). Bonus:
  every global minimiser is Boolean. NP-hardness transfer external as before.
  With this the "still lacking" list in `THEOREM_STATUS.md` is empty.
- **Same campaign, tenth batch:** added `PhdThesisLean/CNFNormalisation.lean`.
  Arbitrary 3-CNF syntax (`GeneralCNF`: clauses of length `≤ 3` with repeated
  literals, complementary literals and empty clauses allowed) is normalised
  computably into the distinct-variable three-literal convention with three
  fresh variables and at most eight clauses per source clause
  (`normalise_satisfiable_iff`, `normalise_cellSize_le`). This transfers
  `satisfiable_iff_minimum_value` and the fixed-prime reduction to general
  input (`general_satisfiable_iff_minimum_value`,
  `general_compileFixedPrime_correct`, a `392 · size²` cell reduction), so
  `thm:3sat-clausewise` is now **Complete** without qualification. Warning-free,
  standard-only axiom audits (one declaration is even `Classical.choice`-free).

## 2026-10-15 — conditional positive emission with complete state retention

- **Starting state:** clean `main` at `ccf4695da6b7cfc603b2188bff901d9cfffbb2be`.
  Fetch found ten upstream commits; safely fast-forwarded to
  `c78a239` (the parallel thesis campaign) before editing. Read instructions,
  current status/correspondence, recent log and automation memory, active CSP
  sources and the active thesis corollary/proof. Baseline full build passed.
- **Read-only context:** active thesis remains at `ca5ce9a`, with its existing
  untracked `proofs/.lake/` and `things-to-read.txt` preserved. Sibling
  `lean-np-hardness` remains clean at `1acf1d3`. Reviewed its checked pair
  encoding, pair-left polynomial adapter and machine-composition runtime APIs;
  kept this project's checked dependency pin `ad20a2e`. No sibling edits.
- **Increment:** added `AllDifferentCSPPositiveCandidateEmit.lean`.
  `positiveCandidateEmit_outputsInTime` and
  `positiveCandidateEmitComputableInPolyTime` implement exact conditional
  positive-row appending in `6s+7` finite-machine steps for the complete
  tested-state wire length. The seven-stack machine copies both coordinates,
  restores the reversed binary weight into row order and emits the existing
  `[4,0,index,rank,weight]` format only on acceptance. All original fields and
  earlier rows survive in order; all scratch stacks are empty at halt.
  `output_length` charges precisely the additional row and `output_length_le`
  bounds the full result by `2s+8`, including every weight bit and delimiter.
- **Verification:** direct module check and full `lake build` pass (7951 jobs).
  Five new headline audits pass: one axiom-free and four using only `propext`,
  `Classical.choice`, `Quot.sound`. The new module is warning-free. Kernel
  examples cover rejection with zero fields and accepted appending with a
  million-valued weight and an existing row. The comment/string-aware scan
  passes all 123 project Lean/config files; `git diff --check` passes.
  README, both status locations and root imports are synchronized; the full
  corollary remains **Partial**.
- **Resolved diagnostics:** `section` is reserved Lean syntax; changed the
  case-pattern variable to `sections`. Removed two unused simp arguments.
  The initial shell command required `python3` rather than unavailable
  `python`. No unresolved Lean error; failed-check audit output was discarded.
- **Ending / next:** commit and push this verified emitter, then compose it
  with the complete candidate test using the pinned generic sequential API.
  Prove exact relabelled-domain emission and preservation of bounded-row
  invariants before constructing rectangular counter advance and its finite
  loop. Objective framing and selected-prime composition still follow.
- **Run time:** 2026-10-14 18:22 UTC (15 October AEDT).

## 2026-10-15 — complete positive candidate filtering and preserved row bounds

- **Starting commit:** `8910e433916d61faeb5aacde38a8c8b9ef77fe87`, pushed
  with matching HEAD, tracking branch and live remote main. Continued the
  reviewed thesis/sibling context without external repository changes.
- **Increment:** added `AllDifferentCSPPositiveCandidateFilter.lean`.
  `positiveCandidateFilterComputableInPolyTime` composes the complete
  serialized membership test with conditional emission through the pinned
  generic sequential-machine API. The resulting call retains the candidate
  and all immutable sections and appends exactly one shared-weight pinning
  row on acceptance. Query copying, initialization, every occurrence test,
  weight/coordinate copying, transfers and cleanup are included.
- **Semantics and bounds:** `rows_ofRuntimeSystem` identifies emission exactly
  with membership in this variable's canonical relabelled domain. `rows_eq`
  and `rows_length` show that repeated occurrences do not multiply emitted
  rows. `rows_bounded`, `rows_capacity` and `rows_nodup` preserve coordinate
  bounds, the shared weight, available grid capacity and uniqueness under
  explicit hypotheses. `state_length_le_cubic` preserves the `16(s+1)^3`
  encoded-state bound after emission when a grid slot remains.
  `positiveCandidateFilter_bounded_steps_le` charges every bounded complete
  call against one polynomial in the original immutable-section wire length.
  These are one-call results; a future scan must establish capacity and
  freshness for every reached state.
- **Verification:** direct module check and final full `lake build` pass
  (7952 jobs). All ten new headline audits use only standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`, often fewer). Final full build
  has 866 standard-only reports and 23 axiom-free reports; neither new module
  has warnings. Kernel examples cover duplicate occurrences, cross-record
  false positives with an existing row, zero coordinates/weight, and
  million-valued rank and weight. Comment/string-aware prohibited/bypass
  scan passes all 124 project Lean/config files; `git diff --check` passes.
  README, both status locations and root imports are synchronized. The full
  corollary remains **Partial**.
- **Resolved diagnostic:** simplifying the cross-list clause of
  `List.nodup_append` destructures the product-valued row and does not infer
  freshness directly. Proved the clause explicitly by rewriting the singleton
  membership and equality, then applying `fresh`. No unresolved diagnostic;
  failed-check audit output was discarded.
- **Preservation / ending:** sibling remains clean at `1acf1d3`; active thesis
  retains only its two original untracked paths. No dependency changes.
  Commit and push this verified composition and verify three-ref agreement;
  the automation memory records the final hash and successful push.
- **Best next step:** implement rectangular candidate advance and its reached
  state invariant, using ordinal `index * (occurrenceCount + 1) + rank`.
  Active candidates satisfy `index < variableCount`, `rank ≤ occurrenceCount`;
  continue the inner scan when `rank < occurrenceCount`, otherwise increment
  index and reset rank. The existing `PairCounters`, `PairControl`,
  `PairAdvance` and `PairLoopMachine` provide checked patterns, but their
  square bounds and retained alphabet are specialized and must be adapted
  honestly. Establish capacity/freshness, seed the scan, add its finite gate
  and loop, then assemble/frame the objective and selected prime. Do not
  reprove completed candidate membership, conditional emission or composition.
- **Run time:** 2026-10-14 18:24 UTC (15 October AEDT).

## 2026-10-15 — checked NP-hardness of fixed-prime p-adic regression (Claude)

- **Context:** Greg asked Claude to bump `lean-np-hardness` and start the
  NP-hardness transfers with fixed-prime Max-Cut. Bumped the pin from
  `ad20a2e` to `7b4b997` (Cook–Levin, NP-completeness of SAT, exact 3-SAT and
  Max-Cut); the full build passed unchanged (`8dff7e2`).
- **Increment:** `PadicRegressionLanguage.lean` (the thesis decision problem
  as an `EncodedLanguage`), `FixedPrimeMaxCutReduction.lean` (semantic
  reduction from the library's `MaxCutLang`, every prime),
  `FixedPrimeMaxCutJob.lean` (per-symbol interpreter chunks, exact rendering
  `render_job`, register bounds `prefixLE_job`) and
  `FixedPrimeMaxCutMachine.lean` (exact run `fmcR_exits`, `cost_le` within
  `10⁶(n+1)²`, `reduction`, `encodedUnaryRegression_NPHard`,
  `encodedRegression_NPHard`).
- **Design note:** the job interpreter has four registers and per-symbol
  chunks cannot distinguish the final threshold clause `[K]` from an edge
  clause. Resetting `win` to a fresh vertex index at each clause end makes the
  threshold clause emit a pendant edge `(z, K)`, which raises the maximum cut
  by exactly one; `base` then holds `K + 2`, and two post-interpretation
  loops emit `K + 2` constant rows and the bound `3|E| + 4`.
- **Status:** `thm:fixed-prime-hardness` and the published `thm:main` are now
  **Complete**. Headline catalogue: 24 complete, 6 partial.
- **Verification:** each module passes `lake env lean` warning-free; the two
  hardness theorems depend only on `propext`, `Classical.choice`, `Quot.sound`;
  full `lake build` passes.
- **Follow-up (same day):** the reduction now emits `r + 1` zero rows (five
  per edge block, one per constant row, one final). They cost nothing
  homogeneously and pin the intercept affinely, so `maxCut_iff_affine` and
  `encodedUnaryAffineRegression_NPHard` / `encodedAffineRegression_NPHard`
  complete `cor:affine-hardness` with the same machine. Headline catalogue:
  25 complete, 5 partial.
- **Follow-up (same day):** `cor:signed-nphard` is now **Complete**:
  `SignedRegressionLang` (signed rows with marker literals),
  `SignedThreeSatReduction.signed_iff` (every prime `p > 3`, exact width three,
  per-occurrence forcing, bound `2m`) and `SignedThreeSatMachine` (two-pass
  job: forward pass streams clause rows and copies the input to `xkeep`; the
  reversed copy lets each literal's marks precede its sign, so one register
  suffices for the forcing pairs). `satReduction` composes with the library's
  chain reduction; `signed_nphard_five` is the thesis's `p = 5` form.
  Headline catalogue: 26 complete, 4 partial.
- **Follow-up (same day):** `TwoPassMachine` now takes the prefix, first-pass
  chunks, separator and second-pass chunks as parameters (register bounds
  `20n + 40`, job length `60n + 15`). `cor:sudoku-polynomial-dyadic-hardness`
  is **Complete**: `PolyRegressionLangML` over `ℤ_p` with products of affine
  factors restricted to multilinear degree three; `poly_iff` uses one
  occurrence coordinate per literal (the library's exact 3-SAT repeats
  variables within clauses), affine linking residuals, distinct-coordinate
  clause products and per-occurrence forcing, bound `9m`;
  `PolynomialResidualMachine` streams it and `dyadic_poly_nphard` is the `ℤ_2`
  form. Headline catalogue: 27 complete, 3 partial.
- **Follow-up (same day):** `thm:nested-easy-hard-easy` is **Complete**:
  `NestedStage2Reduction` (correctness for every prime and the literal
  identification of the produced rows with the multiset `A'_G` of a loopless
  graph via double counting) and `NestedStage2Machine` (two-pass machine whose
  second pass uses a flag on the reversed input so the bound needs no
  subtraction; register bounds proved with a flag-aware invariant). Composed
  with the library's chain and gadget reductions (`gadgetEdges_loopless`).
  Headline catalogue: 28 complete, 2 partial.
- **Follow-up (same day):** `MaxObjectiveSmith` proves the closed-form step of
  `thm:max-polytime` for any Smith decomposition (optimiser, `ρ_max` over the
  zero rows of `S`, and the rational-data formula with `|D|_p⁻¹`). The row
  stays **Partial**: only computing the Smith decomposition and its
  polynomial running time are external.
- **Best next step:** a polynomial-time Smith/Hermite normal form over `ℤ`
  with bit-size bounds would close `thm:max-polytime`; it is a substantial
  standalone project (better placed in `lean-np-hardness` or upstream).
  `cor:all-different-csp` remains with the nightly loop.

## 2026-10-16 — upgrade to Lean and mathlib v4.35.0 (Claude)

- **Starting commit:** `8d72d9e`
- **Goal:** follow `lean-np-hardness` off the `v4.27.0-rc1` release candidate.
- **Checked increment:** toolchain and mathlib pinned to `v4.35.0`;
  `lean-np-hardness` pinned to `21e6eb4`. mathlib's encodings lost their bundled
  alphabet, so files now open `LeanNPHardness (FinEncoding …
  TM2ComputableInPolyTime …)` and hide the deprecated `Computability`/`Turing`
  names. `backward.isDefEq.respectTransparency := false` is set in the
  lakefile, as in the library. Encoding `abbrev` aliases are tagged `@[simp]`
  so that `simp` unfolds them. Proof repairs are mechanical (`simpa … using!`,
  `flip` in iterate simp sets, `convert` side goals, renamed mathlib lemmas such
  as `Finset.prod_le_one₀`, `BinaryTree` Catalan lemmas, compiler
  `noncomputable` marks).
- **Successful checks:** `lake build` (9,268 jobs) and
  `lake build DiscreteMetricRegression`; no `sorry` in source and no `sorryAx`
  in the build output.
- **Ending state:** the theorem catalogue is unchanged; only proof scripts and
  imports moved.

## 2026-10-16 — rectangular positive traversal and reached-state invariants

- **Starting state:** clean local `main` at `96aaab54bf063420434b3bc0fa9b79d22fbee57d`.
  Fetched origin and safely fast-forwarded ten commits to
  `57f0e9fe0d7dd79aa3b278a4f074ca9a1d4d6376`, including the upstream Lean/mathlib
  4.35.0 upgrade and dependency pin `21e6eb4`. Read AGENTS, status, relevant
  README/Lean modules, prior log/memory and the active thesis corollary/proof.
  The thesis remains `ca5ce9a`, with its two pre-existing untracked paths
  preserved. Sibling `lean-np-hardness` remains read-only and clean at
  `1acf1d3`; live upstream is `21e6eb4`, matching this project's new pin.
  Reviewed bundled `FinEncoding` compatibility, binary successor, pair-left,
  pair-right/exchange and sequential polynomial machine APIs. The compatibility
  wrapper is definitionally mathlib's current `TM2ComputableInPolyTime`.
- **Increment:** new `AllDifferentCSPPositiveAdvance.lean` defines the exact
  rectangular traversal with ordinal `index * (occurrenceCount + 1) + rank`.
  `step_invariant`, `fresh` and `active_capacity` discharge the previously
  external row-bound, common-weight, freshness and capacity hypotheses.
  `run_position`, `run_pair_at`, `run_exhausted` and `run_stable` prove one visit
  per grid cell and canonical exhaustion `(variableCount,0)` after exactly
  `variableCount * (occurrenceCount + 1)` visits. `run_rows_eq`,
  `run_ofRuntimeSystem` and `run_outputEncode_ofRuntimeSystem` identify the
  exact ordered rows and raw payload with the existing semantic compiler;
  `run_nodup` excludes repeated output rows. `run_length_le_cubic` bounds every
  reached state by `16(s+1)^3`, and `run_filter_steps_le` bounds actual complete
  finite test-and-emit calls uniformly in immutable-section wire length.
  This is not yet a repeated finite-machine runtime theorem.
- **Verification:** the new module built warning-free on its first complete
  check; all 17 audits use only standard axioms (freshness is axiom-free).
  Full `lake build` passes after refreshing the dependency graph. The lexical
  scan found no prohibited declarations/unfinished proofs/native bypasses;
  `git diff --check` passes. Kernel examples cover repeated occurrences,
  rectangular bounds, zero variables, zero occurrences, inner continuation
  and the final-rank transition. README, both status locations and root import
  synchronized; the corollary remains Partial.
- **Build environment / diagnostics:** installed the new pinned toolchain and
  fetched the matching mathlib cache with `lake exe cache get`. A direct Lean
  check before dependencies rebuilt correctly rejected an old incompatible
  `.olean`. The first full rebuild compiled all pre-existing modules but its
  root import failed because the new import was added after its dependency
  graph was computed; the targeted module build and fresh full build resolve
  that scheduling artifact. No proof errors in the traversal module.
- **Ending / next:** commit and push this verified traversal; final hashes and
  three-ref parity are recorded in automation memory. A separate counter
  module is in progress and is excluded from this commit. Next verify finite
  inner/outer counter actions, then initialize and implement the finite
  predicates, dispatch and repeated loop. Final objective/framing/selected-prime
  composition still follows. No sibling, thesis or dependency source edits.
- **Run time:** 2026-10-15 18:31 UTC (16 October AEDT).

## 2026-10-16 — finite positive counter branches and uniform call bounds

- **Starting commit:** `323d1e9552449981f83e4db0cfbe78a0fa6938e3`, the verified
  rectangular traversal increment above. Its push succeeded; local HEAD,
  origin/main and live remote main all matched before continuing.
- **Increment:** new `AllDifferentCSPPositiveCounters.lean` implements the
  two binary counter continuations with the checked successor, pair-left,
  pair-right/exchange and sequential-machine APIs. The small single-stack
  `PositiveRankResetMachine.outputsInTime` erases the canonical binary rank
  in its word length plus one steps, including final cleanup. Nested pair
  adapters preserve every other state field. `positiveInnerCounterComputableInPolyTime`
  increments rank; `positiveOuterCounterComputableInPolyTime` resets rank and
  increments index. `inner_length_le` / `outer_length_le` charge at most one
  extra bit for either continuation. `positiveInnerStepComputableInPolyTime`
  and `positiveOuterStepComputableInPolyTime` compose the full membership,
  conditional emission and counter action, including all transfers.
  `PositiveCounters.run_succ_eq` matches the correct branch to the exact next
  reached state; `positiveInnerStep_run_steps_le` and
  `positiveOuterStep_run_steps_le` give uniform original-section polynomial
  bounds for these full calls.
- **Successful checks:** targeted module build warning-free; all 14 new
  headline axiom audits passed with only `propext`, `Classical.choice` and
  `Quot.sound`. Full `lake build` passes (9,270 jobs), with 915 standard-only
  axiom reports and 24 axiom-free reports. Lexical scan of all 139 project
  Lean/config sources excludes nested comments and strings and finds no
  `sorry`, `admit`, project axioms, `unsafe`, `proof_wanted` or native bypass.
  `git diff --check` passes. Kernel examples check binary carry, unequal
  scan dimensions, retained rows, zero weight and a million-valued weight.
  README, both status locations and root import synchronized. Corollary Partial.
- **Resolved diagnostics / useful API details:** `EvalsToInTime` extends
  `EvalsTo`, so construct it with named fields rather than a flattened triple.
  Direct `lake env lean` probes need the project's configured
  `-Dbackward.isDefEq.respectTransparency=false`; otherwise opaque aliases
  prevent `Option.bind`/encoded-output simplification. Add `flip` to the
  one-step simplifier and prove the Unit-stack function equality explicitly.
  `congr 1` already closes the initializer/halt stack equalities here. The
  outer composed function unfolds to `incrementIndex ∘ resetRank`; supplying
  the source/middle/target encodings and both functions explicitly to
  `compositionComputableInPolyTime` resolves premature higher-order inference.
  Removed unused old `encodingNatBool` simp arguments. No unresolved errors;
  audit output from failed probes/builds is not evidence.
- **Ending state / next:** both continuations are genuine polynomial-time
  finite machines, but finite initialization, active (`index < variableCount`)
  and continuation (`rank < occurrenceCount`) tests, conditional dispatch and
  the repeated controller still need to be composed. Reuse `PairControl`,
  `PairGate`, `PairDispatch`, `PairLoopMachine` and `PairInitialization` patterns
  with the new retained alphabet and unequal bounds. `PositiveAdvance` now
  supplies all reached-state, capacity, freshness, progress and exact-output
  facts, so do not reprove them. Then assemble/frame the objective and selected
  prime. Sibling and thesis checkouts remain unchanged. Commit/push this
  increment; automation memory records the final hash and live-ref agreement.
- **Run time:** 2026-10-15 18:33 UTC (16 October AEDT).


## 2026-10-17 — finite positive-scan initialization from compiler input

- **Starting state:** clean `main` at `aea2d80514cf35bb46c687982c3e51316abf898d`;
  fetched origin and confirmed zero divergence. Read AGENTS, prior memory/log,
  status, relevant README/Lean modules and the active all-different thesis proof.
  Active thesis retains its original `proofs/.lake/` and `things-to-read.txt`
  untracked paths. Read-only sibling remains clean at `1acf1d3`; reviewed its
  finite machine composition, pair-left/right/exchange and encoding APIs, plus
  this project's pinned 4.35-compatible versions. No dependency/source edits
  outside this repository.
- **Increment:** `AllDifferentCSPPositiveScanInitialization.lean` constructs
  exactly `PositiveAdvance.seed`: candidate `(0,0)`, complete counted sections,
  and empty positive rows. Its concrete three-stack machine preserves source
  order and clears scratch stacks in `2s+2` steps. `output_length` proves no
  bit growth, and `invariant` reuses the complete reached-state invariant.
  `runtimeCompilerPositiveScanInitializationComputableInPolyTime` composes the
  initializer from the actual Boolean compiler input using the pinned checked
  sequential-machine API. Zero counts, repeated occurrences, empty scopes,
  unequal dimensions and a million-valued binary weight are covered.
- **Verification:** targeted module build and full `lake build` pass (9,271
  jobs); six headline audits use only standard axioms, one is axiom-free.
  New module warning-free after removing an unused old encoding simp argument.
  Comment/string-aware source scan and `git diff --check` pass. README, both
  status locations and root import synchronized; the corollary remains Partial.
- **Ending / next:** commit and push this completed initialization; memory
  records its hash and three-ref agreement. Bound/control modules are in
  progress and excluded from this increment. Next construct the distinct
  variable/occurrence bounds, finite comparisons and repeated dispatch; then
  final objective/framing/prime composition. No unresolved initializer errors.
- **Run time:** 2026-10-16 18:16 UTC (17 October AEDT).


## 2026-10-17 — finite rectangular bound construction and control tests

- **Starting commit:** `927e876fb323c70bbf3d4540358b8eaa6e0392fa` (initialized
  positive scan above). Push succeeded and local HEAD, origin/main and live
  remote main agreed before proceeding.
- **Increment:** `AllDifferentCSPPositiveBound.lean` copies the selected unary
  count from the complete state in `3s+3` steps and reuses the checked binary
  header counter and pair-left API. `positiveBoundComputableInPolyTime` computes
  either the occurrence bound or the variable bound internally; their binary
  copies plus retained state fit in `2s+1` cells. The two counts are independent.
  `AllDifferentCSPPositiveControl.lean` routes the candidate and computed bound
  into canonical binary comparison order in `5s+5` steps.
  `positiveActiveComputableInPolyTime` decides `index < variableCount` and
  `positiveContinuesComputableInPolyTime` decides `rank < occurrenceCount`.
  Both preserve all original state and add one Boolean cell. `advance_eq`
  matches the decisions to the exact rectangular recurrence, `run_active_iff`
  identifies precisely `n(q+1)` active visits, and both `*_iterate_steps_le`
  bounds include count conversion, copies, comparison, transfers and cleanup.
- **Verification:** targeted bound/control build and full `lake build` pass
  (9,273 jobs). All 17 new headline audits use only standard axioms (two
  axiom-free). Final full build has 933 standard-only and
  27 axiom-free reports; all three new modules are warning-free.
  Lexical scan passes all 142 project Lean/config sources; `git diff --check`
  passes. Kernel examples cover zero variables, zero occurrences, unequal
  bounds, last-rank transition, preserved rows and a million-valued rank/weight.
  README, both status locations and root import synchronized; corollary Partial.
- **Resolved diagnostic:** after `cases inner`, the eliminated Bool binder no
  longer exists; writing `seq inner step tail` resolves `inner` to the global
  inner-product function and gives an application type mismatch (expected
  Bool). `seq _ step tail` infers the selected branch from its configurations.
  This fixes the local scan proof; failed-build axiom reports were discarded.
  Removed an unused pre-upgrade encoding simp argument in routing. No unresolved
  proof errors or dependency changes.
- **Ending / next:** commit and push this verified increment; memory records
  its final hash and three-ref agreement. The missing piece is the repeated
  finite dispatcher, followed by final objective/framing/prime composition.
  Reuse or generalize the local `PairGateMachine` controller: its body is fixed
  to `TM2ComputableInPolyTime PairTest.outputFinEncoding
  PairTest.outputFinEncoding f`, with wire `Sum Bool PairQueriesMachine.Input`.
  The positive controller instead needs `PositiveCandidateTest.outputFinEncoding`
  and `Sum Bool PositiveCandidateQueriesMachine.Input`. Then compose the two
  existing complete positive branches, decision erasure, and `PairLoopMachine`
  pattern using the already proved rectangular visit count and cubic state
  bound. Do not redo initialization, counters, bound tests or semantic traversal.
  Thesis and sibling checkouts remain unchanged.
- **Run time:** 2026-10-16 18:19 UTC (17 October AEDT).


## 2026-10-18 — complete finite positive-scan dispatch

- **Starting state:** clean `main` at
  `e00760918f0b4e632af9b08b90f3509fd8b20266`; fetched origin and confirmed
  zero divergence. Read AGENTS, status/correspondence, relevant Lean modules,
  prior memory/log and the active thesis corollary/proof. Baseline build passed.
  Read-only sibling remains clean at `1acf1d3`; reviewed its checked tagged-pair,
  pair-right and sequential composition/runtime APIs, including the pinned
  dependency versions. Thesis remains at `ca5ce9a` with its two original
  untracked paths preserved. No sibling, thesis or dependency edits.
- **Increment:** parameterized `PairGateMachine` by the retained encoding and
  generalized `PairDecisionEraseMachine`/`decisionEraseComputableInPolyTime`.
  Both pair and positive scans share those finite machines; no duplicate
  conditional controller was added. The Boolean eraser takes at most `2s+2`
  steps and preserves every retained cell in order. The gate charges complete
  body execution plus every input/output transfer and clears scratch stacks.
- **New checked declarations:** `PositiveDispatch.selectedComputableInPolyTime`
  chooses exactly one complete membership/emission/counter branch, and
  `PositiveDispatch.computableInPolyTime` implements `PositiveAdvance.advance`,
  computing exhaustion and returning exhausted states unchanged.
  `iterate_steps_le` and `run_step_outputsInTime` reuse the cubic reached-state
  bound to charge complete calls in original counted-section bit length.
  The genericization preserves the existing pair dispatcher and repeated scan.
- **Verification:** targeted checks and full `lake build`; all new/generalized
  headline axiom audits use only standard axioms. Kernel reduction examples
  cover unequal bounds, duplicate occurrences, binary carry, retained rows,
  zero weight, zero variables/occurrences, large weights and exhausted states.
  Comment/string-aware prohibited-token scan and `git diff --check` pass.
  README, both status locations and root imports synchronized; corollary Partial.
- **Resolved diagnostics:** local notation in section-variable types concealed
  encoding dependencies during generalization; use explicit parameterized
  abbreviations instead. `flagEncoding.encode` cannot project from a notation;
  use an applied abbreviation. The generic eraser needs an explicit inhabited
  alphabet witness, and typed compatibility wrappers keep the original encoding
  aliases visible to downstream composition proofs. Nested-state `by decide`
  examples exceeded instance synthesis; direct kernel `rfl` verifies these
  concrete reductions. Failed-build axiom reports were excluded from evidence.
- **Ending / next:** commit and push this complete dispatch, then share the
  finite repeated controller between the scans and prove the rectangular total
  runtime. Final objective/framing/prime assembly still follows. Memory records
  commit identity and remote parity after pushing.
- **Run time:** 2026-10-18 12:01 UTC.


## 2026-10-18 — complete polynomial-time positive-row traversal

- **Starting commit:** `49d208d1007ac40c075be2cd306873b94657b78c`, the verified
  finite-dispatch increment above. Its push succeeded and local HEAD, tracking
  ref and live remote main agreed before this increment. Same read-only thesis
  and sibling context; their original state remains preserved.
- **Increment:** factored the established repeated pair controller into
  `AllDifferentCSPFlaggedLoopMachine.lean`, parameterized by retained encoding
  and checked body. `AllDifferentCSPPairLoopMachine.lean` now specializes the
  shared controller while preserving the pair scan's public execution bounds.
  `AllDifferentCSPPositiveScanLoopMachine.lean` specializes it to the full
  positive dispatcher plus recomputed active bit. `iteration_cycle` charges
  complete body execution, both ordered transfers and cleanup; `exit_run`
  removes the final false bit and preserves every terminal state cell.
- **New checked result:** `PositiveScanLoop.run_bounded` inducts over the
  already-proved rectangular budget `n(q+1)`. For loop-entry bit length `s`,
  `outputsInTime` uses `B=16(s+1)^3+1` and total bound
  `(s(s+1)+1)*(P(B)+4B+4)`, where `P` is the complete body's polynomial.
  `positiveEnumerationComputableInPolyTime` includes seed/active-bit entry;
  `runtimeCompilerPositiveEnumerationComputableInPolyTime` composes all
  preparation from actual Boolean compiler input. No counters, budget,
  membership answers or reached-state invariant are supplied by its caller.
- **Exact correspondence:** `result_ofRuntimeSystem` and
  `result_outputEncode_ofRuntimeSystem` identify precisely the semantic
  compiler's ordered pinning rows and their raw counted payload. `result_rows`
  exposes the intermediate count-consistency premise, discharged internally
  for actual compiler inputs. `result_retained`, `result_exhausted`,
  `result_nodup` and `result_length_le_cubic` establish retained sections,
  canonical terminal counters, uniqueness and complete output-bit bounds.
- **Verification:** full `lake build` passes (9,277 jobs), with 959 standard-only
  axiom reports and 27 axiom-free reports; all 22 new loop audits passed.
  New shared/positive-loop modules are warning-free. Kernel examples cover
  zero variables, zero occurrences with nonzero variable count, duplicate
  occurrences, unequal dimensions, empty domains, and actual compiler input
  with repeated/overlapping scopes and nonconsecutive original symbols.
  The lexical prohibited-token/native-bypass scan passes all 146 project
  Lean/config sources; `git diff --check` passes. README, both status locations,
  root imports and source correspondence notes synchronized. Corollary Partial.
- **Resolved diagnostics:** a mechanical parameterization initially altered a
  field projection, binder and record-field name; these were restored before
  any successful check. Applied definitions are not valid simp-unfold entries;
  use their bare names. Recursive `lift` fixes its section parameters rather
  than accepting them again. Typed cycle/exit wrappers keep the original
  encoding aliases visible to `omega`/`nlinarith`. The exact initialized-state
  decoder additionally needs `PositiveAdvance.seed` in its simplifier.
  All errors resolved; no failed-build axiom output counts as evidence.
- **Ending / next:** commit and push this checked whole-scan increment and
  verify all three refs. The positive traversal is now complete: do not redo
  membership, dispatch, counters or the loop. Next finalize the retained
  terminal state into the combined positive/negative objective rows, construct
  the exact variable/row headers, frame the output, and compose the checked
  prime-selection path with the objective's correctness theorem. Keep
  `cor:all-different-csp` Partial until that end-to-end composition builds.
  Final commit and remote parity are recorded in automation memory.
- **Run time:** 2026-10-18 12:07 UTC.

## 2026-10-19 — assemble the complete residual-row output

- **Starting commit:** clean `main` at
  `ee69060483f715005f3fe5e4a082e4dab6f4a477`. Fetched origin; zero divergence,
  so no checkout update was needed. Read AGENTS, status/correspondence, active
  Lean modules, previous log/memory and the active thesis corollary and proof.
  Baseline full `lake build` passed (9,277 jobs).
- **Read-only context:** sibling `lean-np-hardness` remains clean at `1acf1d3`;
  reviewed its tagged encodings, pair adapters and sequential runtime API,
  together with the project's pinned implementations. Thesis remains at
  `ca5ce9a` with its original two untracked paths preserved. No sibling,
  dependency or thesis edits.
- **Increment:** `AllDifferentCSPObjectiveRows.lean` supplies a checked residual
  row payload decoder and an actual finite routing machine. It consumes the
  completed scan, retains the original unary variable count, places positive
  rows before negative rows, and clears every other stack. Its exact bound is
  `2s+4` steps and its output does not exceed its complete input length.
- **New checked declarations:** `ObjectiveRows.assemble_result` identifies the
  exact variable count and ordered rows with `compileUsingDomainEntryBound`.
  `ObjectiveRowsMachine.outputsInTime`, `objectiveRowsComputableInPolyTime`,
  and `runtimeCompilerObjectiveRowsComputableInPolyTime` include all transfers
  and compose from actual Boolean input. `result_length_le_cubic` retains the
  preceding scan's whole-wire bound. Examples cover empty output with nonzero
  variable count, mixed rows, incorrect row arity and large binary fields.
- **Verification:** direct module check, full `lake build`, all eight headline
  axiom audits (standard axioms only), lexical prohibited-token/native-bypass
  scan of 147 project Lean/config sources, and `git diff --check`. README,
  both status locations and root imports synchronized; corollary stays Partial.
- **Resolved diagnostics:** `mapM` round trips need the `Option` bind reduced
  before induction. Unfold the outer encoding aliases before rewriting payload
  concatenation to avoid mixed alphabet aliases during `HAppend` synthesis.
  Split the three optional routing results before simplifying reversal in the
  scan induction. Failed checks and their audit reports were not evidence.
- **Ending / next:** commit and push this verified row-assembly increment,
  then reuse the existing counted-row traversal, binary-header machine and
  framing bridge for exact objective serialization. Variable/prime header
  attachment and end-to-end semantic composition still remain.
- **Run time:** 2026-10-18 18:24 UTC (19 October AEDT).

## 2026-10-19 — exact objective row counting and Boolean serialization

- **Starting commit:** `33f6128dca23837f28c1ee771fce7e6a65378255`, the verified
  row-assembly increment above. Its push succeeded and local HEAD, origin/main
  and live remote main agreed before this increment. Sibling/thesis states
  were rechecked and remain unchanged.
- **Increment:** `AllDifferentCSPObjectiveEncoding.lean` gives a checked full
  objective payload, checked redundant unary row tally and exact reversed raw
  encoding. It reuses `StructuralRowCountMachine`, the existing binary-header
  machine and the dependency's nested-list framing machine. The only change
  to `AllDifferentCSPBinaryHeader.lean` is `rawOutputsInTime`, a public exact
  interface to its already checked counter/reversal execution proof; no new
  counter or framing implementation was introduced.
- **New checked declarations:** `ObjectiveEncoding.count_outputsInTime` counts
  the header plus every residual row in `20(s+1)^2` steps. `header_outputsInTime`
  constructs the binary outer count and raw output in `8(t+1)^2` steps for
  complete counted-wire length `t`; `framingComputableInPolyTime` frames every
  field in at most three times raw-wire length. `computableInPolyTime` composes
  all three from `payloadFinEncoding` to the exact canonical Boolean
  `RuntimeObjective.finEncoding`. `rowCount_le_payload_length`,
  `counted_length_le`, `raw_encode` and `raw_length_le` prove the exact boundary
  and bounds `t ≤ 2s`, raw length `≤ 2s+1`.
- **Scope:** the input payload already includes variable/prime header fields.
  The outer row count is constructed internally. This completes serialization,
  not construction of the variable/prime header; the full corollary remains
  Partial. README, both status locations and root imports reflect this boundary.
- **Verification:** targeted 3,327-job build, full 9,279-job `lake build`, all eleven new
  serialization audits plus the shared-header audit using only standard axioms,
  lexical prohibited-token/native-bypass scan of all 148 project Lean/config
  sources, and `git diff --check`. Examples check a zero-variable/no-residual
  objective (still one header row), incorrect/matching tallies, malformed
  header arity, mixed residual tags and large binary fields.
- **Resolved diagnostic:** rewriting the counted encoding before its length
  lemma obscured the complete-wire runtime bound. Rewrite `counted_length`
  first, then simplify the wire and raw-output equations. No unresolved Lean
  error; failed-build audit output is excluded from evidence.
- **Ending / next:** commit/push after full verification and check all three
  refs. Construct/attach variable and selected-prime fields to the assembled
  rows, then apply `ObjectiveEncoding.computableInPolyTime` and existing
  `compileUsingDomainEntryBound` correctness/bit-size theorems. The terminal
  positive state retains the original occurrence count (`CountedPositiveSections.count_eq`),
  and `positiveBoundPrepareComputableInPolyTime true` already copies it while
  preserving state, but uses `UnaryBoundEncoding.inputFinEncoding` rather than
  the prime selector's plain unary Boolean encoding. A finite adapter or
  appropriately retained original-input prime path must account for this
  actual interface. Do not redo row traversal, row assembly, tally conversion
  or final framing. Commit identity and final parity go in automation memory.
- **Run time:** 2026-10-18 18:34 UTC (19 October AEDT).

## 2026-10-20 — compute the binary objective header with retained rows

- **Starting commit:** clean `main` at
  `77a93c5683c3a313ea62e303a4651acdab4fdf66`. Fetched origin; zero divergence.
  Read AGENTS, status, relevant README/Lean sources, prior memory/log and the
  active thesis corollary/proof. Baseline full build passed (9,279 jobs).
- **Read-only context:** sibling `lean-np-hardness` remains clean at `1acf1d3`;
  reviewed its pair adapters, exact sequential runtime, unary prime selection
  and encoding APIs, plus the pinned versions. Thesis remains at `ca5ce9a`
  with its original `proofs/.lake/` and `things-to-read.txt` untracked paths.
  No sibling, thesis or dependency edits.
- **Increment:** `AllDifferentCSPUnaryBridge.lean` supplies a finite cell-map
  bridge between plain unary Boolean words and the binary counter's tagged
  unary input. Its exact `2s+2` execution restores order and clears scratch.
  `selectedPrimeBinaryComputableInPolyTime` composes untagging, the existing
  prime selector, retagging and existing binary counting. The same bridge
  converts the plain unary variable count; no arithmetic was reimplemented.
- **New checked declarations:** `ObjectiveHeader.prepare_result` identifies the
  prime, original variable count and complete ordered rows with the semantic
  compiler. `computableInPolyTime` builds both binary fields from the completed
  positive scan, and `runtimeCompilerComputableInPolyTime` starts at the actual
  Boolean compiler input. `output_length_le` bounds the complete tuple by
  `3s+4` in terminal-state encoded length. Prime selection uses the retained
  original occurrence count, including repeated symbols and the zero case.
- **Checks:** full `lake build`, ten new headline axiom audits, lexical
  prohibited-token/native-bypass scan and `git diff --check`. README, both
  status locations and root imports synchronized. The corollary stays Partial:
  the computed binary fields still need attachment to the objective payload.
- **Resolved diagnostics:** use a named tag-removal function to expose the map
  simplification; `using!` unfolds the `FinTM2.step` alias in the exact run;
  normalize `reverse ++ []` before composing runs. Open the explicit-system
  namespace for `selectPrimeAbove` to avoid an unintended implicit parameter.
  `variable` is a reserved Lean keyword, so the local machine is named
  `variableCounter`. Failed-build axiom reports are excluded from evidence.
- **Next:** attach binary fields and rows in source order, invoke the checked
  objective serializer, and compose the existing semantic/bit-size theorems.
- **Run time:** 2026-10-19 18:25 UTC (20 October AEDT).

## 2026-10-20 — complete the all-different CSP corollary

- **Starting commit:** `eb7439b7bffd897be11bad27095ae81b0bdc8156`, the verified
  header-computation increment above. Its push succeeded and local HEAD,
  tracking ref and live remote main agreed before this increment.
- **Increment:** `AllDifferentCSPObjectiveAssembly.lean` restores the two
  computed binary fields, attaches the arity-two header, and preserves every
  residual row in order. `ObjectiveAssemblyMachine.outputsInTime` charges all
  reversals, transfers and cleanup in `3s+4` steps; `payload_length` proves
  exactly three added cells. `runtimeCompilerComputableInPolyTime` composes
  every prior stage and the exact objective serializer from the actual Boolean
  compiler input to the canonical Boolean objective output.
- **Final declaration:** `AllDifferentCSPEncoding.all_different_csp` in
  `AllDifferentCSPCorollary.lean`. It joins the genuine mathlib-compatible
  `TM2ComputableInPolyTime` witness, full output-bit bound `64(s+1)^4`, selected
  prime and dimension, attained minimum, exact embedded minimum-conflict
  minimizers, and exact satisfying minimizers when satisfiable.
  `RuntimeResidualRow.observation_ofResidualRow` preserves the whole affine
  observation under index erasure; `compileUsingDomainEntryBound_loss` proves
  that the emitted objective, interpreted at its emitted prime and dimension,
  is the already-verified semantic objective.
- **Correspondence review:** checked the active thesis's corollary and proof at
  `ca5ce9a`, including its standing nonempty-domain assumption (body.tex lines
  116 and 165). The formal input has explicitly listed natural symbol names,
  nonempty domains, range-checked scope entries, set semantics for repetitions,
  and deduplicated primal-edge conflicts. The Boolean compiler encoding checks
  its unary occurrence header and is bounded by twice the compact input length
  plus one. The full claim now composes under these documented conventions.
- **Verification:** targeted corollary build passed with all thirteen new
  assembly/corollary audits using only `propext`, `Classical.choice`, and
  `Quot.sound`. Final full `lake build` passed (9,283 jobs); the lexical scan
  of all 152 project Lean/config sources and `git diff --check` also passed. Kernel reduction examples
  cover zero variables and repeated symbols/scopes with nonconsecutive symbol
  names, checking the complete prime, dimension, row order and weights.
  README, status, root imports and stale source correspondence notes now mark
  only this corollary Complete. A direct count also corrects the inherited
  catalogue total: 24 labelled rows, of which 23 are Complete and one Partial
  (the old 30-statement total was stale). No other theorem was pursued.
- **Resolved diagnostics:** explicit raw binary segments avoid a mixed-alphabet
  `HAppend` synthesis failure; reverse-map is `List.map_reverse`. A kernel
  equality supplies the concrete arity-two bits, and `omega` finishes the
  length arithmetic. Scoped `Fact` instances bridge the definitionally equal
  emitted and semantic prime projections; explicit target types prevent
  recursive instance inference. Direct `rfl` and `decide` examples stopped at the
  dependent semantic row expression; rewriting with `prepare_result` and
  `assemble_ofRuntimeSystem` exposes the executable finite scan, after which
  kernel `decide` proves both complete expected outputs. Failed-build audits
  are excluded from evidence.
- **Ending / next:** the completed corollary is verified and ready for this
  increment's commit/push; final three-ref parity goes in memory. There is no remaining implementation
  target for this automation: review `all_different_csp` and its stated input
  conventions. Do not broaden automatically into another theorem. Final build
  outcome, commit identity, remote parity and run time are recorded in memory.
- **Run time:** started final verification at 2026-10-19 18:32 UTC (20 October AEDT); completion time is in automation memory.

## 2026-10-22 — checked signed-binary dense matrix encoding

- **Question / starting point:** first unfinished Smith obligation: can a checked
  finite encoding charge both dimensions even for empty rectangular inputs?
  Clean generated `work` and fetched origin/main agreed at `954ccb63bd951555e4e53f5ae1be8dadd1553adc`.
  Verified the authorized origin, preserved `work`, created tracking `main`
  after ancestry verification, and fast-forwarded (already current).
- **Environment:** read AGENTS, saved `/workspace/shared/theorem-provers/START.md`,
  TODO, Smith plan, status and cloud bootstrap instructions. Sourced the shared
  env and passed `python3 /workspace/shared/theorem-provers/check.py` before Lean
  work. Exact Lean 4.35, dependency pins, readiness artifacts and imports passed;
  no installation, pin changes, cache replacement or environment publication.
  Used prepare.py's guarded runner and thesis archive directory for builds.
- **Increment:** `SmithEncoding.Dense` stores runtime dimensions and exactly
  `m*n` row-major integer entries, interpreted by `Dense.toMatrix`. Unary
  dimension headers and sign-plus-framed-binary magnitudes reuse the pinned
  lean-np-hardness `BinaryNatLists` APIs read-only. `decodeEntries_length`
  checks the cell-count invariant; `decode_encode` proves round-trip and
  `encode_of_decode` proves accepted-input canonicality. Re-encoding rejects
  negative zero and noncanonical magnitude strings; parsing rejects exhaustion
  errors and trailing bits. Empty dimensions are retained and charged.
- **Checked size claim:** `encode_length` is exactly `m+n+2` plus the sum of
  `2*binaryLength(abs(z))+2` per cell. `dimensions_le_length`,
  `cells_le_length`, `accepted_dimensions_le_length` and
  `encode_length_le_of_entry_bits` establish actual encoded-bit bounds; the
  latter assumes an entry-bit bound and does not prove algorithmic growth.
- **Attempts:** direct signed-constructor simplification needed `omega` after
  exposing the sign/magnitude round-trip; parser pair equalities needed first
  projections and an explicit empty suffix. An induction on a record projection
  did not carry the membership hypothesis; reused mathlib's existing
  `List.sum_le_length_nsmul` instead. Failed elaboration audits were discarded.
- **Verification:** guarded `lake env lean PhdThesisLean/SmithEncoding.lean`,
  `lake build PhdThesisLean.SmithEncoding` (3,156 jobs), and `lake build`
  (9,285 jobs) passed. All twelve new `#print axioms` audits and both existing
  `MaxObjectiveSmith.rhoMax_smith` / `rhoMax_rational_smith` audits use only
  `propext`, `Classical.choice`, `Quot.sound` (or subsets). Kernel examples cover
  both empty orientations, rectangular signed entries, negative-zero rejection
  and trailing-bit rejection. Comment/string-aware prohibited-token scan of
  157 project/adapter Lean/config sources and `git diff --check` passed.
- **Status / next:** individual input/output matrix codec complete; specify the
  executable decomposition result with integer transformations and inverses,
  `U*A*V=S`, inverse identities and rectangular diagonality next. Canonical
  Smith conditions remain separate. No decomposition algorithm, global growth
  bound, complete decomposition output bound, serializer machine or uniform
  runtime theorem was proved; `thm:max-polytime` remains Partial. No sibling,
  all-different compiler, adapter, schedule or user-machine changes. Commit and
  three-ref parity are reported to the coordinating parent after push.

## 2026-10-23 — initial artifact-blocker assessment (corrected below)

- **Question:** specify finite integral `U,Uinv,V,Vinv,S` output data and an
  executable checker for both inverse directions, `U*A*V=S` and rectangular
  diagonality, with canonical sign/zero/divisibility conditions separate.
  Reuse `SmithEncoding.Dense` and its signed-binary/unary-dimension encoding;
  construction, global coefficient growth and uniform bit runtime remain open.
- **Starting state:** authorized origin verified; clean generated `work` and
  fetched main agree at `8e1d0596add1d4438dee3ea27206c77cf774f384`. Preserved
  `work`, checked ancestry, and created tracking `main`. HEAD, upstream and
  live origin/main still agree at that commit; no push was made.
- **Context:** read AGENTS, saved START, TODO, Smith plan, status and bootstrap
  instructions. No Smith-specific weekly human literature review was found in
  repository/saved workspace (first check reportedly due 24 October Sydney).
  This is a missing-source limitation, not evidence of no external progress.
  No paper-dependent algorithm was selected or broad daily search repeated.
  Inspected pinned `LeanNPHardness.FinEncoding` / `BinaryNatLists` read-only.
- **Attempt / command:** sourced shared env and ran shared `check.py`; all three
  projects' exact pins, dependency HEADs and representative imports passed.
  Used prepare.py's guarded runner (via `/tmp/thesis-guard.py`) for
  `lake env lean PhdThesisLean/SmithDecomposition.lean`. It failed before
  elaboration: required `.lake/build/lib/lean/PhdThesisLean/SmithEncoding.olean`
  does not exist. Direct `ls` confirmed that absence while SmithRowOperations
  and MaxObjectiveSmith artifacts exist. The saved START requires stopping on
  missing artifacts; no rebuilding, installation or cache repair was attempted.
- **Evidence / next:** no new declaration was checked, no axiom audit/full build
  was possible, and no mathematical progress is claimed. The unverified draft is
  preserved outside the checkout at `/tmp/SmithDecomposition.unverified.lean`.
  This log is intentionally uncommitted (no log-only commit). Restore/prepare the
  missing artifact through a separately authorized environment action, rerun the
  environment check, then elaborate and audit the draft or revise it. No pins,
  dependencies, schedules, other repositories or user machines were changed.


## 2026-10-23 — checked supplied-decomposition contract and output bounds

- **Correction / authorization:** the earlier artifact-blocker interpretation
  was overly broad. `8e1d0596add1d4438dee3ea27206c77cf774f384` is the direct
  child of `a65ddaeb6e759754e474e1b34433d389cd860c85`, not an older revision;
  read-only origin, ls-remote, fetch, ancestry and remote source checks confirmed
  this. Missing `SmithEncoding.olean` was a normal project build prerequisite,
  not a missing toolchain/dependency artifact. No resource guard denied a build.
  The parent explicitly authorized resuming normal guarded Lake builds, while
  forbidding runtime restoration/dependency changes. The earlier log is retained
  as the initial assessment, superseded by this correction and verified outcome.
- **Question / contract:** specify an executable finite supplied-result checker
  before constructing an algorithm. `Block` reuses `SmithEncoding.Dense` with
  shape proofs. `Result` stores `U,Uinv,V,Vinv,S`. `Valid` checks both inverse
  directions over integers, `U*A*V=S` and rectangular diagonality. `Canonical`
  separately checks nonnegative diagonal entries, zeros last, and consecutive
  divisibility on `Fin (min m n)`, including empty orientations.
- **Checked declarations:** `check_eq_true_iff`, `Canonical.valid`,
  `Valid.maxHypotheses` and `rhoMax_of_valid` connect the finite checker to the
  existing optimizer without claiming to compute its supplied decomposition.
  `encode_length`, `encode_length_le_of_entry_bits` and
  `encode_length_le_of_input_bits` charge all five matrices (including inverses)
  and framing. For actual input bit length `s` and supplied magnitude-bit bound
  `b`, complete serialization is at most `2*(5s+10+2s²*(2b+2))+5` bits.
- **Attempts:** supplied `(p := p)` to resolve a stuck prime instance in the
  optimizer projection. The ring proof rejected an initial `4m+4n` header sum;
  corrected it to `5m+5n` for the four square matrices plus the rectangular one.
  Failed-build axiom output was excluded from evidence. The input-size bound
  uses charged unary dimensions, not an uncharged dimension witness.
- **Verification:** reapplied shared env and reran `check.py` successfully.
  Used `/tmp/thesis-guard.py` importing prepare.py's resource-guarded runner
  with the thesis archive directory. `lake build PhdThesisLean.SmithDecomposition`
  passed (3,194 jobs), then full `lake build` passed (9,286 jobs). All nine new
  audits and both existing max-formula audits use only `propext`,
  `Classical.choice`, `Quot.sound` or subsets. Kernel `decide` cases cover signed
  rectangular results, noncanonical negative diagonal, wrong inverse and wrong
  off-diagonal output rejection, and canonical empty-row/empty-column results.
  Comment/string-aware scan of 158 project/adapter Lean/config files found no
  prohibited proof tokens; `git diff --check` passed.
- **Scope / next:** this is a proved interface and conditional serialization
  bound, not a Smith construction, algorithmic output-growth bound, combined
  output decoder, serializer machine or uniform runtime theorem. The first
  remaining algorithmic obligation is to construct a `Valid` result while
  controlling every intermediate and output coefficient, including inverses;
  the global growth invariant remains unresolved. Weekly review limitation and
  absence of paper-dependent algorithm selection remain as recorded above.
  TODO, plan, root import and status updated; `thm:max-polytime` stays Partial.
  No sibling repository, pin, dependency, adapter, schedule, environment
  publication or user-machine changes. Commit/push parity is reported to parent.

## 2026-10-25 — checked integer row/column trace execution (Australia/Sydney)

- **Question:** begin the first unfinished Smith construction obligation by
  computing forward/inverse transformations along a finite row/column addition
  trace. Prove both integral inverse directions and `U*A*V=S`, then materialize
  all five matrices in the existing dense storage. Diagonalizing trace selection,
  global growth and uniform runtime are separate unresolved obligations.
- **Starting state / environment:** verified authorized origin
  `https://github.com/solresol/phd-thesis-lean.git`, clean generated `work` at
  `bec5ff5054f40e4b330227f77dc462416481004c`, and ancestry/equality after fetch.
  Preserved `work` and created tracking `main`. Read AGENTS, shared saved
  `START.md` (a separate Start skill was not exposed), TODO, plan, status, actual
  source and the 24 October weekly review. Sourced shared `env.sh` and ran
  shared `check.py` before source retrieval/builds; exact runtime, pins,
  dependency HEADs and representative imports passed, including after fetch.
  Reused prepared Lean 4.35 and caches. Normal builds rebuilt the recent project
  modules; no runtime repair, installation, dependency or pin change was needed.
- **Source comparison:** targeted inspection of Ji v2 and the pinned external
  `Bounds.lean` / `PolynomialBounds.lean` is recorded with URLs, version and
  25 October Sydney access date in the Smith plan. Its determinant-based
  recursive width invariant does not apply to arbitrary rectangular traces;
  its arithmetic model excludes structural/serialization runtime. The artifact
  was not independently replayed. The weekly review's original Kannan–Bachem
  full-text access limitation remains. No broad daily search or code copying.
  Read pinned lean-np-hardness `FinEncoding` and `BinaryNatLists` APIs read-only.
- **Checked increment:** `SmithTrace.step_invariant`, `run_invariant` and
  `execute_equivalence` prove all five identities over integers without rank,
  determinant or dimension restrictions. `colAdd_eq_mul_transvection` fixes the
  column convention. `pack_matrix` proves row-major materialization faithful;
  `executeDense` accepts stored runtime dimensions. `execute_valid_of_diagonal`
  discharges the existing weak contract only when the computed output is
  diagonal. The trace remains extra input; no target assumption is called an
  unconditional Smith algorithm. Existing encoded-bit bounds remain conditional
  on coefficient width and include every inverse and dimension header.
- **Attempts:** fixed record-update field indentation, used explicit matrix
  associativity for the transformed identity, and supplied the row-major index
  product bound instead of asking linear arithmetic to infer it. A kernel
  example needed an explicitly dimensioned trace to elaborate `Fin` numerals.
  Failed elaboration axiom output was excluded from successful evidence.
- **Verification:** all commands used `/tmp/run-thesis-command.py`, importing
  `prepare.py`'s guarded runner (2 GiB disk reserve, 12 GiB process-group RSS,
  30-minute timeout, two Lean threads and the thesis archive directory).
  `lake build PhdThesisLean.SmithTrace` passed (3,196 jobs), full `lake build`
  passed (9,287 jobs), and `lake env lean /tmp/smith-headline-audit.lean` passed.
  All nine new audits, both `MaxObjectiveSmith` formula audits and the existing
  all-different CSP headline use only `propext`, `Classical.choice`, `Quot.sound`.
  Kernel `decide` examples cover noncommuting row/column updates, explicit
  rectangular diagonal output, rank deficiency, both empty orientations with
  nontrivial transformation updates, and `0 × 0`. Comment/string-aware scan of
  159 project/adapter Lean/config files and `git diff --check` passed.
- **Status / next:** stopped at this coherent execution invariant. Implement
  bounded Bezout/pivot operations and controlled diagonalizing trace selection,
  preserving singular/rectangular cases and bounding all intermediate forward
  and inverse widths; then provide full encoded-machine costs and optimizer
  composition. Swaps/sign normalization remain absent. `thm:max-polytime`
  remains Partial. No sibling, adapter, schedule, environment publication or
  user-machine changes. Commit/push and live-ref parity are reported to parent;
  any Raksasa synchronization is left to its separate authorized cloud thread.

## 2026-10-25 — computed terminating Euclidean row pivot (UTC)

- **Question / target:** advance the first unfinished construction obligation:
  compute `decompose A : Result A.rows A.cols` with `Valid A.toMatrix (decompose A)`.
  This increment computes one pair pivot, rather than a complete decomposition.
  The existing unary-dimension/signed-binary input and five-matrix output formats
  are retained; output-bit bounds remain conditional on all coefficient widths.
- **Starting state:** fetched authorized `solresol/phd-thesis-lean` origin;
  clean generated `work`, HEAD and origin/main were equal at `e0a3e50`.
  Preserved `work` and created tracking `main` after ancestry verification.
  Read AGENTS, shared `START.md` (separate Start skill absent), TODO, plan,
  status and latest weekly human-literature review (24 October). Shared env and
  `check.py` passed with exact pins/artifacts; no installation was needed.
  The parent had already checked overlapping tasks and selected this environment;
  no cloud orchestration tools were exposed here and no additional task launched.
- **Source / independent review:** reused the dated Ji v2 comparison in the
  weekly review and plan; nonsingular-square arithmetic traces do not supply
  our rectangular encoded-machine invariant. No new external theorem, access
  claim, broad search or dependency change. A read-only subagent reviewed the
  pivot architecture, pinned integer APIs, dependency arithmetic machines and
  final implementation. No signed binary division/gcd machine was found in the
  pinned dependency; unary divisibility does not discharge binary costs.
- **Checked mathematics:** `pairStep_rows`, `remainder_descent`, `gcdTrace_correct`
  and `gcdTrace_preserves_zero` prove a computed terminating addition trace
  clears the second entry, leaves gcd magnitude in the first, fixes outside
  rows and preserves common zero columns. `pivot_correct`, `pivot_invariant`,
  `pivotDense_correct`, `pivotDense_equivalence`, `pivotDense_preserves_zero`
  connect to the stored output and both inverse directions plus `U*A*V=S`.
  No rank/nonzero-pivot assumption is made; the primitive requires distinct
  rows and a column, so the eventual controller still needs empty/base cases.
- **Attempts:** retired nonnegative-remainder division with signed swaps:
  `(-N,-(N-1))` descends through adjacent negative integers and can require
  linearly many divisions in magnitude. Truncating `tdiv/tmod` instead has exact
  absolute recurrence `abs(a) % abs(b)` and the example takes two divisions.
  Reused core remainder/gcd laws. Fixed cast direction in the first termination
  attempt, multiplication order, and explicit finite-index example elaboration.
  Kernel examples unfold recursive equations before `decide`; no native proof
  evaluation is used. Failed-build audit output is not completion evidence.
- **Verification:** guarded `lake build PhdThesisLean.SmithPivot` passed (3,197
  jobs), full `lake build` passed (9,288 jobs), and final build after the review
  wording fix also passed. `/tmp/smith-pivot-headline-audit.lean` checked eleven
  new declarations, both max Smith formulas and the existing all-different CSP
  headline: only `propext`, `Classical.choice`, `Quot.sound` or subsets.
  Kernel cases cover signed/zero inputs, a rank-deficient rectangular input,
  nonselected rows and common zero columns; existing empty-orientation tests
  remain in the full build. Comment/string-aware scan of 160 project/adapter
  Lean/config files found no prohibited tokens; `git diff --check` passed.
- **Next / limits:** no logarithmic step theorem, complete diagonalization,
  sign normalization, global coefficient/output bound or machine runtime is
  claimed. Need a controlled-growth rectangular active-block invariant covering
  forward and inverse transformations, then signed arithmetic/structural TM2
  costs and final optimizer composition. `thm:max-polytime` remains Partial.
  Stop at this coherent audited pivot increment. No unrelated repository,
  adapter, pin, schedule, configuration publication or user-machine changes.
  Commit/push/live-ref equality is reported to the parent; Raksasa synchronization
  and notices to Greg remain with the parent.

## 2026-10-27 — total active-column controller (UTC; run 18:15Z)

- **Question / target:** advance `decompose A : Result A.rows A.cols` with
  `Valid A.toMatrix (decompose A)` by computing one active-column pass. Retain
  unary dimensions, signed binary entries and the five framed output matrices;
  `k` is supplied control data without a new index codec or machine claim.
- **Starting state:** sourced shared `env.sh` and ran `check.py`; exact prepared
  runtimes, pins, dependency HEADs and representative imports passed. Read AGENTS,
  shared `START.md`, TODO, proof plan, status and the latest weekly human review
  (24 October). A separate saved Start skill was absent from exposed locations.
  Verified clean generated `work`, authorized origin and fetched main all equal
  at `b51954c4686a8b552bc8f31f61a78f51d6096cf5`; preserved `work`, verified ancestry
  and created tracking `main`. Reused Lean 4.35/caches without setup changes.
- **Source comparison:** reused Ji v2 and artifact `3f80f95` as recorded in the
  24/25 October reviews; URLs, versions, external access dates and today's local
  reading date are in the plan. Nonsingular-square arithmetic traces do not
  provide our singular/rectangular growth or full structural TM2 invariant.
  Original Kannan–Bachem full-text access remains limited. No broad daily search,
  new external access/replay, copied code or new literature claim. Read pinned
  lean-np-hardness encoding and binary-arithmetic APIs read-only; no signed binary
  division/gcd or matrix-controller machine was available there.
- **Checked mathematics:** `sweep_clears` clears every eligible nonpivot entry
  while preserving pre-existing zeros. `sweep_outside` and
  `sweep_preserves_zero` protect other rows/common zero columns. `clearColumn`
  computes all eligible rows/quotients from updated entries, with total missing
  row/column cases. `clearColumn_prefix` fixes earlier rows/columns given zero
  active entries in earlier columns; `clearColumn_next_zero` advances the zero
  lower-left block boundary to `k+1`. Stored-output theorems preserve both integer
  inverse directions and `U*A*V=S`. `clearColumnDense_valid_of_cols_le_one`
  satisfies the weak contract for at most one column, without canonical signs.
- **Attempts / evidence boundary:** fixed inequality symmetry and a matrix-view
  simplification in the first proofs. Direct simplification of large recursive
  example expressions hit Lean's recursion limit; retained universal proofs and
  kernel-checked concrete specializations instead of increasing resource guards.
  Separate evaluator regression checks confirm `[0,-30,21]` maps to `[-3,0,0]`
  and an all-zero active column is unchanged. These computations are evidence,
  not proofs; they introduce no trusted computation axiom into a theorem.
- **Verification:** guarded `lake build PhdThesisLean.SmithColumn` passed (3,198
  jobs), full `lake build` passed (9,289), and guarded
  `lake env lean /tmp/smith-column-headline-audit.lean` passed. All sixteen new
  audits, both Smith max formulas and the existing all-different CSP headline
  use only `propext`, `Classical.choice`, `Quot.sound` or subsets. Kernel cases
  cover a 4-by-3 protected prefix, the signed one-column contract, both empty
  orientations, `0 × 0` and a missing diagonal position. Comment/string-aware
  prohibited-token scan passed over 161 project/adapter Lean/config files;
  `git diff --check` passed. Runner limits stayed at 2 GiB disk reserve, 12 GiB
  process-group RSS, 30 minutes and two Lean threads.
- **Next / limits:** a column-operation pass can refill entries cleared by this
  row pass. Need an alternating controller's progress measure and controlled
  coefficient invariant, including forward/inverse widths. No full diagonalizer,
  global bit/output bound, operation count, uniform machine or optimizer
  composition is claimed; `thm:max-polytime` remains Partial. Stop at this
  coherent audited increment. No sibling, adapter, pin, credential, schedule,
  environment publication or user-machine change. Exact pushed commit/parity
  is returned to the parent for its separately authorized Raksasa fast-forward;
  no cloud_threads action is exposed in this worker and no direct access occurs.

## 2026-10-29 — rational contact witnesses for arbitrary designs

- **Programme:** `p-adic-regression-complexity-proofs`; first run. Followed
  this run's explicit `phd-thesis-lean` location despite the source agenda's
  dedicated-repository proposal. No schedule was changed.
- **Starting state:** clean local `57f0e9f`; fetched and fast-forwarded to
  `3f389d0f6e40ba5958e11efe26c985086dd447ea` before final validation, retaining
  the intervening all-different and Smith work. Read AGENTS, current declarations,
  theorem status, TODO and the locally recorded 24 October literature review.
  That review concerns Smith complexity and supplies no external result used
  here; no new literature search, toolchain change or external theorem assumption.
- **Specification:** thesis commit `6a21a00c5c5b04f61b5c8b42b8b28a5a2508de58`,
  `complexity-regimes/eth-addendum.tex`, `prop:regression-np-complete`, SHA-256
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
  Also read the 28 October agenda (SHA-256
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`).
- **Completed mathematics:** `RationalWitnesses.exists_column_reduction`
  selects exactly the rank many independent original columns with equal
  prediction space; zero extension preserves predictions. `contact_refinement`
  uses the existing full-rank homogeneous lifting theorem to reduce every
  original residual norm. The resulting candidate family is finite and dominates
  every rational model. `threshold_iff_candidate` covers every rational bound,
  and `exists_global_minimizer` proves attainment without an existence assumption.
  `contact_cramer` and `exists_global_minimizer_cramer` identify a nonsingular
  rank-size original minor and exact determinant-ratio coefficients.
  `exists_affine_global_minimizer` proves the affine case by the column of ones.
- **Statement audit:** `loss_eq_thesis` proves the residual-sign correspondence.
  All finite dimensions are allowed (stronger than the thesis's positive
  dimensions), including rank zero; row indices retain repeated observations
  with conflicting targets. Finite candidates are selected representatives,
  not all coefficient minimizers of a deficient design. Column selection and
  finite minimization are semantic and do not assert an efficient algorithm.
- **Dependency audit:** all eight new audited endpoints and both existing
  fixed-prime binary-encoding hardness theorems depend only on `propext`,
  `Classical.choice`, and `Quot.sound`. The new result uses the repository's
  homogeneous contact refinement and finite-interpolant theorem plus mathlib
  column-space, rank, invertibility and adjugate results. No SAT counter is used.
- **Remaining obligations:** common-denominator and determinant bit bounds,
  reduced rational/certificate wire sizes, an actual polynomial-time binary
  rational verifier, and the encoding bridge to existing hardness. Thus
  `prop:regression-np-complete` remains Partial. Conditional threshold circuits,
  counting/optimisation/recovery, sampling and the three applications remain
  Pending. No mathematical thesis correction was needed or made.
- **Validation:** `lake env lean PhdThesisLean/RationalWitnesses.lean`
  passed; full `lake build` passed (9,291 jobs). After removing redundant
  imports, final `lake build PhdThesisLean DiscreteMetricRegression` passed
  (9,293 jobs), including the inherited target. The new module has no final
  build warnings; existing-module linter warnings remain. A standalone
  import/type/axiom audit passed for all eight endpoints and both hardness
  theorems. Comment/string-aware scanning of 163 project/adapter Lean files
  found no `sorry`, `admit`, axiom declarations, `sorryAx` or `native_decide`;
  the full build logs contain no `sorryAx`. `git diff --check` passed.
- **Run time:** 2026-10-28 20:27:22 UTC (29 October in Sydney).

## 2026-10-30 — polynomial-size ordinary and affine rational certificates

- **Scope and baseline:** followed the explicit automation request to work in
  this repository. Started clean at `d9e3a29`; fetched and fast-forwarded to
  `b7bb508`, preserving the completed Smith-sweep increment. Re-read AGENTS,
  theorem status, TODO, current declarations and changes, and the latest
  source-backed literature review (`docs/2026-10-24-literature-review.md`).
  That review concerns the separate Smith programme; no external result was
  needed for this determinant proof. No sibling, thesis, pin, adapter or
  schedule was changed.
- **Specification:** `../phd-thesis/complexity-regimes/eth-addendum.tex`,
  `prop:regression-np-complete`, at unchanged thesis commit
  `6a21a00c5c5b04f61b5c8b42b8b28a5a2508de58`, SHA-256
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
  Read together with `notes/eth-formalisation-agenda-2026-10-28.md`. The
  size claim matches the thesis; no mathematical correction was needed.
- **Completed determinant obligation:** new `RationalWitnessBounds.lean`
  bounds the product of original denominators by `2^b`, where `b` is the
  sum of original binary numerator-magnitude and denominator lengths.
  `cleared_cast` proves the exact rational/integer correspondence and
  `cleared_natAbs_le` bounds each cleared entry by `2^(2b)`.
  The Leibniz/factorial bound gives determinant magnitude length at most
  `s*(2b + Nat.size s)+1`, retaining the `s log s` term. Divisibility of
  reduced rational fields transfers the bound to determinant ratios,
  including zero numerators. `exists_global_minimizer_bits` composes this
  with the already proved rank-size Cramer optimum; it assumes no entry
  bounds or supplied decomposition.
- **Completed serialization obligation:** new `RationalWitnessEncoding.lean`
  encodes binary dimensions, indexed row-major rational entries and targets,
  and a rational threshold. Certificates use a binary length header and
  signed, framed reduced rational coefficients. Prefix-parser round trips,
  certificate injectivity and exact field lengths are checked.
  `exists_global_minimizer_encoding` proves a complete certificate length
  of at most `12L^3+9L+1` in the actual input bitstring length `L`.
  `threshold_iff_short_certificate` restricts the threshold existential to
  these witnesses. `exists_affine_minimizer_encoding` gives
  `28(L+1)^3+9(L+1)+1` for intercept plus coefficients in the original
  input length; `affineData_bits` charges the added ones explicitly.
- **Statement boundaries:** coefficient bounds permit empty dimensions.
  Dense serialized bounds require `r > 0`, matching the thesis and charging
  the output dimension despite binary dimension headers; `d = 0` is still
  allowed. Rank-zero/deficient designs, repeated/conflicting observations,
  arbitrary rational thresholds, and every fixed prime are covered. There
  is no asserted polynomial-time selection of the certificate, parser
  runtime, verifier runtime, or NP-membership theorem. Full input decoding
  for runtime dimensions and the checked hardness encoding bridge remain.
  The overall proposition is Partial; only its size milestone is now Complete.
  Counting circuits, conditional transfers, sampling and applications remain
  Pending. No SAT-counter hypothesis or new axiom was introduced.
- **Validation:** targeted bounds and encoding builds passed. Final full
  `lake build PhdThesisLean DiscreteMetricRegression` passed (9,296 jobs).
  An independent import/type/axiom audit of eighteen new endpoints and both
  existing binary fixed-prime hardness theorems passed, using only
  `propext`, `Classical.choice`, and `Quot.sound`. The final audit/build logs
  contain no `sorryAx` or errors. A comment/string-aware scan of all 166
  project/adapter Lean files found no `sorry`, `admit`, axiom declarations,
  `sorryAx`, `native_decide`, or `unsafe`. `git diff --check` passed.
  Two new import-style advisories recommend mathlib's module syntax; these
  are not proof or tactic warnings. Existing project warnings remain.
  Evidence is under this run's projectless `work/` directory, especially
  `full-build.log`, `final-axiom-audit.log` and `source-scan.log`.
- **Next substantive obligation:** implement the uniform binary rational-loss
  verifier and prove bit bounds/runtime for parsing, arithmetic, repeated
  division by the fixed prime, exact loss summation and comparison. Reuse
  this size theorem; do not count another interface or arithmetic-operation
  estimate as a machine-runtime result.
- **Run time:** 2026-10-29 20:29 UTC (30 October in Sydney).

## 2026-10-30 — terminating Smith pivot isolation with zero pivots

- **Question:** extend complete-pass progress to a total single-position
  isolator, without assuming a nonzero pivot or changing the rectangular
  integer/unimodular contract. First unfinished target remains full
  `decompose A` satisfying `Valid`; it is not completed here.
- **Result:** `SmithIsolation.lean` proves a zero-result row sweep is idle on
  all five matrices. One seeding `cross` thus either isolates a zero pivot or
  starts strict nonzero-magnitude recursion. `isolate_isolated`,
  `isolate_invariant`, `isolate_prefix` and `isolate_next_zero` prove arm
  clearing, all integer inverse identities, protected-prefix preservation
  and advancement of both zero-block boundaries. `isolateDense` stores the
  five matrices; its three interface theorems concern that computed output.
  Missing positions and both empty orientations remain total no-ops.
- **Scope:** numeric descent is termination, without a polynomial bit-cost
  theorem. Output encoding and its width-conditional size bounds are unchanged.
  No full diagonalizer, global width bound, canonical Smith ordering, uniform
  machine, optimizer composition, schedule or environment publication is claimed.
- **Sources:** reviewed the latest repository human-literature review
  (24 October) and recorded 25 October comparison; no newer review found.
  Ji v2's nonsingular-square arithmetic model still misses our target.
  No fresh external access or broad daily search claimed. Read pinned
  `lean-np-hardness` codecs/binary-arithmetic APIs read-only; no duplication
  or pin changes. Detailed source URLs, versions and original access dates
  remain in the review and the new proof-plan entry.
- **Attempts/validation:** published source version matched; `work` preserved,
  clean/fetched `main` at `d702a27`; shared Start instructions used because
  the saved skill is absent. Required sourced `check.py` passed. Proof-script
  repairs concerned conditional hypotheses, zero-update function equality and
  explicit finite-index values. Guarded target build and full
  `lake build PhdThesisLean DiscreteMetricRegression` passed (9297 jobs).
  Eighteen new endpoint/definition axiom audits and both max-formula interface
  audits use only standard foundational axioms. Finite specializations and
  separate guarded evaluator regressions cover multi-pass isolation and zero
  seeding. Scan of 167 Lean sources found no prohibited tokens; pin hashes,
  dependency HEADs and clean tracked sources remained unchanged.
  Evidence: `.research/smith-isolation-2026-10-30/` build/audit/scan logs.
- **Next:** iterate isolation over diagonal positions and prove `Valid` by
  prefix/zero-boundary induction; then separately address controlled growth
  and actual binary machine costs. `thm:max-polytime` remains Partial.

## 2026-10-31 — polynomial-time fixed-prime valuation on binary inputs

- **Scope and baseline:** `p-adic-regression-complexity-proofs`; followed the
  explicit request to work here despite the agenda's dedicated-repository
  proposal. `CODEX_HOME` was unset: the initial environment-relative memory
  probe missed the existing file. Used the current repository ledger and prior
  certificate evidence to select the obligation, then recovered and read the
  existing automation memory at the environment-supplied absolute path before
  handoff. Future runs must resolve that fallback before the initial read.
  Started clean at `d702a27`, fetched
  and fast-forwarded to `15656d7`, retaining the concurrent Smith-isolation
  increment. Re-read AGENTS, THEOREM_STATUS, TODO, declarations and working-tree
  state before choosing the binary arithmetic obligation. Sibling libraries
  were read-only references; no dependency pin, thesis file or schedule changed.
- **Specification:** thesis commit `34622264de177c225699cdcd3550e4764d079a6d`,
  `complexity-regimes/eth-addendum.tex`, `prop:regression-np-complete`.
  The addendum's SHA-256 remains
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`;
  the 28 October agenda's SHA-256 remains
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
- **Completed long-division obligation:** `FixedDivisorBinary.lean` supplies
  a finite three-stack TM2 for each fixed positive divisor. It reverses the
  standard little-endian input, scans most-significant digits, suppresses
  leading quotient zeros, and records the remainder in `Fin p`.
  `division_pass` proves quotient and remainder correctness in exactly `2s+2`
  transitions; `division_run` and `computableInPolyTime` produce the canonical
  binary quotient alone in `2s+3`, including the final state reset. Here `s`
  is actual input length. Digit arithmetic is on a fixed finite state space,
  not an unbounded unit-cost integer register.
- **Completed valuation obligation:** `PadicValuationMachine.lean` repeats
  that binary division, appending one output mark only for positive exact
  divisions. `again_iff` checks the loop guard, and `valuation_run` proves the
  actual run computes mathlib's `padicValNat`, preserving a supplied output
  suffix. Zero has valuation zero; a nonmultiple terminates; both work stacks
  are empty and finite control is reset on exit. `runtime` is an exact
  recurrence charging both scans, empty checks, final failed division and
  quotient cleanup. `size_div_lt` and `runtime_le` prove at most `4(s+1)^2`
  TM2 transitions. `outputsInTime` and `computableInPolyTime` package the
  binary-input/unary-output machine; `valuation_le_size` proves its output
  has at most `s` symbols. The exponent output is explicitly unary, while
  all repeatedly divided magnitudes stay binary.
- **Statement correspondence and limits:** this closes the repeated-division
  arithmetic ingredient in the thesis's rational-verifier argument for each
  fixed prime. It is a checked machine runtime, not an arithmetic-operation
  estimate. It is not uniform in a binary-encoded prime. Uniform parsing of
  complete rational instances/certificates, signed arithmetic and intermediate
  width bounds, numerator/denominator norm composition, summed loss and
  comparison remain absent. Consequently the full verifier, NP membership,
  and NP-completeness remain pending; semantic attainment and polynomial
  certificate size retain their separate completed status. The hardness
  encoding bridge, counting circuits, conditional transfers, sampling and
  applications remain open. No external counter assumption or thesis
  mathematical correction was used or made.
- **Validation:** both new modules pass targeted Lean checks without warnings.
  Full `lake build PhdThesisLean DiscreteMetricRegression` passed (9,299 jobs).
  The separate import/type/axiom audit covers eighteen new endpoints, two
  certificate endpoints and both existing binary hardness endpoints: all
  twenty-two use only `propext`, `Classical.choice`, `Quot.sound` or subsets.
  All 1,176 axiom reports in the full build likewise use only those axioms.
  A comment/string-aware scan of 169 project/adapter Lean sources found no
  `sorry`, `admit`, axiom declarations, `sorryAx`, `native_decide`, `unsafe`
  or `proof_wanted`. Final build/audit logs contain no errors or `sorryAx`.
  `git diff --check` passed. Earlier failed elaboration diagnostics are not
  accepted audit evidence. Evidence is in this run's projectless `work/`,
  particularly `full-build.log`, `final-axiom-audit.log`, `ValuationAudit.lean`
  and `source-scan.log`.
- **Next obligation:** binary input/certificate parsing and finite-machine
  signed arithmetic with intermediate bit bounds, then compose the proved
  valuation primitive into the complete rational-loss verifier and hardness
  bridge. Do not repeat the completed valuation proof or promote it to NP.
- **Run time:** 2026-10-30 20:24 UTC (31 October in Sydney).
- **Publication:** proof increment committed and pushed as
  `c4d9a35aac408e5455a980a93fd46b7d424c5c02`; clean tree, local tracking ref
  and live remote `main` parity were verified. The subsequent documentation
  correction records the unset-`CODEX_HOME` lookup accurately; proof sources
  and validation evidence are unchanged. Remote CI was not checked this run.

## 2026-10-31 — computed weak integer diagonal decomposition (UTC)

- **Result first:** `SmithDiagonalization.decompose_valid` proves
  `∀ A : Dense, Valid A.toMatrix (decompose A)`. The algorithm computes all
  five dense matrices from the input alone, with both integral inverse
  directions and `U*A*V=S`, and zero off-diagonal entries. Singular,
  rectangular, negative and empty inputs are included. This completes the
  first unfinished construction obligation, without completing
  `thm:max-polytime` or canonical Smith form.
- **Question/attempt:** lift the existing single-position isolation to every
  diagonal position. `Prefix` retains all completed off-diagonal entries,
  including both zero-block boundaries. `isolate_prefix_succ` advances it;
  `finish` recurses on `min m n-k`. `finish_invariant`, `finish_diagonal`,
  `decompose_check` and `decompose_of_empty` give correctness, checker
  acceptance and empty-state preservation. An ordinary/dependent conditional
  rewrite mismatch in the empty guard was repaired by case splitting; no
  mathematical assumption was introduced. No retired failed controller was
  retried.
- **Limits:** input/output encodings are unchanged, with all five stored
  matrices and explicit dimension charges. The complete output-bit bound
  remains conditional on all coefficient widths. Numeric inner descent is
  not a bit-polynomial bound. Global widths, polynomial operation counts,
  uniform signed-binary/structural machines and final optimizer composition
  remain open; the headline remains Partial.
- **Sources/reuse:** read the newer 30 October human-literature review before
  choosing this increment. Ji v2 (1 August 2026), artifact `3f80f95`, was
  accessed by that review on 30 October; its nonzero-determinant square
  hypotheses and arithmetic-trace exclusions do not supply this project's
  rectangular encoded-machine result. No fresh external access, daily broad
  search, new paper theorem, external artifact replay or copied proof is
  claimed. Source URLs, versions, access dates and classification are in the
  review and the new proof-plan entry. Pinned `lean-np-hardness` encoding and
  binary-arithmetic APIs were inspected read-only; no foundations duplicated.
- **Workspace/runtime:** clean authorized origin, fetched main `b812845`,
  identical ancestry verified, generated `work` preserved and tracking `main`
  created. Read AGENTS and shared START; no separate saved Start skill found.
  Required sourced `check.py` passed, and refreshed pin hashes matched the
  prepared receipt. Runtime status exposes a different configuration-ID
  namespace/value from the parent's supplied identifier; exact saved runtime,
  pins and dependency artifacts passed, without inferring ID equivalence or
  changing configuration. No installation, dependency upgrade, adapter work,
  schedule change, security/credential edit, publication or user-machine
  access occurred.
- **Checked declarations:** `Prefix`, `prefix_zero`, `isolate_prefix_succ`,
  `finish`, `finish_of_done`, `finish_invariant`, `finish_diagonal`,
  `decompose`, `decompose_valid`, `decompose_check`, `decompose_of_empty`, all
  under `PhdThesisLean.SmithDiagonalization`. Eleven new axiom audits and the
  two existing max-formula interface audits use only `propext`,
  `Classical.choice`, `Quot.sound` or subsets.
- **Commands/evidence:** guarded `lake build PhdThesisLean.SmithDiagonalization`
  passed (3,202 jobs); guarded full
  `lake build PhdThesisLean DiscreteMetricRegression` passed (9,300 jobs).
  The separate `lake env lean` import/type/axiom audit passed. Finite kernel
  specializations and separate guarded evaluator regressions cover both
  rectangular orientations, rank deficiency, negative entries, zero pivots,
  zero-before-nonzero diagonals and all empty orientations. Evidence is in
  `.research/smith-diagonalization-2026-10-31/`; the universal theorems, not
  evaluated examples, establish correctness.
- **Next:** controlled global growth for `S,U,Uinv,V,Vinv` and bit-polynomial
  operation counts, then concrete uniform binary machines and final optimizer
  composition. Stop at this coherent audited correctness increment.
- **Final scan:** all 170 project/adapter Lean files passed the
  comment/string-aware prohibited-token scan. All 1,215 full-build axiom
  reports use only standard foundational axioms or subsets. Existing-module
  warnings were replayed (22 target, 551 full build); the new module and
  separate final audit have none. Exact prepared pin hashes, dependency HEADs
  and clean tracked dependency sources passed recheck; `git diff --check`
  passed.

## 2026-11-01 — Exact rational checker and polynomial intermediate widths

- **Request/checkout:** continued the ordinary summed-regression part of the
  28 October ETH addendum. Read automation memory, AGENTS, status, declarations,
  TODO and the 30 October literature review before selecting work. Started
  clean at `4ea1d6d`; fetched/fast-forwarded to `af69c6e`, preserving both the
  literature review and Smith diagonalization. No thesis, sibling, dependency,
  adapter or schedule changes.
- **Completed obligation:** added `RationalVerifierBounds.lean` to the default
  library. An executable arithmetic checker stores unreduced signed fractions
  with positive denominators. `Fraction.value_norm` proves exact p-adic norms
  from numerator/denominator valuations even without coprimality;
  `check_correct` proves equivalence with the thesis summed-loss inequality.
  No gcd normalization is used. The semantic checker accepts typed rational
  data; it is not a parser or finite-machine verifier.
- **Bit growth:** for combined binary input/certificate length `S`, proved
  product width `2S`, residual-prefix width `R=(S+1)(2S+1)`, norm/power width
  `Q=size(p)*R+1`, and loss-prefix width `F=1+S*(Q+1)`.
  `residual_prefix_bounds`, `norm_power_bounds` and `loss_prefix_bounds` apply
  to all accumulation/power prefixes; `comparison_bounds` bounds both actual
  signed cross-products. `compareWidth_polynomial` expands their width `F+S`
  to `2*size(p)*S^3+3*size(p)*S^2+(size(p)+3)*S+1`.
  `Fraction.encode_length_le` charges raw sign/framing costs (`4h+3` bits).
  `short_comparison_bounds` substitutes `S≤12L^3+10L+1`, and
  `threshold_iff_short_check` joins arithmetic checking with the existing
  polynomial certificate result. These are correctness/size results, with no
  unsupported arithmetic-operation or machine-time claim.
- **Statement comparison:** thesis commit
  `34622264de177c225699cdcd3550e4764d079a6d`, addendum SHA-256
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`,
  agenda SHA-256
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
  The new statements discharge intermediate-size requirements in the rational
  arithmetic sentence of `prop:regression-np-complete`; they do not establish
  that sentence's polynomial-time conclusion. Positive row count charges dense
  dimensions, as in the thesis. Zero columns, arbitrary rank, repeated and
  conflicting rows, zero residuals and negative thresholds are retained;
  semantic correctness also permits zero rows. No discrepancy or thesis
  correction was needed. No SAT-counter hypothesis was used.
- **Validation:** targeted elaboration passed without warnings; full
  `lake build PhdThesisLean DiscreteMetricRegression` passed (9,301 jobs).
  Independent import/type/axiom audit checked all 64 new declarations and five
  earlier valuation/certificate/hardness endpoints: standard foundational
  axioms only (`propext`, `Classical.choice`, `Quot.sound`, or subsets).
  Six executable checks cover inconsistent repeated rows, rational denominator
  norms, threshold equality/failure, negative thresholds, empty dimensions and
  zero residuals. Universal proofs establish correctness; evaluations are
  sanity checks. Comment/string-aware scan passed for all 171 project/adapter
  Lean files with no prohibited tokens; diff check passed. All ten pinned
  dependencies match their manifest revisions and have clean tracked sources;
  toolchain/manifest/lakefile are unchanged. Evidence is in this run's
  projectless `work/`: `full-build.log`, `WidthAudit.lean`,
  `final-axiom-audit.log`, `audit_sources.py`, and `source-scan.log`.
  Failed intermediate diagnostics are not validation evidence.
- **Next:** implement uniform binary input/certificate parsing, finite-machine
  signed arithmetic and fixed-base powering; compose them with the existing
  valuation machine and the now-checked unreduced evaluator. Then prove the
  end-to-end runtime, NP membership, and the encoding bridge from the existing
  hardness language. Whole-verifier runtime, NP-completeness, counting circuits,
  conditional transfer, sampling and applications remain open. Do not repeat
  the semantic witness, certificate size, valuation or intermediate-width work.

## 2026-11-02 — Quadratic fixed-base powering and binary valuation composition

- **Request/checkout:** continued `prop:regression-np-complete` from the thesis
  addendum. Read automation memory, AGENTS, status, TODO, current declarations,
  working-tree state and the 30 October literature review. Started clean at
  `7bc0d35`, fetched and fast-forwarded to `7402609`, preserving the upstream
  Smith isolation-count increment. No thesis, sibling, dependency, adapter or
  schedule changes.
- **Completed obligation:** added `FixedBasePowerMachine.lean`, imported by the
  default library. `mulBits_encodeNat` proves canonical binary multiplication
  by a positive fixed base; the finite machine carries only a value in `Fin p`
  and one optional bit. `scan_run`, `flush_run`, `reverse_run` and
  `multiply_run` prove exact execution, including final carry emission and
  reversal. `multiplyTime_le` gives `2s+2*size(p)+3` TM2 steps for a pass on an
  `s`-bit magnitude. No operation on an unbounded integer is hidden in control.
- **Power and composition:** `power_run` proves unary countdown with a binary
  accumulator; `powerTime_le`, `outputsInTime` and `computableInPolyTime`
  bound `p^e` computation by `(2*size(p)+7)(e+1)^2` actual TM2 steps on a
  unary exponent. `valuationPowerOutputsInTime` and
  `valuationPowerComputableInPolyTime` use the existing binary valuation
  machine and the checked sequential composition machine, including its
  `4v+4` intermediate transfer steps. The resulting binary-input/binary-output
  function `n ↦ p^(padicValNat p n)` takes at most
  `(2*size(p)+15)(size(n)+1)^2` steps. Work stacks are empty and the finite
  state is reset at termination; output length is at most
  `size(p)*size(n)+1`. This closes a machine-runtime component, not merely an
  arithmetic-operation estimate or an interface.
- **Statement comparison:** thesis commit
  `c700eca04c2d8a819c0403252a97134475857038`, addendum SHA-256
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`,
  agenda SHA-256
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
  Both specification files are unchanged. The new component implements the
  two valuation-power terms in the already-proved `Fraction.value_norm`
  formula, addressing the rational-arithmetic sentence of the proposition.
  The base is fixed; arbitrary binary exponents are not claimed polynomial.
  Any positive fixed base is supported by powering, including one; exponent
  zero gives one. For binary input zero, the composed output is one because
  `padicValNat p 0 = 0`; the existing rational norm evaluator separately
  handles zero numerators. No mathematical discrepancy or thesis correction
  was found. No external SAT-counter assumption was used.
- **Validation:** warning-free targeted elaboration passed. Full
  `lake build PhdThesisLean DiscreteMetricRegression` passed (9,303 jobs).
  Independent import/type/axiom audit covered all 36 new public declarations
  and six existing valuation, norm, certificate and hardness endpoints: 33
  standard-only axiom reports and nine axiom-free declarations. All 1,208
  full-build axiom-dependency reports use only `propext`, `Classical.choice`,
  `Quot.sound` or subsets; 29 further reports are axiom-free. The full build
  replays 555 existing warnings; the new module and separate audit have none.
  Five executions of the actual power machine check zero exponent, base one,
  binary shifting and nonbinary carry chains, as well as work-stack cleanup
  and state reset. Two kernel-checked bit examples cover zero multiplication
  and a carry chain. Universal execution proofs establish the result; these
  finite examples are regression checks. Comment/string-aware prohibited-token
  scan passed for all 173 project/adapter Lean files; all ten dependencies
  match their pins with clean tracked sources. Toolchain, manifest and lakefile
  are unchanged; diff whitespace check passed. Evidence is in
  `/Users/gregb/Documents/Codex/2026-11-02/advance-the-formal-proof-programme-for/work/`:
  `full-build.log`, `PowerAudit.lean`, `final-axiom-audit.log`,
  `PowerExamples.lean`, `examples.log`, `source-scan.log`,
  `dependency-audit.log`. Failed intermediate elaborations are not evidence.
- **Next:** uniform binary input/certificate parsing and finite-machine signed
  arithmetic, then composition of both valuation-power calls into rational
  norms, residuals, loss summation and comparison. Reuse the existing width
  bounds. The whole verifier, NP membership and the checked rational-input
  hardness bridge remain open, as do the later counting-circuit, conditional
  transfer, sampling and application milestones. No completed semantic,
  certificate-size, valuation or width obligation was repeated.

## 2026-11-03 — Polynomial-time exact rational norms in the original binary encoding

- **Request/checkout:** continued the rational verifier in
  `prop:regression-np-complete`. Read automation memory, AGENTS, status, TODO,
  current declarations, working-tree state and the 30 October literature
  review. Started clean at `0f1b6df`, fetched and fast-forwarded to `09f7f04`,
  preserving the upstream Smith pivot-bound increment. No thesis, sibling,
  dependency, adapter or schedule changes.
- **Completed obligation:** added `RationalNormRouting.lean`,
  `RationalNormAssembly.lean` and `RationalNormMachine.lean`, imported by the
  default library. `RationalNorm.computableInPolyTime` is a complete finite
  TM2 implementation of the existing `Fraction.norm p`, using its original
  signed/framed Boolean encoding for both input and output. It supports
  negative numerators, zero and unreduced fractions at every fixed prime.
  `decodeFraction_encode` proves the bundled input encoding retains both
  original fields, and `ofRat_encode` identifies canonical rational input
  literally with the thesis serializer `encodeRat`.
- **Concrete execution:** the router discards the sign, counts each unary
  frame prefix on a stack, copies its binary payload, and retains the zero
  flag. Its exact run is `3*(a+b)+9` steps for payload lengths `a,b`, at most
  `2L+3` for actual input length `L=2a+2b+3`. Checked left/right pair
  adapters execute both existing binary valuation-power machines and retain
  the flag. The assembler swaps the fields, restores both binary frames and
  the positive sign, and for zero drains the computed output and emits `0/1`.
  It takes at most `5T+5` steps in its tagged input length `T`. All scratch
  stacks are cleared and finite control reset. The final polynomial bound
  comes from actual TM2 composition/transfer theorems, not an operation-count
  estimate or a supplied arithmetic runtime. No tight degree or uniform-in-p
  runtime is claimed for this adapter-composed machine.
- **Statement comparison:** thesis commit
  `c700eca04c2d8a819c0403252a97134475857038`, addendum SHA-256
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`,
  agenda SHA-256
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
  The specification files are unchanged. `assemble_power_prepare` proves
  literal output-bit equality with the prior `Fraction.norm` evaluator;
  `value_correct` and `rational_value_correct` identify its value with the
  thesis p-adic norm. `rationalOutputsInTime` gives the corresponding binary
  execution; `output_length_le` bounds serialized output by
  `4*size(p)*L+7` bits. Shared factors remain unreduced. This closes the exact
  norm operation in the proposition's rational-arithmetic sentence. No
  discrepancy, changed mathematical claim or new SAT-counter assumption.
- **Validation:** warning-free targeted build passed. Full
  `lake build PhdThesisLean DiscreteMetricRegression` passed (9,307 jobs).
  Independent type/axiom audit checked all 63 explicitly declared public
  names and six earlier valuation/norm/certificate/hardness endpoints: 49
  standard-only reports and 20 axiom-free declarations. The full build's
  1,238 dependency reports are standard-only, with 33 further axiom-free
  reports; it replays 551 existing warnings and no new-module warnings.
  Eight executions of the actual routing/assembly machines check zero,
  negative/positive numerators, common factors, field order, unequal lengths,
  cleanup and reset. Three kernel-checked numeric examples check norm values.
  All 177 project/adapter Lean files passed the comment/string-aware prohibited
  token scan. All ten dependencies match their pins with clean tracked
  sources; toolchain, lakefile and manifest unchanged; diff check passed.
  Evidence is in
  `/Users/gregb/Documents/Codex/2026-11-03/advance-the-formal-proof-programme-for/work/`:
  `norm-build.log`, `full-build.log`, `NormAudit.lean`,
  `final-axiom-audit.log`, `NormExamples.lean`, `examples.log`,
  `source-scan.log`, and `dependency-audit.log`. Failed intermediate
  elaborations are not evidence for the completed result.
- **Remaining obligations:** uniform runtime-dimension input/certificate
  parsing with invalid-input rejection; finite-machine signed arithmetic;
  residual evaluation, loss summation and threshold comparison using the
  existing prefix/width bounds. Then full verifier runtime, NP membership
  and the checked binary-rational hardness bridge. Norm correctness/runtime
  covers well-formed encoded fractions; it does not certify a decider on all
  strings. The full verifier and NP-completeness remain pending, as do the
  counting circuits, conditional transfers, sampling and applications.
  Do not repeat the now-completed norm machine or earlier witness/width work.


## 2026-11-03 — Restore and version the shared theorem-provers preparation

- **Scope:** explicitly authorized environment repair after startup failed for
  missing `/workspace/shared/theorem-provers/scholz-ready.json`. This is
  infrastructure work, not new Smith mathematics. No proof research resumed.
- **Diagnosis:** the receipt is generated only after preparation succeeds.
  Existing preparation invalidates it before cache/import/build work; retained
  logs cannot establish the original interruption/failure or snapshot omission.
  Never commit or fabricate generated readiness as a substitute for building.
- **Repair:** ran the original `prepare.py scholz` at unchanged Lean 4.27.0 and
  dependency pins; real cache/import/default build passed (1,134 jobs), generating
  its receipt. The original complete `source env.sh && python3 check.py` then
  exited 0. No Scholz or Littlewood source changes were made.
- **Durable source:** added `scripts/theorem_provers/` with reviewed pin
  allowlists, source-only deployment, guarded sequential preparation, startup
  checking, Install/Start sources and publication documentation. Reuse the
  existing tested `scripts/bootstrap_lean.py`; do not duplicate its generic
  installer/guards. Reject pin drift and unknown targets, use a shared lock,
  publish receipts atomically only after full success/final rechecks, and
  validate every receipt success field. Generated receipts/caches stay outside
  Git. Preserved generated `work` at f510979 and created tracking `main` from
  the verified identical live origin/main before editing.
- **Validation:** 12 existing bootstrap and 11 new failure-path tests pass;
  shell syntax and diff checks pass. Deployed sources/allowlists match repository
  bytes exactly. Complete versioned warm Install exited 0: thesis (9,305 jobs),
  Littlewood (2,626 jobs), Scholz (1,134 jobs), then the full three-project gate.
  All three receipts were generated by real preparation at the reviewed pins.
  Build logs retain existing warnings; no new Lean declarations or axioms exist.
  Evidence: `/workspace/shared/theorem-provers/logs/scholz-repair-20261103.log`,
  `check-repair-original-20261103.log`, `install-repair-versioned-20261103.log`.
- **Publication boundary:** this validates the current container. This worker
  exposes no supported configuration/publication tools. Parent must save the
  documented Install entry and Start content without changing repositories,
  pins, secrets, grants or access settings; install, require the final gate,
  publish the prepared filesystem, and verify the gate independently in a fresh
  task without repair. No schedule, security setting or publication changed.


## 2026-11-03 — Close bootstrap review findings before publication

- **Scope:** infrastructure correction only; no Smith proof research resumed.
  Review found that bare elan toolchain proxies could select retained directory
  overrides, nested bootstrap sessions could outlive an outer timeout, and
  truncating deployment writes could leave a false-success empty checker.
- **Exact pins:** all preparation/check commands now use absolute installed
  Lean/Lake paths and an exact per-command toolchain environment. Check validates
  both binaries without proxy selection or installation. Only explicit
  preparation may install the exact official reviewed pin, rejecting custom elan
  download sources. Retained overrides and HTTP proxy configuration are preserved.
- **Owned processes:** shared preparation calls common bootstrap primitives
  directly, removing the nested timed bootstrap. Nested guarded calls elsewhere
  share the validated outer owned process group; cleanup also kills surviving
  owned descendants after their group leader exits. Real subprocess tests cover
  timeout, ignored SIGTERM, failed leaders, and an unrelated process surviving.
- **Atomic deployment:** stage/fsync complete sources, atomically replace the
  checker first, mark deployment in progress, replace remaining files and publish
  the final hash manifest. Gate rejects incomplete/mixed deployments. Preserve
  verified pin bytes even with equivalent JSON formatting; back up legacy helper
  bytes atomically, verify backups, reject later local source edits, and support
  interrupted retry. Deployed helper loading is restricted to the adjacent
  manifest-covered bootstrap source.
- **Validation:** 35 tests pass, including real process cleanup, mismatched
  inherited toolchain selectors/proxies, interrupted deployment at five boundaries,
  preserved pin formatting, corrupt backup rejection and competing helper lookup.
  Shell syntax and diff checks pass. Complete corrected warm Install exited 0:
  thesis 9,305 jobs, Littlewood 2,626, Scholz 1,134, followed by the exact-binary
  full startup gate. Deployed-source manifest verification passed; reviewed pin
  files and sibling sources remain unchanged. A read-only second source review
  found no remaining material issue.
- **Evidence:** `/workspace/shared/theorem-provers/logs/correction-tests-20261103.log`
  and `install-correction-20261103.log`. Publication remains held for the parent's
  supported editor, then an independent fresh-task gate. No configuration,
  credentials, access/security settings, schedules or Raksasa were changed.


## 2026-11-04 — Linear-time fraction validity on arbitrary binary strings

- **Scope and starting state:** the p-adic regression complexity automation,
  separate from the Smith programme. Read automation memory, AGENTS, current
  status/declarations/changes, TODO, and the 30 October literature review.
  Started clean at `f510979`; fetched and fast-forwarded to
  `038f365f89743f51f2814c48447e27e141e49160`, preserving the upstream bootstrap
  and shared theorem-prover infrastructure changes. No sibling sources,
  toolchain, dependencies, adapters or schedules changed.
- **Closed obligation:** `RationalFractionValidity.lean` proves that the Boolean
  validator accepts exactly the existing `Fraction.encode` image.
  `lastBit_iff` characterizes canonical magnitude bits; `field_iff` gives the
  exact framed-prefix language with an arbitrary retained suffix. `valid_iff`
  enforces positive denominator and positive zero sign, permits unreduced
  numerator/denominator pairs, and excludes malformed or trailing data.
  `valid_rational` covers every original canonical rational input.
- **Actual machine:** `RationalFractionValidityMachine.lean` implements the
  validator as a finite three-stack TM2, default imported. `step_cfg` identifies
  each abstract transition with one real machine step. `advance_decreases`
  proves strict descent of `3*input.length + 2*count + phaseWeight`; the count
  is stored as stack marks, not an unbounded control register. `run`,
  `outputsInTime` and `computableInPolyTime` give at most `3L+10` steps on every
  raw Boolean string of length `L`. All malformed-input branches, trailing-data
  rejection, empty-stack checks, output, input/count cleanup and control reset
  are included. No supplied parser/arithmetic runtime assumption is used.
- **Thesis comparison:** the completed component belongs to the binary-rational
  verifier ingredient of `prop:regression-np-complete`. Rechecked thesis commit
  `c700eca04c2d8a819c0403252a97134475857038`, addendum SHA-256
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`, and agenda
  SHA-256 `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
  No discrepancy or thesis correction. Accepted unreduced fractions match the
  existing evaluator; this does not assert reduced canonical rational storage.
- **Validation:** targeted build and full
  `lake build PhdThesisLean DiscreteMetricRegression` passed (9,309 jobs).
  Independent type/axiom audit checked all 42 explicit new public declarations
  plus six earlier norm/checker/certificate/hardness endpoints: 26 standard-only
  reports and 22 axiom-free. Full build: 1,241 standard-only reports and 33
  axiom-free; 555 existing warnings, none in either new module. Fourteen actual
  executions passed expected results and cleanup/reset checks. All 2,047 raw
  strings of length at most ten matched independently enumerated fraction
  encodings; three concrete parser equalities were kernel-checked. All 179
  project/adapter Lean sources passed the comment/string-aware prohibited-token
  scan; ten dependency pins and tracked sources are clean; configuration and
  toolchain unchanged; diff check passed.
- **Evidence:** `/Users/gregb/Documents/Codex/2026-11-04/advance-the-formal-proof-programme-for/work/`:
  `validity-machine-build.log`, `full-build.log`, `ValidityAudit.lean`,
  `final-axiom-audit.log`, `ValidityExamples.lean`, `examples.log`,
  `source-scan.log`, `dependency-audit.log`. Failed intermediate elaborations
  are excluded from completion evidence. Remote CI is not claimed verified.
- **Remaining obstacle:** this is a standalone single-fraction recognizer,
  not a whole-input parser or guarded composition with the norm machine.
  Retain decoded runtime dimensions and fields, check `r*(d+1)` data entries
  and `d` coefficient entries, reject oversized binary counts without unary
  expansion, and implement signed arithmetic, residual evaluation, norm
  summation and threshold comparison with charged machine composition.
  End-to-end verifier runtime, NP membership and the binary-rational hardness
  encoding bridge remain open. Counting circuits, conditional transfer,
  approximation and applications remain pending. No external SAT assumption
  is introduced or used.

## 2026-11-04 — Reduce Smith state widths to the forward maps (18:15 UTC run)

- **Question / first unfinished obligation:** establish a polynomial global
  coefficient invariant through repeated sweep pairs and diagonal stages in the
  original dense binary input length. The last single-pair bound does not
  compose to a fixed polynomial. This bounded attempt instead removes three
  independent state-growth obligations; it does not claim a global bound.
- **Checked increment:** new default-imported `SmithForwardBounds.lean` proves
  `inverse_entry_natAbs_eq_adjugate`, `inverse_natAbs_le_pow`,
  `mul_entry_natAbs_le`, `bounded_of_forward`, `bounded_of_input_forward`,
  `trace_prefix_bound` and `output_length_le_of_forward`, supported by
  `adjugate_natAbs_le_pow` and `stateWidth`. Integral inverse identities plus
  `|Uij|,|Vij| <= 2^d` imply all five matrices have magnitudes at most
  `2^((s+2)*(d+s+1))`, with `s` the original complete encoded input length.
  Complete five-matrix output is at most
  `2*(5s+10+2s²*(2((s+2)*(d+s+1)+1)+2))+5` bits. Reused the existing
  determinant bound and codec rather than duplicate generic foundations.
- **Meaning / limits:** forward-map bounds are explicit hypotheses, not a
  proved polynomial invariant of the diagonalizer. Empty/rectangular inputs,
  negative determinants, both inverses and every actual addition prefix are
  covered. Existing correctness, conditional arithmetic/encoding sizes, global
  widths and uniform machine runtime remain separate. No new algorithm,
  arithmetic-machine cost or optimizer composition is claimed; headline partial.
- **Sources:** read the latest 30 October human-literature review before
  choosing work. Reused Ji v2 (1 August 2026), artifact
  `3f80f9524d88a124a49330eb36a2acb5ed41e179`, source URLs/access dates and
  nonsingular-square/arithmetic-model comparison recorded in the Smith plan.
  No fresh external access, replay or broad daily search. Original
  Kannan–Bachem full text remains unverified under its access restriction.
  Read pinned `lean-np-hardness` codec/binary arithmetic APIs read-only.
- **Environment / repository:** read AGENTS and shared saved START; separate
  Start skill absent from all exposed catalogues and checkout skill paths.
  Sourced env.sh and passed the published check.py gate without installation.
  Verified repository ID 1307230856, public origin, clean `work` and identical
  live main at `b1d0934330b861ceb7ee85d53cae8f11708c2b19`; preserved work and
  created tracking main after ancestry verification. Pins and all ten
  dependency HEADs/tracked sources remain unchanged. No user machine accessed.
- **Attempts / commands:** guarded exact-binary Lean checks, then
  `lake build PhdThesisLean.SmithForwardBounds` (3,212 jobs) and
  `lake build PhdThesisLean DiscreteMetricRegression` (9,311 jobs) passed.
  Repaired unavailable size/sum API spellings and one empty-matrix example
  without changing mathematical hypotheses. Seven kernel cases pass.
  Independent import/type/#print-axioms audit: nine new declarations and six
  prior correctness/optimizer endpoints, fourteen standard-only and one
  axiom-free. All 1,315 full-build axiom reports pass; no new warnings.
  Prohibited-token scan passes all 181 project/adapter Lean sources.
  Final complete startup/pin/dependency gate and diff checks also pass.
  Evidence: ignored `.research/smith-forward-bounds-2026-11-04/` build,
  audit, source-scan and runtime-gate logs. Failed checks are not evidence.
- **Next / stopping point:** prove a uniform polynomial forward-map invariant
  across the actual repeated sweeps and diagonal stages, or select a controlled
  reduction with such an invariant. Then prove actual binary arithmetic and
  structural machine costs and optimizer composition. This run stops at one
  audited conditional increment; no schedules/configuration changed, and the
  coordinator must arrange any Raksasa fast-forward separately.


## 2026-11-05 — Linear-time signed comparison for the rational verifier

- **Scope and starting state:** the p-adic regression complexity automation.
  Read its memory, AGENTS, current theorem status/declarations/working tree,
  TODO and the 30 October literature review. Started clean at `b4da47e`;
  fetched and fast-forwarded to `27a65ca`, preserving the latest Smith sweep
  and forward-transformation bounds. No thesis/sibling sources, toolchain,
  dependency pins, adapters or schedules changed; unrelated thesis working
  changes were left intact.
- **Closed obligation:** `SignedIntegerComparison.lean` implements comparison
  of two concatenated existing `SmithEncoding.encodeInt` words. `field_run`
  proves frame parsing and magnitude retention; `scan_run` compares aligned
  bits and handles signed order. `run` proves exactly
  `3(a+b)+max(a,b)+9` actual TM2 transitions for magnitude widths `a,b`.
  `outputsInTime` and `computableInPolyTime` give at most `2L+1` steps in
  complete signed/framed input bits. The input and every private stack are
  empty at halt and finite control is reset. Zero, equal values, all four
  sign combinations, negative order reversal and unequal widths are covered.
  The contract is encoded integer pairs, not arbitrary raw-string validation.
- **Thesis connection:** `RationalThresholdComparison.lean` supplies
  `fraction_answer_correct` and `loss_answer_correct` for the existing
  unreduced evaluator. `lossComparisonOutputsInTime` consumes the **already
  computed, serialized cross-products** and takes at most
  `16*size(p)*S³ + 24*size(p)*S² + 8*(size(p)+3)*S + 17` actual steps in original
  combined input/certificate length `S`. This derives a machine-time bound
  from the previous width theorem, not a unit-cost arithmetic estimate.
  Constructing/serializing the products is explicitly outside that theorem.
- **Statement comparison:** the result closes the signed comparison operation
  in `prop:regression-np-complete`, not the entire verifier. Rechecked thesis
  commit `c700eca04c2d8a819c0403252a97134475857038`, addendum SHA-256
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`, and agenda
  SHA-256 `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
  No discrepancy, thesis correction or external SAT-counter assumption.
- **Validation:** targeted build and full
  `lake build PhdThesisLean DiscreteMetricRegression` pass (9,313 jobs).
  Independent type/axiom audit: all 39 new public declarations plus six
  earlier endpoints; 28 standard-only reports and 17 axiom-free. Full build:
  1,289 standard-only reports and 38 axiom-free, 551 existing warnings,
  none in the new source modules. Twelve named machine executions, all
  4,225 signed pairs in `[-32,32]²`, and five fraction cross-product executions
  pass output, exact runtime, cleanup and reset checks; three concrete
  comparisons are kernel-checked. The example file has two unused-simp
  advisories. All 183 project/adapter Lean sources pass the comment/string-aware
  prohibited-token scan; ten dependency pins/tracked sources are clean;
  configuration/toolchain unchanged; diff check passes.
- **Evidence:** `/Users/gregb/Documents/Codex/2026-11-05/advance-the-formal-proof-programme-for/work/`:
  `comparison-build.log`, `full-build.log`, `ComparisonAudit.lean`,
  `final-axiom-audit.log`, `ComparisonExamples.lean`, `examples.log`,
  `source-scan.log`, `dependency-audit.log`. Failed intermediate elaborations
  are excluded from completion evidence. Remote CI is not claimed verified.
- **Remaining obstacle:** whole-input/certificate parsing with retained
  dimensions/fields, count/structure rejection and bounded handling of huge
  binary counts; finite-machine signed addition/subtraction and multiplication;
  residual/loss evaluation; cross-product construction/serialization and
  complete machine composition. Then NP membership and the checked
  binary-rational hardness bridge. Counting circuits, conditional transfer,
  approximation and applications remain pending. Reuse the completed
  comparison and norm machines; do not count them again as the full verifier.


## 2026-11-06 — Quadratic finite-machine multiplication of binary magnitudes

- **Scope and starting state:** the p-adic regression complexity automation.
  Read its previous-run memory, AGENTS, theorem status, declarations, working
  tree, TODO and the 30 October literature review. Started clean at `51581cc`;
  fetched/fast-forwarded to `7ad6db7`, preserving the Smith trace-count work.
  The review was reused as local context; no fresh literature search or
  external artifact replay is claimed. No thesis/sibling sources, adapters,
  toolchain, dependency pins or schedules changed.
- **Closed obligation:** `BinaryMultiplication.lean` gives a concrete finite
  six-stack TM2 computing the canonical product of two variable binary natural
  magnitudes. `horner_encode` proves the arithmetic identity; `add_run` proves
  finite-carry addition while retaining the factor; `round_run` charges shifts
  and both restoration passes. `loop_run` and `run` prove exact execution,
  including input routing, empty-stack checks and final factor draining.
  All non-output stacks are empty and control reset. Zero in either position,
  unequal widths and arbitrary carries are covered.
- **Actual runtime:** `next_size`, `loopTime_le` and `runtime_le` establish
  `6(L+1)²+12(L+1)` TM2 transitions, with `L=size(m)+size(n)` in the library
  `PairEncoding` over `Sum Bool Bool`. Each symbol carries a side tag and a
  payload bit. `outputsInTime` and `computableInPolyTime` expose this actual
  execution bound with no supplied arithmetic/runtime premise or unbounded
  integer register. `output_length_le` bounds the canonical Boolean output
  by `L` bits. Signed/framed and rational multiplication are not yet composed.
- **Thesis comparison:** this closes the natural-magnitude multiplication
  ingredient in the rational-arithmetic sentence of
  `prop:regression-np-complete`; the proposition remains Partial. Checked
  unchanged thesis commit `c700eca04c2d8a819c0403252a97134475857038`, addendum
  SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`,
  and agenda SHA-256
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
  No discrepancy, thesis correction or external SAT-counter assumption.
- **Validation:** warning-free targeted elaboration and full default/prototype
  `lake build PhdThesisLean DiscreteMetricRegression` pass (9,315 jobs).
  Independent import/type/axiom audit of all 43 explicit public declarations
  plus seven prior endpoints: 38 standard-only and 12 axiom-free reports.
  Full build: 1,297 standard-only and 38 axiom-free reports; 555 existing
  warnings, none in the new module. Twelve named machine executions, all
  1,089 pairs in `[0,32]²` and three kernel-evaluated concrete machine examples
  pass output, exact steps, quadratic bound, cleanup and reset checks.
  Cases include zero, powers of two, 128-bit carry chains and 129-bit operands.
  All 185 project/adapter sources pass the comment/string-aware prohibited-token
  scan. All ten dependency pins and tracked sources are unchanged; diff check
  passes. Remote CI is not claimed verified.
- **Evidence:** `/Users/gregb/Documents/Codex/2026-11-06/advance-the-formal-proof-programme-for/work/`:
  `full-build.log`, `MultiplicationAudit.lean`, `final-axiom-audit.log`,
  `MultiplicationExamples.lean`, `examples.log`, `source-scan.log` and
  `dependency-audit.log`. Failed intermediate elaborations are not completion
  evidence. The module is imported by the default library; theorem status and
  TODO record the completed component and remaining interfaces.
- **Next obligation:** compose this multiplier with sign/frame extraction,
  zero-sign handling and serialization on the original signed integer words;
  implement signed addition/subtraction and rational operations. Whole-input
  and certificate validation with runtime dimensions/counts, residual/loss
  traversal, cross-products and full verifier composition remain open. Then
  NP membership and the checked binary-rational hardness bridge. The later
  unique-extension linear threshold circuits, conditional transfer, uniform
  sampling and applications remain pending. Do not repeat the magnitude
  multiplier or count it as an end-to-end rational verifier.


## 2026-11-07 — signed binary multiplication for the rational verifier

- **Starting state:** clean `main` at
  `0acae9a132c8a5fad41e3b013d3eed743a8e4bdd`; `git fetch origin` found no newer
  upstream commit. Read the automation memory, AGENTS, current declarations,
  status, TODO and working-tree state. Reused the 30 October literature review;
  it is eight days old and largely concerns the separate Smith programme. No
  fresh literature search or external-counter compatibility audit was done.
- **Specification:** thesis `complexity-regimes/eth-addendum.tex`, rational
  arithmetic sentence of `prop:regression-np-complete`, and the 28 October
  agenda. Thesis commit `c700eca04c2d8a819c0403252a97134475857038`; addendum
  SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`;
  agenda SHA-256
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
  These hashes are unchanged. No mathematical discrepancy or thesis edit.
  Unrelated thesis Makefile/thesis.tex/ornament changes were preserved. No
  schedule, sibling repository, dependency, toolchain or adapter source changed.
- **Closed obligation:** `SignedIntegerMultiplication.computableInPolyTime`
  implements multiplication on two concatenated original signed/framed Boolean
  integer words, returning exactly `SmithEncoding.encodeInt (a*b)`. Its finite
  machine includes sign/frame extraction, existing variable-magnitude
  multiplication, sign retention, canonical zero-sign handling, serialization,
  transfers, cleanup and reset. There is no arithmetic-cost or runtime premise.
  This covers encoded pairs, not arbitrary malformed-string rejection.
- **Proof details:** `SignedMultiplicationRouting.Prepare` (namespace
  `SignedIntegerMultiplication.Prepare`) has exact runtime `3(u+v)+10` and bound
  `2L+2`, where `L=2(u+v)+4` counts all original Boolean input bits.
  `SignedMultiplicationAssembly` proves exact `3w+4` output assembly, equivalent
  to `3T+1` in tagged input length `T=w+1`. The sign is gated by nonempty
  canonical magnitude; zero is positive even with a negative supplied flag.
  `fieldsComputableInPolyTime` uses the proved pair-retaining adapter, and
  `serializedComputableInPolyTime` uses actual sequential composition.
  `product_sign` and `assemble_multiply_prepare` identify the signed product;
  `output_length_le` bounds the framed result by `L`. The composed runtime is
  polynomial; no tight degree is asserted for the adapters' polynomial.
- **Validation:** warning-free targeted build; full
  `lake build PhdThesisLean DiscreteMetricRegression` passes (9,318 jobs).
  Independent type/axiom audit of all 59 new explicit public declarations and
  eight earlier endpoints: 42 standard-only and 25 axiom-free reports. The full
  build has 1,306 standard-only and 38 axiom-free reports; its 555 warnings are
  in existing modules. Twelve named actual executions, including 128-bit carry
  chains and 129-bit unequal operands, and all 1,089 pairs in `[-16,16]²` pass
  three-phase output and routing/assembly exact-runtime/cleanup/reset checks.
  The negative-zero assembly flag and three kernel-reduced examples also pass.
  Phase tests use concrete machines; generic adapter transfers are established
  by the composition theorem. All 188 project/adapter sources pass the
  comment/string-aware forbidden-token scan. Ten dependency pins and tracked
  source trees are unchanged and clean; `git diff --check` passes.
- **Evidence:**
  `/Users/gregb/Documents/Codex/2026-11-07/advance-the-formal-proof-programme-for/work/`:
  `signed-build.log`, `full-build.log`, `SignedMultiplicationAudit.lean`,
  `final-axiom-audit.log`, `SignedMultiplicationExamples.lean`, `examples.log`,
  `validation-summary.log`, `source-scan.log` and `dependency-audit.log`.
  Failed intermediate elaborations are excluded. The default library imports
  the completed module; THEOREM_STATUS and TODO record its precise boundary.
- **Next obligation:** implement signed addition/subtraction and compose
  rational field operations with the now-complete signed multiplier. The
  runtime-dimension whole-input/certificate parser, residual/loss traversal,
  cross-product routing and complete verifier composition remain open. Then
  prove NP membership and the binary-rational hardness bridge. Unique-extension
  linear threshold circuits, conditional transfer, sampling and applications
  remain pending. No SAT-counter assumption was introduced or audited, and
  this increment makes no ETH-refutation or NP-completeness claim.

## 2026-11-08 — fraction multiplication and complete fraction comparison

- **Starting state:** clean `main` at
  `41345e663660507f52eaf592562cbc918dbb0b11`; fetched and fast-forwarded to
  `6e3a6ac23937af7c15aba177e508ba8441971fd7`, retaining the new human-literature
  review and theorem-prover restore changes. Read automation memory, AGENTS,
  status, TODO, current declarations and working-tree state before choosing the
  obligation. Reused the 6 November literature review, whose scope is largely
  the separate Smith programme. No fresh literature search was claimed.
- **Specification:** multiplication and comparison in the rational-arithmetic
  sentence of thesis `prop:regression-np-complete`, plus the 28 October agenda.
  Thesis commit `c700eca04c2d8a819c0403252a97134475857038`; addendum SHA-256
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`;
  agenda SHA-256
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
  Both remain unchanged. No mathematical discrepancy or thesis correction.
  Existing thesis Makefile/thesis.tex/ornament work was preserved. No sibling,
  dependency, adapter, toolchain or automation schedule changed.
- **Closed obligations:** `RationalArithmetic.multiplicationComputableInPolyTime`
  computes the exact unreduced fraction product from two concatenated original
  Boolean fraction encodings. `comparisonComputableInPolyTime` computes both
  signed cross-products, serializes them and executes signed comparison. It no
  longer requires supplied cross-products. The input domain is encoded pairs
  with positive denominators, allowing unreduced fractions, zero and arbitrary
  numerator signs; arbitrary-string rejection is not included.
- **Actual runtime:** the four-field router has exactly `2L+10` TM2 transitions
  in full original input bits. The assembler has input length plus retained
  output length plus two transitions, at most `2T+2`. Both use finite control
  and clear all private/input stacks. The checked pair and sequential adapters
  charge both signed multipliers, preservation, transfers, assembly and final
  comparison. No arithmetic-cost premise or tight composed degree is asserted.
  `multiplication_length_le` and `crossProducts_length_le` bound serialized
  output by original input length. `loss_input_length_le` bounds the final
  comparison input by `4W+6` in original combined input/certificate bits `S`,
  where `W` is the earlier explicit cubic width. `lossComparisonTime` composes
  the actual machine polynomial with this bound;
  `boundedLossComparisonOutputsInTime` proves that runtime (positive row count).
  The **already evaluated and serialized loss fraction** is still supplied.
- **Semantics and scope:** `assemble_mul`, `assemble_crossProducts`, the value
  correctness theorems and `loss_answer_correct` identify the exact fraction
  representation, rational operations and thesis threshold. This closes two
  arithmetic components, not the complete verifier or NP membership. Semantic
  existence, certificate size and existing hardness retain their separate
  audited statuses. No external SAT-counter hypothesis was introduced, used
  or audited; no ETH-refutation claim follows.
- **Validation:** targeted build and full
  `lake build PhdThesisLean DiscreteMetricRegression` pass (9,321 jobs).
  Independent type/axiom audit of 84 new explicit public declarations and nine
  earlier endpoints: 70 standard-only and 23 axiom-free reports. Full build:
  1,317 standard-only and 38 axiom-free reports; 555 existing warnings, none
  in the three new modules. Ten named executions including 129-bit fields,
  and all 1,296 fraction pairs with numerators `[-4,4]` and denominators `[1,4]`,
  pass both operation modes and routing/assembly exact steps, bounds, cleanup
  and reset. Three kernel-reduced routing/assembly examples pass. Executions
  cover the concrete phases; the composition proof covers adapter transfers.
  All 191 project/adapter sources pass the prohibited-token scan. All ten
  dependency revisions and tracked sources match pins; configuration unchanged.
  Failed intermediate diagnostics are excluded from validation evidence.
- **Evidence:**
  `/Users/gregb/Documents/Codex/2026-11-08/advance-the-formal-proof-programme-for/work/`:
  `arithmetic-build.log`, `full-build.log`, `RationalArithmeticAudit.lean`,
  `final-axiom-audit.log`, `RationalArithmeticExamples.lean`, `examples.log`,
  `source-scan.log`, `dependency-audit.log`, `validation-summary.log`.
  The default library imports the new module; THEOREM_STATUS and TODO record
  completed obligations and the remaining boundary. Remote CI was not checked.
- **Next obligation:** signed addition/subtraction, then fraction
  addition/subtraction and full residual/loss traversal. Reuse the completed
  multiplication, norm and comparison machines. Runtime-dimension parsing must
  retain fields, verify data/certificate counts and reject oversized binary
  counts without exponential unary expansion. Compose the whole verifier,
  then NP membership and the binary-rational hardness bridge. Linear
  unique-extension threshold circuits, conditional algorithm transfer,
  sampling and compiler applications remain pending.

## 2026-11-08 — Smith pivot minors and cleared-target forward bounds

- **Question and first open target:** one fixed polynomial `P(s)` must bound
  both forward maps at every addition prefix of the actual `decomposeTrace`,
  uniformly for singular, rectangular and empty dense inputs of original
  encoded length `s`. The existing conditional state/output/count theorems do
  not prove it. Investigated a determinantal-numerator invariant instead of
  repeating the compounding sweep-width estimate.
- **Checked increment:** `SmithPivotMinors.gcdTrace_prefix_minors` preserves
  selected `S,S` and mixed `S,U` minors at every Euclidean addition prefix.
  `pivot_target_numerators`, `reduceRows_target_numerators` and
  `reduceCols_target_numerators` identify signed-gcd times each cleared target
  entry with its incoming 2-by-2 minor, for both actual reduction branches and
  orientations. Scaled bounds retain the gcd divisor. With selected height
  `H`, source row height `K` and map height `F`, a nonzero pair's target heights
  are at most `2HK` and `2HF`. From identity maps the target forward coefficients
  satisfy `gcd(a,b)*abs(u) <= max(abs(a),abs(b))`; the dense specialization
  bounds them by `2^s` and `s+1` magnitude bits, including the all-zero pair.
  This controls only a completed pair's cleared target row. Input remains unary
  dimensions plus signed/framed row-major binary entries; output remains five
  framed dense matrices with both inverses. No new serializer/machine cost.
- **Substantive obstacle:** `fixed_column_shear t` checks a fixed rank-one
  `2 x 1` input `[[1],[0]]` unchanged by `[row 0 1 t]`, with all integral inverse
  identities and `U[0,1]=t`. Thus transformed entries/minors alone do not bound
  forward maps for unrestricted traces. This is not an execution family or
  lower bound for the computed diagonalizer. Its pivot rows still require a
  controller-specific invariant or a controlled-growth replacement. Global
  widths, actual uniform machines, full output costs and optimizer composition
  remain open; `thm:max-polytime` remains Partial.
- **Literature:** read the current 6 November weekly review at `97e2cc2` before
  selecting work. Reused its 6 November external-access record for Ji
  `2607.22524v2` (1 August, artifact `3f80f9524d88a124a49330eb36a2acb5ed41e179`),
  whose square nonsingular arithmetic scope does not supply this invariant.
  Full source URLs/versions and Kannan–Bachem full-text/access and partial-search
  limits are retained in the dated Smith-plan entry. No fresh external access,
  broad daily search, external replay, copied code or new dependency is claimed.
  Inspected pinned `lean-np-hardness` encoding and binary-machine APIs read-only;
  no generic foundation or completed scalar machine was duplicated.
- **Runtime and repository:** supported startup completed in the selected
  saved theorem-provers runtime, native config/version recorded in the plan.
  The coordinator verified selector mapping and absence of thesis overlap.
  Read AGENTS and shared START (no separate exposed Start skill). The complete
  startup, post-fetch and final readiness gates passed for all three projects,
  including Scholz. No repair, installation, receipt fabrication, pin upgrade,
  configuration/schedule change, publication or user-machine access. Verified
  clean authorized origin at `355327ef8f45a57c3dc391609ebf6c5240a3fd7e`, fetched
  identical main, preserved generated `work` and created tracking `main`.
- **Validation:** saved guarded runner with absolute Lean/Lake 4.35.0 and two
  threads passed targeted build (3,203 jobs) and full
  `lake build PhdThesisLean DiscreteMetricRegression` (9,322 jobs). New module
  has no warnings; 22/555 existing targeted/full warnings are replayed. A
  separate Lean process by this same worker, not another person or agent,
  checks all ten new declarations and eight existing correctness/optimizer/
  prefix/empty endpoints: 18 standard-only axiom reports, no warnings/errors.
  All 1,365 full-build reports pass (38 axiom-free). Eleven kernel specializations
  cover signed gcds, temporary swap, exact division, zero seeding/all-zero,
  rank deficiency, transposed rectangular forward-map orientation, three empty/missing guards
  and the parametric obstruction. All 192 project/adapter Lean sources pass
  the comment/string-aware prohibited-token scan; diff checks pass. Failed
  intermediate proof scripts and their diagnostics are excluded as evidence.
- **Evidence and next step:** ignored `.research/smith-minors-2026-11-08/`
  retains guarded runner, targeted/full logs, separate `Audit.lean`/log, scanner
  and final gate. Prove bounded pivot-row representatives through actual mixed
  sweeps/stages, or verify a replacement; do not repeat the unrestricted minor
  inference. Reuse the conditional inverse/output/count reductions afterward.
  Stop at this coherent audited local increment; the coordinator handles safe
  Raksasa synchronization and keeps its old thesis schedule paused.


## 2026-11-09 — linear-time binary magnitude subtraction

- **Scope and starting state:** continued the user-requested rational-verifier
  programme in this repository. Started clean at `355327e`; fetched and
  fast-forwarded to `f72229f`, preserving the Smith pivot-minor increment.
  Read automation memory, AGENTS, current declarations/status/TODO and the
  6 November human-literature review. That review mainly concerns Smith growth;
  no fresh literature search or external-counter verification is claimed.
  The `/workspace` bootstrap instructions concern the separate isolated cloud
  setup; this run used the existing macOS checkout and its pinned Lean 4.35.0.
- **Completed obligation:** added default-imported `BinarySubtraction.lean` and
  `BinarySubtractionMachine.lean`. `BinarySubtraction.Machine.run` computes
  natural subtraction with a concrete three-stack finite TM2 in exactly
  `2L+2` transitions. `outputsInTime` and `computableInPolyTime` package the
  actual execution without an arithmetic-cost or runtime premise. The machine
  propagates one Boolean borrow, then either discards an underflow result or
  removes high zeros while reversing the output. Empty zero, either empty
  operand, equality, unequal widths and arbitrarily long borrow chains are
  included. Every discarded bit, both exhaustion transitions, cleanup and
  state reset are charged.
- **Encoding boundary:** `L=max(size(m),size(n))` counts all symbols of the
  library `BinaryNatPair.finEncoding`, over `Option Bool × Option Bool`.
  These are aligned binary magnitudes. This is not concatenated signed/framed
  Boolean input, an alignment/router theorem, or malformed-string rejection.
  `subtract_identity` proves the exact positional invariant;
  `subtract_borrow` identifies underflow; `subtract_encode` proves arithmetic
  correctness; `pushBit_encode` proves canonical normalization; and
  `output_length_le` bounds the result by the full input length.
- **Thesis comparison:** the component supplies magnitude subtraction needed
  for opposite-sign addition in the rational-arithmetic sentence of
  `prop:regression-np-complete`. The thesis remains at
  `c700eca04c2d8a819c0403252a97134475857038`; addendum SHA-256 remains
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`;
  agenda SHA-256 remains
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
  No discrepancy or mathematical claim change was needed. Semantic witnesses,
  certificate size, machine components, full verifier runtime and NP results
  remain separately audited. No external SAT hypothesis was used.
- **Validation:** warning-free targeted new-module build; full
  `lake build PhdThesisLean DiscreteMetricRegression` passed (9,324 jobs).
  Independent type/axiom audit: all 43 new explicit public declarations and
  seven prior verifier/certificate/hardness endpoints, with 35 standard-only
  reports and 15 axiom-free reports. Full-build axiom reports: 1,336
  standard-only and 38 axiom-free; 555 existing warnings, none new. Twelve
  named machine executions, including 1,025-bit operands, and every one of
  the 4,225 pairs in `[0,64]^2` pass output, exact steps, scratch cleanup,
  state reset, output width and borrow classification. Three concrete machine
  examples reduce in the kernel. The imported well-founded zipper does not
  reduce directly in those examples, so they use literal aligned input;
  general encoding correctness remains part of the audited theorem.
  All 194 project/adapter Lean sources pass the comment/string-aware
  prohibited-token scan. All ten dependency pins and tracked sources are
  clean; toolchain/Lake configuration and adapters are unchanged. Failed
  intermediate diagnostics are excluded from validation evidence.
- **Evidence:** `/Users/gregb/Documents/Codex/2026-11-09/advance-the-formal-proof-programme-for/work/`:
  `subtraction-build.log`, `full-build.log`, `SubtractionAudit.lean`,
  `final-axiom-audit.log`, `SubtractionExamples.lean`, `examples.log`,
  `source-scan.log`, `dependency-audit.log`, `validation-summary.log`.
- **Next:** implement actual sign/frame extraction and aligned-input routing,
  choose addition or correctly ordered subtraction, then serialize the signed
  result with canonical zero. Compose fraction addition/subtraction and full
  residual/loss traversal with the existing multiplication, norm and comparison
  machines. Runtime-dimension parsing with bounded count rejection, complete
  verifier composition, NP membership and the rational hardness-encoding bridge
  remain open, followed by the separate conditional counting/sampling programme.
- **Preservation and version control:** updated THEOREM_STATUS and TODO;
  commit/push and final remote parity are recorded in automation memory. No
  thesis, sibling, dependency, adapter or schedule edits. Existing thesis
  Makefile/thesis.tex/ornaments work was preserved. Remote CI is not checked;
  the validation reported above is local.

## 10 November 2026 (Sydney): signed addition and subtraction on original binary words

- **Scope and starting state:** read AGENTS, THEOREM_STATUS, TODO, current
  declarations and changes, the previous automation record, and the 6 November
  human-literature checkpoint. Started clean at `a6aff98`; fetched and
  fast-forwarded to `daa9abd`, preserving the new Smith linear-bound work.
  Used the installed macOS Lean 4.35.0 toolchain. No fresh literature search or
  external SAT formalisation audit is claimed.
- **Completed obligation:** added default-imported `SignedAdditionBits.lean`
  and `SignedIntegerAddition.lean`. `additionComputableInPolyTime` and
  `subtractionComputableInPolyTime` compute signed integer sum/difference from
  two concatenated original `SmithEncoding.encodeInt` words to one word in the
  same format. The concrete six-stack finite TM2 includes sign/frame parsing,
  magnitude comparison with all digits saved, recovery, finite carry/borrow,
  high-zero removal, sign selection, output framing, scratch cleanup and reset.
  The second sign flip selects subtraction without changing the input format.
  All signs, empty zero magnitudes, exact cancellation, unequal widths and
  arbitrary carry/borrow chains are covered. Negative zero is never output.
- **Actual runtime and width:** `run` proves the exact transition count
  `4(u+v)+2 max(u,v)+length(w)+size(value(w))+14` for input magnitude widths
  `u,v` and raw arithmetic bits `w`. `runtime_le` and `outputsInTime` bound it
  by `4L` in complete Boolean source length `L=2(u+v)+4`.
  `output_length_le` bounds the full signed/framed result by `L`.
  No arithmetic-cost or runtime premise, unbounded machine register, or
  uncharged adapter/transfer is used. Contract: encoded integer pairs; this
  does not establish arbitrary malformed-input rejection or rational evaluation.
- **Thesis correspondence:** this closes signed addition/subtraction within
  the rational-arithmetic sentence of `prop:regression-np-complete`, which
  remains Partial. Thesis commit `c700eca04c2d8a819c0403252a97134475857038`,
  addendum SHA-256
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`, and
  agenda SHA-256
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`
  are unchanged. No discrepancy or thesis mathematical correction was needed.
  Semantic existence, certificate size, machine components, whole verifier
  runtime and NP results remain separate. No external SAT assumption was used.
- **Validation:** targeted new-module build and full
  `lake build PhdThesisLean DiscreteMetricRegression` pass (9,327 jobs).
  Independent type/axiom audit: 58 new explicit public declarations and seven
  previous verifier/certificate/hardness endpoints, with 43 standard-only and
  22 axiom-free reports. Full build: 1,361 standard-only and 38 axiom-free
  reports; 555 pre-existing warnings, none in the new modules. Sixteen named
  pairs run under both operation modes (including 1,025-bit operands), plus
  all 8,450 operations in `[-32,32]^2`, pass exact steps, `4L` bound, output,
  scratch cleanup, state reset and result-width checks. Four kernel-reduced
  executions use literal step counts because `Nat.size` does not reduce in
  those test expressions; general proofs and executable checks retain the
  actual formula. All 197 project/adapter sources pass the prohibited-token
  scan. Ten dependency pins/tracked trees are clean; toolchain, Lake settings
  and adapters unchanged. Failed intermediate diagnostics are not evidence.
- **Evidence:** `/Users/gregb/Documents/Codex/2026-11-10/advance-the-formal-proof-programme-for/work/`:
  `add-build.log`, `full-build.log`, `SignedAdditionAudit.lean`,
  `final-axiom-audit.log`, `SignedAdditionExamples.lean`, `examples.log`,
  `source-scan.log`, `dependency-audit.log`, `validation-summary.log`.
- **Next:** compose fraction addition/subtraction using the completed signed
  arithmetic and existing fraction routing/multiplication; then full residual
  evaluation, rational norms, loss accumulation and serialization. Still needed:
  uniform runtime-dimension input/certificate parsing retaining fields and
  rejecting oversized counts without unary expansion, whole verifier runtime,
  NP membership and the binary-rational hardness bridge. Counting-preserving
  linear-size circuits, conditional counting transfers, sampling and the three
  applications remain pending.
- **Preservation and version control:** updated THEOREM_STATUS and TODO.
  Commit/push, clean committed-tree build and final remote parity are recorded
  in automation memory. No thesis, sibling, dependency, adapter or schedule
  edits; thesis Makefile/thesis.tex/ornaments work preserved. All verification
  above is local; remote CI status is reported separately if checked.


## 2026-11-11 — Fraction addition and subtraction on original binary words

- **Starting state:** clean `main` at `10437b36ffb6d8292409ad9ac0b2d6709d2d564e`;
  fetched origin and confirmed parity before choosing work. Read AGENTS, current
  status/TODO/declarations and working changes, prior automation memory, thesis
  agenda/addendum and the 6 November literature record. The latter concerned
  Smith bounds; no new literature search is claimed. Used installed macOS
  Lean 4.35.0; the `/workspace` cloud bootstrap instructions do not describe
  this environment. Existing theorem-prover setup and pins were preserved.
- **Completed:** `RationalAdditionRouting.lean` and
  `RationalAdditionMachine.lean`, imported by the default library.
  `RationalAddition.additionComputableInPolyTime` and
  `subtractionComputableInPolyTime` compute exactly the existing unreduced
  `Fraction.add`/`Fraction.sub` from original Boolean fraction pairs.
  `numerator_eq`, `denominator_eq`, `assemble_operation` and `value_correct`
  establish stored-field, serialization and rational-value correspondence.
- **Actual finite-machine computation:** duplicate the complete source, compute
  numerator cross-products and signed sum/difference on the first copy, route
  and project denominator fields on the second, multiply those denominators,
  retain both results with checked pair adapters and serialize the fraction.
  All three products, signed arithmetic, data retention and pair/sequential
  transfers have actual machine-time bounds. No arithmetic-cost premise, gcd
  call, unbounded register or uncharged transfer is introduced. The composed
  polynomial is supplied by checked machine composition; no tight degree is
  claimed. `Copy.run` takes exactly `3L+3`; `Right.run` takes `u+2v+2`, at most
  `2(u+v)+2`. Both reset control and empty scratch/input. Output length is at
  most `2L`. All numerator signs, zero, cancellation, unreduced fractions and
  unequal fields are included; malformed words remain outside the contract.
- **Thesis comparison:** rational addition/subtraction within the
  rational-arithmetic sentence of `prop:regression-np-complete`. Thesis remains
  at `c700eca04c2d8a819c0403252a97134475857038`; addendum SHA-256
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`
  and agenda SHA-256
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`
  are unchanged. No discrepancy, thesis correction or external SAT hypothesis.
  This is a completed machine component; the whole proposition stays Partial.
- **Validation:** targeted build and full
  `lake build PhdThesisLean DiscreteMetricRegression` pass (9,329 jobs).
  Independent audit: 41 new explicit public declarations and seven earlier
  endpoints, 39 standard-only and nine axiom-free reports. Full build: 1,370
  standard-only and 38 axiom-free reports, 555 existing warnings, none new.
  All 2,592 operations on 1,296 small fraction pairs, ten named pairs under both
  modes (including 129-bit fields), and five kernel copy/projection executions
  pass. Concrete phases execute actual arithmetic, copying, projection and
  serialization; composition proofs cover the adapters. Checks include exact
  copy/projection counts, cleanup/reset, exact arithmetic output/value and
  `2L` width. All 199 project/adapter Lean sources pass the prohibited-token
  scan; ten pinned dependencies have matching HEADs and clean tracked trees.
  Toolchain/Lake configuration and adapters unchanged. Failed intermediate
  elaboration and diagnostic logs are not counted as evidence.
- **Evidence:** `/Users/gregb/Documents/Codex/2026-11-11/advance-the-formal-proof-programme-for/work/`:
  `addition-build.log`, `full-build.log`, `RationalAdditionAudit.lean`,
  `final-axiom-audit.log`, `RationalAdditionExamples.lean`, `examples.log`,
  `source-scan.log`, `dependency-audit.log`, `validation-summary.log`.
- **Remaining:** runtime-dimension whole-input/certificate parser retaining
  source fields, dimension/count/structure checks and bounded rejection of
  oversized binary counts; full residual/loss traversal, accumulation and
  serialization; complete verifier runtime; NP membership and a checked
  binary-rational hardness bridge. Linear unique-extension threshold circuits,
  conditional counting transfers, sampling and all three applications remain
  separate and pending. Next reuse the completed arithmetic/norm/comparison
  machines instead of repeating component work.
- **Preservation/version control:** updated THEOREM_STATUS and TODO. No thesis,
  sibling, dependency, adapter or schedule edits. Commit/push and final remote
  parity are recorded in automation memory; remote CI is not claimed here.


## 2026-11-12 — Polynomial-time repeated fraction summation

- **Starting state:** clean `main` at `149343d3d9224025a347fad09f1343e094ec17bd`;
  fetched origin and confirmed parity before choosing the obligation, and
  checked again before committing. Read automation memory, AGENTS, current
  declarations/status/TODO/working changes, thesis agenda/addendum, and the
  6 November literature checkpoint (mainly Smith; no new literature search).
  Used installed macOS Lean 4.35.0. No theorem-prover setup or dependency change.
- **Completed:** default-imported `RationalSumEncoding.lean`,
  `RationalSumMachine.lean` and `RationalSum.lean`.
  `RationalSum.computableInPolyTime` computes the exact unreduced left fold from
  an initial fraction and a runtime-length list; `sumComputableInPolyTime`
  specializes to the existing evaluator's sum from zero. The internal wire
  retains each original Boolean fraction word with an `Option Bool` delimiter;
  all source bits, frames, signs, delimiters and the initial fraction are charged.
  It is not the original binary-counted regression record.
- **Actual execution:** the controller consumes one list fraction per cycle,
  retains the untouched tail, calls the previously proved binary addition machine,
  restores the exact result and its delimiter, then continues. `body_run` proves
  preservation through the embedded machine; `iteration_cycle` bounds a cycle
  by `P(u+v)+2(u+v)+2w+6`. `exit_run` uses `2u+3` transitions, including
  output, exhaustion, cleanup and reset. All control/alphabets/stacks are finite.
  No arithmetic-cost/runtime premise, unbounded register or uncharged transfer.
- **Size and complete-loop runtime:** `budget_step`, `prefix_bounded` and
  `budget_le_length` bound all accumulator fields by an additive budget in the
  original serialized length L. `run_bounded`/`time_eval` prove total actual
  time `(L+1)*(P(8L+6)+24L+24)` with P the proved addition-machine polynomial;
  output length is at most `4L+3`. No tight composed degree is claimed. Empty
  lists, zero, signs, cancellation, repetitions and unequal widths are covered.
- **Regression specialization:** `lossOutputsInTime` outputs the evaluator's
  exact stored loss fraction from its already serialized norm list.
  `loss_input_length_le` bounds that list by `6+S*(4Q+4)`, where S is original
  combined input/certificate bits and `Q=size(p)*(S+1)*(2S+1)+1`.
  `boundedLossOutputsInTime` composes this cubic with the actual loop polynomial.
  It does not compute residuals or produce that norm list. Whole-input malformed
  rejection and whole-verifier composition remain outside the contract.
- **Thesis correspondence:** repeated summation in the rational-arithmetic
  sentence of `prop:regression-np-complete`; the proposition remains Partial.
  Thesis commit `c700eca04c2d8a819c0403252a97134475857038`, addendum SHA-256
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`, agenda SHA-256
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` unchanged.
  No discrepancy, thesis correction or external SAT assumption.
- **Validation:** full `lake build PhdThesisLean DiscreteMetricRegression` passes
  (9,332 jobs). Separate type/axiom audit: 69 new public declarations plus eight
  earlier endpoints; 74 standard-only, three axiom-free. Full build: 1,377
  standard-only, 38 axiom-free reports, 551 existing warnings and none new.
  Three kernel controller traces pass. Executable decoder/arithmetic/width
  checks pass 252 varying-list and five named cases, including 129-bit numerators
  and repeated zeros. The tests do not execute the composed noncomputable
  addition witness end to end; the embedding/cycle/loop proofs cover that.
  All 202 project/adapter sources pass the prohibited-token scan; ten dependency
  pins/tracked trees are clean; configuration and adapters unchanged; diff check
  passes. Failed intermediate diagnostics are excluded.
- **Evidence:** `/Users/gregb/Documents/Codex/2026-11-12/advance-the-formal-proof-programme-for/work/`:
  `full-build.log`, `RationalSumAudit.lean`, `final-axiom-audit.log`,
  `RationalSumExamples.lean`, `examples.log`, `source-scan.log`,
  `dependency-audit.log`, `validation-summary.log` and audit scripts.
- **Remaining:** runtime-dimension original input/certificate parsing, retaining
  fields and rejecting invalid/oversized dimensions and counts; residual/product
  traversal and norm-list production; composition with the completed norm,
  summation and comparison machines. Then NP membership and the binary-rational
  hardness bridge. Linear unique-extension counting circuits, conditional
  transfers, sampling and three applications remain pending.
- **Preservation/version control:** updated THEOREM_STATUS and TODO; no thesis,
  sibling, dependency, adapter or schedule edits. Existing thesis Makefile,
  thesis.tex and ornaments work preserved. Commit/push, clean committed build
  and final remote parity are recorded in automation memory; remote CI is not
  claimed here.

### 2026-11-12 UTC — computed Smith growth reduces to transformed prefixes

- **Question/result:** the missing global forward-map polynomial remains open.
  `SmithComputedBounds` proves that width `b>0` of `S` at every prefix of the
  actual computed trace bounds all five matrices by exponent
  `W=s+8s²b(b+1)²` and the complete encoded output by
  `2*(5s+10+2s²*(2*(W+1)+2))+5`. It also proves equivalence of polynomial
  transformed-prefix and forward-prefix growth, without supplying either
  witness. Actual quotient selection is essential; the arbitrary-trace shear
  obstruction and retired compounding-width approach remain in force.
- **Validation:** readiness passed all three projects without repair. Exact
  pinned/resource-guarded module and full-library builds passed (3,216/9,333
  jobs), with no new-module warnings. Separate type/axiom audit passed all ten
  new declarations and nine earlier endpoints; all 1,423 library axiom reports
  are standard-only or axiom-free. All 203 project/adapter Lean sources and
  diff checks passed. The optional evaluator was stopped without results;
  none are counted as evidence. No pins, adapters, schedules, configuration,
  sibling checkout or user machine changed.
- **Sources/next:** reused the 6 November human-literature review and its dated
  primary-source checks; no broad daily search or external replay. The exact
  statement, encoding, commands, limitations and next transformed-prefix
  invariant are recorded in [the dated Smith plan](docs/smith-complexity-plan.md#computed-trace-growth-reduction-12-november-2026-utc).
  `thm:max-polytime` remains Partial. Evidence is retained in ignored
  `.research/smith-computed-2026-11-12/`; the parent handles later Raksasa sync.


### 2026-11-12 UTC — polynomial-time norm traversal and summed residual loss

- Closed `RationalNormList.computableInPolyTime` and `sumComputableInPolyTime`:
  runtime-length delimited binary fraction lists are mapped through the actual
  fixed-prime norm machine, then exactly summed. Every norm call, tail/output
  retention, transfer, delimiter, reversal, zero prefix and composition adapter
  is charged. Map time is `(L+1)*(P(L)+(8*size(p)+2)*L+20)`; complete mapped
  output length is at most `(4*size(p)+8)*L+6`.
- `boundedLossOutputsInTime` computes the evaluator's exact stored loss from
  serialized residuals, with source length at most `S*(4*(S+1)*(2S+1)+4)` in
  original data/certificate bits. `loss_value_correct` identifies the thesis
  objective. This does not produce residuals or parse the original binary-counted
  input; those and whole-verifier/comparison composition remain. NP membership,
  hardness encoding bridge, NP-completeness and the counting/sampling sequence
  stay open. No external SAT assumption or thesis claim change.
- Started clean at `37756af`, fetched and fast-forwarded `08db812` Smith work,
  and preserved it. Read AGENTS, status/TODO, actual declarations and changes,
  previous run and 6 November literature checkpoint; no fresh search claimed.
  Thesis `c700eca` and agenda/addendum hashes are unchanged; correspondence is
  the arithmetic sentence of `prop:regression-np-complete`, which stays Partial.
  The installed macOS Lean 4.35.0 was used; the Linux `/workspace` readiness
  instructions describe a different host. No dependency/configuration/adapter,
  sibling or schedule changes; existing thesis edits were preserved.
- Full `lake build PhdThesisLean DiscreteMetricRegression` passes (9,335 jobs).
  Independent type/axiom audit: 52 new public declarations plus nine earlier
  endpoints, 57 standard-only and four axiom-free reports. Full build: 1,393
  standard-only, 39 axiom-free; 551 old warnings, none new. All 205 source files
  pass the prohibited-token scan; ten dependency pins/tracked trees and diff
  checks pass. Four kernel controller traces, 1,080 varying-list/prime cases,
  18 named/prime cases and a conflicting repeated-row regression example pass.
  Executable checks do not run the noncomputable composed witnesses end to
  end; the machine proofs establish those runs. Failed intermediate diagnostics
  are excluded; remote CI is not claimed.
- Evidence: `/Users/gregb/Documents/Codex/2026-11-13/advance-the-formal-proof-programme-for/work/`:
  `full-build.log`, `RationalNormListAudit.lean`, `final-axiom-audit.log`,
  `RationalNormListExamples.lean`, `examples.log`, `source-scan.log`,
  `dependency-audit.log`, `validation-summary.log` and audit scripts.

### 2026-11-13 UTC — exact-division Smith phases

- **Question/result:** the first open target is still a polynomial transformed
  width at every prefix of `decomposeTrace` in original encoded input bits.
  `SmithExactDivision` proves a restricted incoming-state invariant: a pivot
  dividing both arms, with earlier pivot-column entries zero, gives exact
  Schur-complement numerators, transformed prefix width `2c+2` and at most
  `m+n` additions for one sweep pair. Its all-five prefix exponent is `2s²+4s`;
  the pair's full five-matrix output has at most
  `16s⁴+32s³+16s²+10s+25` bits. Zero/nonunit signed pivots, repeated targets,
  singular rectangles and empty/missing guards remain covered. This is a proof
  of local arithmetic/size claims, not a global invariant or machine runtime.
- **Attempt/checks:** conditional-rewrite and proof-binder diagnostics initially
  failed; explicit rewrites repaired them. Those failed elaborations are not
  evidence. Pinned resource-guarded `lake build PhdThesisLean.SmithExactDivision`
  and `lake build PhdThesisLean DiscreteMetricRegression` passed (3,217/9,336
  jobs). No new-module warnings; the full build replays 551 prior warnings.
  Independent `lake env lean .../Audit.lean` checked 16 new and eight earlier
  declarations: 23 standard-only axiom reports and one axiom-free definition.
  Full build: 1,408 standard-only and 40 axiom-free reports. All 206 project/
  adapter Lean sources pass the comment/string-aware prohibited-token scan;
  diff checks pass. Kernel specializations check scope; no finite experiments
  or external artifact replay are used as universal proof evidence.
- **Sources/preservation/next:** reused the 6 November weekly human-literature
  review and its dated source versions/hypothesis comparison; no broad daily
  search. Read-only pinned dependency APIs supply the codec and machine-cost
  boundary. Read AGENTS/shared START; startup and final gates passed all three projects.
  Verified clean generated `work`, authorized origin and identical fetched/live
  main `de8175c`; preserved `work` and created tracking `main`. Yesterday's
  `08db812` reduction and the separate norm/sum increment are retained. No pin,
  adapter, configuration, schedule, sibling or user-machine changes. The exact
  obstacle is control of pivot-changing phases and incoming minors across
  diagonal stages; repeated local width estimates still compound. Uniform
  machines, total encoded runtime and optimizer composition remain separate;
  `thm:max-polytime` stays Partial. Detailed statement/encoding/source record is
  in the dated Smith plan; local commands/audits are in ignored
  `.research/smith-exact-2026-11-13/`. Parent coordinates any Raksasa sync.


### 2026-11-13 UTC — polynomial-time dot products and complete row residuals

- Scope: advanced `prop:regression-np-complete` in the requested repository.
  Read automation memory, AGENTS, status/TODO, actual declarations and changes,
  thesis agenda/addendum, and the latest 6 November literature checkpoint.
  Started clean at `de8175c`; fetched/fast-forwarded to `0d05ef4`, preserving
  the new exact-division Smith work. Precommit fetch found no further upstream
  change. Installed macOS Lean 4.35.0 was used; no fresh literature search or
  external-counter compatibility audit was needed for this arithmetic task.
- Added four default-imported modules: `RationalDotProductEncoding`,
  `RationalDotProductMachine`, `RationalDotProduct`, `RationalRowResidual`.
  The actual finite product-list controller preserves tail and accumulated
  output, invokes the existing multiplication machine on every paired column,
  emits delimiters and the six-symbol zero prefix, and performs full reversal,
  cleanup and reset. Per-cycle bound `P(u)+2u+v+4`, complete traversal bound
  `(L+1)*(P(L)+4L+6)`, complete product-list length at most `L+6`.
  `sumComputableInPolyTime` composes actual exact summation.
- `RationalRowResidual.computableInPolyTime` retains the response through that
  complete dot product, reuses the proved cell-map machine for pair-tag erasure
  (`2T+2` steps), and invokes fraction subtraction. `evaluate_row` proves exact
  equality of the unreduced fraction with the existing fold-subtraction
  residual. The runtime column count, empty row, unreduced/signed fractions,
  cancellation, repeats and arbitrary rank are covered. All pair/composition
  adapters and output construction are charged, without a runtime premise.
- Input boundary: the response and paired columns are already serialized in
  a fixed finite internal alphabet. Checked decoder round trips. Paired-row
  source length is at most `S*(8S+7)` and response-plus-row length at most
  `8S²+11S+3` in original combined data/certificate bits. The bound composes
  with the actual residual-machine polynomial in `boundedRowOutputsInTime`;
  it does not charge creating this source. No tight runtime degree claimed.
- Thesis correspondence: current thesis commit
  `c700eca04c2d8a819c0403252a97134475857038`; agenda/addendum SHA-256 remain
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` /
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
  This closes the per-row arithmetic ingredient of the proposition's
  polynomial bit-time sentence. No discrepancy, thesis edit, SAT assumption
  or ETH-refutation claim. Existing thesis Makefile/thesis.tex/ornaments work
  is preserved; no sibling, dependency, adapter or schedule changes.
- Validation: targeted build and full `lake build PhdThesisLean
  DiscreteMetricRegression` pass (9,340 jobs). Independent type/axiom audit:
  76 new explicit public declarations plus ten earlier endpoints; 79
  standard-only and seven axiom-free reports. Full build: 1,420 standard-only,
  40 axiom-free, 551 existing warnings and none new. Five kernel controller/
  tag-erasure traces pass. Executable codec, arithmetic, exact unreduced
  equality, order/count and length checks pass 405 varying-list and six named
  cases, including 129-bit numerators; repeated-row residuals `[0,1,-1]`, loss
  `2` at prime two, source bounds and zero-column identity also pass. Examples
  do not execute noncomputable composed witnesses end to end; their executions
  are established by the checked embedding/traversal/composition proofs.
  All 210 project/adapter sources pass the prohibited-token scan; all ten
  dependency pins/tracked sources are clean; configuration/adapters unchanged;
  diff check passes. Failed intermediate diagnostics are excluded.
- Evidence: `/Users/gregb/Documents/Codex/2026-11-14/advance-the-formal-proof-programme-for/work/`:
  `product-machine-build.log`, `dot-product-build.log`, `row-residual-build.log`,
  `full-build.log`, `RationalResidualAudit.lean`, `final-axiom-audit.log`,
  `RationalResidualExamples.lean`, `examples.log`, `source-scan.log`,
  `dependency-audit.log`, `validation-summary.log` and audit scripts.
- Next: original input/certificate parsing and validation with bounded
  oversized-count rejection; row/certificate pairing and the outer observation
  loop that produces the serialized residual list. Reuse the completed row
  residual machine, norm/sum and comparison machines; then whole-verifier
  runtime, NP membership and the binary-rational hardness bridge. Counting
  circuits, conditional transfers, sampling and three applications remain
  pending. Remote CI was not checked; local validation is the evidence here.

### 2026-11-14 UTC — minors across two exact Smith positions

- **Question and scope:** first unfinished obligation is one fixed polynomial
  transformed-prefix width for `decomposeTrace`, in actual canonical dense input
  bits. Read the 13 November 23:43 UTC weekly human-literature checkpoint before
  selecting work; its dated source/hypothesis limits remain. Two substantive
  read-only agent reviews independently proposed the same 3-by-3 minor identity
  and found the same failure of premise propagation. No broad daily search or
  new paper-dependent step. Existing unary-dimension/signed-binary input and
  five framed matrix outputs are unchanged.
- **Proof:** added default-imported `SmithExactMinors`. For two exact pairs at
  successive positions, `two_cross_target_numerator` identifies `p*q*T[i,l]`
  with an incoming 3-by-3 determinant. It includes zero and nonunit pivots.
  `cross_eq_of_zero` proves all-five idle behavior for exact zero pivots;
  `crossTrace_prefix_height_of_endpoints` controls transformed prefixes by
  endpoints. `twoCrossTrace_prefix_height` gives the common-input bound `6H³`,
  hence width `3c+3`, replacing the two-step compounding estimate `4c+6`.
  At most `2(m+n)` semantic additions give all-five prefix exponent `6s²+9s`
  and complete output length `48s⁴+72s³+16s²+10s+25`. Inverse maps, signs,
  dimensions, frames, singular rectangles and empty/missing cases are included.
- **Obstacle:** `exactArms_not_preserved` checks
  `[[2,2,2],[2,4,5],[2,5,2]]`; the first exact pair leaves trailing block
  `[[2,3],[3,0]]`, where the next pivot does not divide its arms. Retire the
  attempted induction from one exact stage to the next. Both premises remain
  explicit; this two-pair trace is not the complete diagonalizer. Control
  nonexact pivot changes and minors through arbitrary stages next. Global
  polynomial growth, uniform machine runtime and optimizer composition remain
  open; `thm:max-polytime` stays Partial.
- **Validation:** pinned resource-guarded
  `lake build PhdThesisLean.SmithExactMinors` passed (3,218 jobs), followed by
  `lake build PhdThesisLean DiscreteMetricRegression` (9,341 jobs). No new
  warnings; 47/551 existing warnings were replayed. Independent type/axiom
  audit checked all 14 public additions plus eight prior integer-invariant,
  decomposition, empty-case, growth/count and max-optimizer endpoints: 22
  standard-only reports, no warnings/errors. All 1,472 full-build axiom reports
  are standard-only or axiom-free (40 axiom-free). All 211 tracked/new project
  and adapter Lean sources pass the nested-comment/string-aware prohibited-token
  scan. Kernel specializations include negative/nonunit, rectangular, zero,
  missing and both empty orientations. No finite experiment is used as a
  universal bound. Final mathematical review found no material issue.
- **Execution/preservation:** read AGENTS and saved START, full startup and final gates
  passed all three projects; reused absolute Lean/Lake 4.35.0, `env_for('thesis')`,
  two threads and caches. Started clean on generated `work` at `45bed5d`,
  verified authorized origin/ancestry, fetched and created tracking `main`,
  preserving `work` and all prior increments. Read-only dependency API review
  found no existing Smith or signed division/gcd machine. No installation,
  dependency/receipt/configuration, adapter, schedule, sibling or user-machine
  change. Failed intermediate elaborations were repaired by explicit vector,
  guard and coercion rewrites; failed axiom diagnostics are excluded. Evidence:
  ignored `.research/smith-exact-minors-2026-11-14/`, including successful
  `build-07.log`, `full-build.log`, `audit.lean`, `audit.log`, source scan and
  validation summary. Parent coordinates Raksasa separately after verified push
  and preserves its paused schedule.

### 2026-11-14 UTC — separate column pairing and complete per-row composition

- Read saved automation memory, the relevant registry entry, AGENTS, current
  declarations/status/TODO, working changes and the 13 November literature
  checkpoint before selecting work. Started clean at `71682bb`; fetched and
  fast-forwarded `45bed5d`/`29a6442`, preserving the new Smith minor proofs and
  literature record. Used installed macOS Lean/Lake 4.35.0. No fresh literature
  search or imported external theorem was needed for this machine proof.
- Added default-imported `RationalColumnPairingMachine.lean` and
  `RationalColumnPairing.lean`. A four-stack, seven-label finite TM2 routes the
  separate row and certificate lists, scans their fields backwards, and writes
  the exact paired-column source in forward order. `outputsInTime` gives
  `3L+2` steps in complete tagged source length, including all exhaustion and
  reset steps. `rejectsInTime` gives `3L+5` for unequal field counts, clearing
  both tails and any partial output. The rejection word is disjoint from every
  valid paired fraction list (`reject_not_output`). Order, multiplicity, empty
  lists and arbitrary word lengths are preserved; no numeric count expansion.
- `rowComputableInPolyTime` retains the response through actual pairing, then
  runs the existing complete residual arithmetic. `rowOutputsInTime` returns
  exactly the original stored unreduced residual. `row_encode` exposes the
  physical input as response plus separate row/certificate lists; the checked
  decoder round trip does not supply a runtime assumption. Source size is
  `8S²+12S+3` in original combined data/certificate bits, and
  `boundedRowOutputsInTime` composes it with actual machine time. No tight
  degree, whole-verifier runtime, NP membership or NP-completeness is claimed.
- Contract boundary: these are internal delimited lists, retaining the original
  Boolean fraction words. This machine checks list counts but does not validate
  arbitrary malformed fraction strings or original binary dimension headers.
  It consumes its row/certificate sources. Parsing the original record,
  extracting lists, preserving a reusable certificate across rows and the outer
  residual-list loop remain open. Reuse this completed pairing/residual machine,
  then the completed norm/sum and final comparison machines.
- Thesis comparison: `prop:regression-np-complete` at thesis commit
  `3ed947f5c3f82710ab2e253d235e604e3a9e97de`; agenda/addendum SHA-256 unchanged:
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` /
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
  Partial machine ingredient of the proposition's bit-time sentence, with
  no discrepancy or mathematical claim change. No SAT-counter assumption or
  ETH-refutation claim. Thesis checkout was clean; no thesis/sibling changes.
- Validation: targeted build and full `lake build PhdThesisLean
  DiscreteMetricRegression` pass (9,343 jobs). Independent type/axiom audit
  checks 58 new explicit public declarations plus ten earlier endpoints: 59
  standard-only reports and nine axiom-free. Full build: 1,438 standard-only,
  40 axiom-free reports; 551 old warnings, none new. Three kernel executions
  check complete success, empty input, and mismatch after emitted output.
  The actual machine executes 320 varying fraction-list cases, 36 named cases
  (including signed/unreduced fractions, repeated zeros and 129-bit numerators)
  and 36 raw-word cases (including empty words). Every run checks the stated
  time bound, output, empty private stacks and reset control. These tests execute
  the new pairing machine; composition with the noncomputable arithmetic
  witnesses is established by proofs, not an end-to-end executable test.
  All 213 project/adapter sources pass the prohibited-token scan; ten dependency
  pins/tracked sources are clean; configuration/adapters unchanged; diff check
  passes. Failed intermediate diagnostics are excluded from this evidence.
- Evidence: `/Users/gregb/Documents/Codex/2026-11-15/advance-the-formal-proof-programme-for/work/`:
  `pairing-composition-build.log`, `full-build.log`, `RationalPairingAudit.lean`,
  `final-axiom-audit.log`, `RationalPairingExamples.lean`, `examples.log`,
  `source-scan.log`, `dependency-audit.log`, `validation-summary.log` and scripts.
  Remote CI was not checked. No dependency, adapter, toolchain or schedule edits.
- Next: original runtime-dimension binary parser retaining fields with bounded
  oversized-count rejection; source extraction/certificate reuse and outer row
  traversal; whole-verifier composition; NP membership and the binary-rational
  hardness bridge. Linear unique-extension counting circuits, conditional
  transfers, sampling and the three applications remain pending.

### 2026-11-15 UTC — selected minors through arbitrary exact Smith stages

- Question: can one original minor control arbitrarily many exact stages,
  including zero pivots? The first unfinished target remains a fixed polynomial
  transformed-entry bound at every prefix of `decomposeTrace`; no witness is
  supplied. Actual input is signed/framed binary row-major integers plus unary
  dimensions; output is all five framed dense matrices. Read TODO, the Smith
  plan, status, AGENTS and saved shared START before work.
- New default-imported `SmithExactStages.lean`: exact stages preserve a selected
  minor containing their pivot row/column. A zero exact stage fixes all five
  matrices and can be omitted from the selected minor. Select the nonzero
  completed pivots and the trailing entry; the final restricted matrix is
  diagonal. Its determinant gives every transformed-entry prefix height
  `(k+1)! H^(k+1)`, hence width `(k+1)(c+k+1)+1`, without a square, rank or
  nonzero-pivot premise. Singular, rectangular, empty and missing cases remain.
- Trace replay preserves both integral inverse directions and `U*A*V=S`.
  At most `k(m+n)` semantic additions. For `k≤min m n` and actual input bits
  `s`, all-five prefix exponent is `2s⁴+3s³+3s²+s`; complete output has at most
  `16s⁶+24s⁵+24s⁴+8s³+16s²+10s+25` bits. Full exact stages satisfy the existing
  weak integer contract. Kernel specializations exercise a singular 3-by-4
  input with zero and negative nonunit pivots, both empty orientations and a
  missing position. These scope checks are separate from the universal proofs.
- Exactness is required separately at each stage. The previous `2 ∤ 3`
  counterexample remains; `stagesTrace` is not identified with `finishTrace`.
  The earlier compounding-width route is superseded for exact runs. Next,
  control Euclidean pivot mixtures involving rows outside the selected minor,
  or verify a controlled-growth replacement. Uniform arithmetic/control and
  serialization machines, encoded total runtime and optimizer composition stay
  open. `thm:max-polytime` remains Partial; no completed CSP queue is reopened.
- Read the 13 November weekly human-literature checkpoint (cutoff 23:43 UTC,
  access date 13 November). Ji v2 (1 August), artifact `3f80f952`, still has
  nonsingular-square arithmetic-leaf scope; Kannan–Bachem full text remained
  unavailable. Senellart v1.4.1's finite-relational/capture and codec boundaries
  remain. URLs, hypotheses and limitations are in the dated Smith-plan record.
  No fresh external access/search or external replay is claimed. Inspected
  pinned `lean-np-hardness` codecs, addition machine and actual TM2 composition
  read-only; no generic foundation, signed division/gcd machine or adapter copy.
- Used only the explicitly selected published theorem-provers environment.
  Sourced shared env and passed its full startup check. Clean authorized origin
  and fetched main `95b95ad159c31d7b94882a9f15dbbb3dd250a914` matched generated
  `work`; preserved it and created tracking `main` after ancestry verification.
  Used absolute installed Lean/Lake 4.35.0, `env_for('thesis')`, two threads,
  existing caches and guarded runner. No overlapping local research process,
  installation, pin/receipt change, publication, schedule change, sibling write,
  user-machine access or subagent occurred.
- Commands passed: targeted `lake build PhdThesisLean.SmithExactStages` (3,219
  jobs); `lake build PhdThesisLean DiscreteMetricRegression` (9,344 jobs).
  Independent `#check`/`#print axioms`: 20 new public declarations and ten prior
  endpoints, 30 standard-only reports including one axiom-free, no warnings or
  errors. Full build: 1,498 standard-only reports including 41 axiom-free;
  555 existing warnings, none in the new module. All 214 project/adapter Lean
  sources pass the nested-comment/string-aware prohibited-token scan. All ten
  dependency HEADs match with clean tracked sources; diff checks pass.
- Failed intermediate scripts involved update/transpose normalization,
  dependent finite indices and determinant coercions; explicit rewrites and
  omitting zero pivots repaired them. Failed elaborations are excluded from
  evidence. Logs, audit source and verification script are retained in ignored
  `.research/smith-exact-stages-2026-11-15/`. Stop after this audited increment;
  the parent coordinates Raksasa separately with unrelated work preserved.
- Final shared gate also passed all three projects after validation; exact
  pins/artifacts and tracked dependency sources remain unchanged.


### 2026-11-15 UTC — certificate reuse across observations

- Started clean at `95b95ad`; fetched/fast-forwarded upstream `03738de` and
  preserved its arbitrary-stage Smith work. Read automation memory, registry,
  AGENTS, declarations, status, TODO, thesis agenda/addendum and the latest
  13 November human-literature checkpoint before choosing the obligation.
  Used installed macOS Lean/Lake 4.35.0 and the pinned dependencies. No sibling,
  thesis, adapter, dependency, toolchain or automation-schedule mutation.
- Added default-imported `RationalCertificateBroadcastMachine.lean` and
  `RationalCertificateBroadcast.lean`. The concrete five-stack/eight-label TM2
  keeps one input certificate, copies it for every internally serialized row,
  restores it before the next row and constructs the exact existing separated
  per-row input words. Order, multiplicity, all original fraction bits, empty
  dimensions and signed/unreduced fields survive. Every stack is empty except
  output at halt and control state resets.
- Proved actual bound `3L²+8L+5`, output length `L²+L`, source size `L≤2S`, and
  original-bit runtime `12S²+16S+5`. Endpoints: `Machine.cycle`, `rows_run`,
  `outputsInTime`, `computableInPolyTime`, `output_length_le`,
  `source_length_le`, `regression_output`, `regressionOutputsInTime`.
  No operation-count hypothesis, binary-count expansion or preduplicated
  certificate is hidden in the source. Decoder round trips are semantic only.
- Exact boundary: original input/certificate binary parsing, validation,
  dimension/count checking and generation of the internal source are pending.
  This run constructs the row list, but executing the pairing/residual machine
  over that list is still a separate finite traversal. Whole-verifier runtime,
  NP membership and the binary-rational hardness bridge remain open; subsequent
  counting circuits, conditional transfers, approximation and applications also
  remain open. No SAT counter is assumed and no ETH refutation is claimed.
- Thesis correspondence: partial machine ingredient of
  `prop:regression-np-complete`, thesis commit
  `3ed947f5c3f82710ab2e253d235e604e3a9e97de`; both specification hashes match
  the preceding run. No discrepancy or thesis correction. Source length and
  runtime specializations include zero rows and zero columns, beyond the
  thesis's positive-dimension assumptions.
- Passed targeted build and full `lake build PhdThesisLean
  DiscreteMetricRegression` (9,346 jobs). Independent `#check`/`#print axioms`
  checks all 63 new explicit public names plus ten earlier endpoints: 48
  standard-only and 25 axiom-free. Full-build reports: 1,465 standard-only,
  41 axiom-free; 551 existing warnings, none new. Three kernel complete traces
  pass, plus 196 varying fraction-record executions, 25 named and 20 raw-word
  executions. Every actual execution checks time, exact output, reset and all
  private stacks; fraction tests compare the existing target format and size.
  These tests execute the new concrete machine, not the noncomputable composed
  arithmetic witnesses. All 216 project/adapter sources scan clean; all ten
  dependency pins/tracked trees and diff checks pass.
- Evidence: `/Users/gregb/Documents/Codex/2026-11-16/advance-the-formal-proof-programme-for/work/`:
  `broadcast-build.log`, `full-build.log`, `RationalBroadcastAudit.lean`,
  `final-axiom-audit.log`, `RationalBroadcastExamples.lean`, `examples.log`,
  `source-scan.log`, `dependency-audit.log`, and audit scripts. Failed earlier
  elaborations are not evidence. `broadcast-build.log` is the final warning-free
  targeted build for the new modules; its dependencies retain existing warnings.
- Updated THEOREM_STATUS and TODO with the precise completed obligation and
  parser/outer arithmetic traversal boundary. Proof increment `2191871` also
  passes the full build from its clean committed checkout (9,346 jobs), with
  evidence in `clean-commit-build.log`. This documentation follow-up removes
  stale certificate-reuse pending wording from the headline queue. Remote CI
  was not checked; local verification is complete.

### 2026-11-16 UTC — selected-minor transport through one Euclidean reducer

- Question: how does a selected minor change when a computed pivot mixes in
  an outside row? First open target remains one fixed polynomial prefix width
  for the full `decomposeTrace`; no witness is supplied. Input remains actual
  signed/framed binary dense entries plus unary dimensions, and output all five
  framed matrices. Read TODO, Smith plan, status, AGENTS and saved shared START.
- Added default-imported `SmithPivotMinorTransport.lean`. Variable-row minors
  follow the same additions as original entries when fixed rows avoid the mixed
  pair. Exact replay covers every Euclidean/reducer prefix, including unfinished
  swaps and the exact-division shortcut. Reusing the existing quotient-height
  proof gives incoming minor exponent `d` plus `9c` for selected-pair width `c`,
  independently of minor order; transpose covers column operations. Exposed two
  existing pair-support declarations instead of duplicating them.
- Reused the existing determinant-bit bound. `dense_selected_minor_prefix_bits`
  gives `2s²+9s+1` magnitude bits for genuine row minors containing the pivot
  and omitting the other mixed row, in complete original dense input length `s`.
  The dimension header pays for minor order. Zero scalar pairs and a universal
  negative/nonunit rectangular specialization check boundary cases. A kernel
  counterexample on `[[2,1],[3,0],[0,1]]` changes the selected rows-0,2 minor
  from `2` to `−1` under the actual nondivisible reducer: unchanged-minor
  propagation through an outside mixture is retired.
- Exact obstacle: no original-input bound on the evolving minor family across
  successive row/column mixtures, nor an amortized bound on their `9c` charges.
  Exact-stage divisibility still requires separate premises. No global width,
  uniform machine, total binary runtime or optimizer-composition claim follows;
  `thm:max-polytime` stays Partial. Existing integral inverses, rectangular and
  empty-case correctness remain checked. No completed queue was reopened.
- Read the 13 November weekly human-literature checkpoint before selection;
  source access date 13 November/cutoff 23:43 UTC, read today. Ji v2 (1 August)
  and artifact `3f80f952` remain nonsingular-square/arithmetic-leaf results.
  Kannan–Bachem full text remained unavailable; Senellart v1.4.1 retains its
  finite-relational/capture and codec boundaries. URLs, versions, hypotheses and
  classifications are in the dated Smith-plan entry. No new external access,
  broad daily search or artifact replay claimed. Inspected pinned dependency
  codecs, binary addition and actual TM2 composition read-only; no foundation
  or isolated adapter duplicated.
- Started from clean generated `work` at `e0479d3`; authorized origin, fetched
  main and ancestry matched. Preserved `work`, created tracking `main`, and
  used only this checkout and the published runtime. Shared startup gate passed;
  absolute installed Lean/Lake 4.35.0, `env_for('thesis')`, two threads, existing
  caches and guarded runner. No installation, pin/receipt/configuration change,
  publication, sibling write, schedule edit, user-machine access or subagent.
- Passed targeted build (3,215 jobs) and both full libraries (9,347 jobs).
  Independent type/axiom audit: 17 new public declarations, two reused exposed
  declarations and ten prior endpoints; 29 standard-only reports including one
  axiom-free, no warnings. Full build: 1,523 standard-only reports including
  42 axiom-free, 551 existing warnings and none in changed modules. All 217
  project/adapter Lean files pass the comment/string-aware prohibited-token
  scan. All ten dependency HEADs/tracked sources and reviewed pins are unchanged
  and clean; diff checks pass. Evidence is in ignored
  `.research/smith-pivot-minor-transport-2026-11-16/`.
- Failed elaborations involved update normalization, a guessed import path,
  a power-comparison metavariable and an overly implicit dense-example term.
  Explicit rewrites/types and a structural dimension proof repaired them,
  without raising limits. Failed-script output is excluded from evidence.
- Next: a stable original-input minor family and amortized growth invariant
  across successive pivot mixtures, or a verified controlled-growth replacement.
  Stop after this increment; parent handles Raksasa separately with unrelated
  work preserved and its old thesis schedule paused.
- Final shared gate passed thesis, Littlewood and Scholz again, with exact
  pins, dependency sources, readiness artifacts and representative imports.


### 2026-11-16 UTC — complete internal regression checker

- Started clean at `e0479d3`, fetched and fast-forwarded `22ed868`, preserving
  the upstream Smith pivot/minor transport increment. Read automation memory,
  registry, AGENTS, current declarations/status/TODO/working changes, the thesis
  specification and 13 November human-literature checkpoint. Used installed
  macOS Lean/Lake 4.35.0. No dependency, adapter, sibling, thesis or schedule edit.
- Added default-imported `RationalResidualListMachine.lean`,
  `RationalResidualList.lean` and `RationalRegressionInternal.lean`. The finite
  outer row loop runs the existing pairing/residual machine with the remaining
  rows and reversed residual prefix preserved. It charges all loading,
  collection, delimiters, cleanup/reset and reversal. Actual time is
  `(L+1)*(P(L)+2Q(L)+2L+6)`, with `P` the proved body time and
  `Q(L)=L+P(L)*machinePushBound` derived from actual output growth.
- Composed certificate broadcast, row traversal, norms, exact sum, threshold
  retention, tag removal and full fraction comparison. The internal source has
  one certificate, all response/coefficient rows and the threshold, at most `3S`
  symbols in original combined bit length `S`. `outputsInTime` proves actual
  polynomial runtime; `check_correct` matches the thesis decision predicate.
  `residuals_regression` and `loss_regression` preserve the exact unreduced stored
  fractions. Empty shapes, arbitrary rank, signs and multiplicities are allowed.
- Boundary: equal column counts are a typed source contract. The semantic
  decoder is not a machine parser; original binary parsing/validation,
  bounded rejection of oversized/mismatched dimensions/counts, and source
  translation remain open. Whole-verifier runtime, NP membership/completeness
  and the binary-rational hardness bridge remain pending. Later counting,
  conditional transfer, approximation and application obligations remain pending.
- Thesis correspondence: internal machine ingredient of
  `prop:regression-np-complete`, thesis `3ed947f5c3f82710ab2e253d235e604e3a9e97de`.
  Agenda/addendum hashes match the preceding run. No discrepancy, mathematical
  claim correction or external SAT-counter assumption. The weekly checkpoint
  is source background only, not a replacement parser or whole verifier.
- Targeted and full `lake build PhdThesisLean DiscreteMetricRegression` pass
  (9,350 jobs). Independent type/axiom audit: all 73 new explicit public names
  and ten earlier endpoints, 75 standard-only reports and eight axiom-free.
  Full build: 1,496 standard-only, 42 axiom-free and 555 existing warnings; none
  new. Fifteen semantic assertions pass at primes two/three across empty,
  rank-deficient conflicting, signed/unreduced and threshold cases. These are
  specification executions; no end-to-end execution test of the noncomputable
  composed TM2 is claimed. Universal machine proofs supply that guarantee.
  All 220 project/adapter sources scan clean; all ten dependency pins/tracked
  sources and diff checks pass.
- Evidence: `/Users/gregb/Documents/Codex/2026-11-17/advance-the-formal-proof-programme-for/work/`:
  `internal-build.log`, `full-build.log`, `RationalInternalAudit.lean`,
  `final-axiom-audit.log`, `RationalInternalExamples.lean`, `examples.log`,
  `source-scan.log`, `dependency-audit.log` and validation scripts. The final
  targeted/full/audit logs are authoritative; failed intermediate proof and
  example diagnostics are excluded. No remote CI result is claimed.
- Updated the status table, dated proof record and TODO so the next run starts
  with original binary parsing and rejection bounds, without repeating the
  now-completed internal checker composition.

### 2026-11-17 UTC — all-minor family through one complete Smith sweep

- Question: can the one-reducer minor bound survive changing selected rows
  across successive actual pivots? Added `SmithMinorFamily.lean`, default
  imported. The family of all fixed-order minors is closed under reselection.
  Existing determinant invariance and variable-row transport give exponent
  `d+9*length(rows)*c` through every prefix of a complete sweep; the selected
  column keeps `c` fixed. Transposition covers row sweeps. All incoming dense
  minors have at most `11s²+1` magnitude bits, including order zero, repeated
  selections, zero pivots, missing positions and empty rectangles.
- The global `polynomial_growth_iff` witness remains unconstructed. The next
  alternating sweep's incoming width can grow; family closure alone supplies
  no amortized original-input bound through isolation/stages. Global operation/
  output bounds, uniform machines and optimizer composition remain open.
  `thm:max-polytime` stays Partial. No completed CSP work is reopened.
- Read the latest 13 November human-literature checkpoint before choosing work;
  retained its actual-hypothesis comparison, URLs/versions/access limitations.
  Ji's nonsingular-square arithmetic model and the newer relational class
  bridge do not close this target. No broad daily search, external replay or
  new source access is claimed. Reused pinned determinant bounds and inspected
  `lean-np-hardness` codecs/addition/composition APIs read-only.
- Started clean at `710341e`, verified authorized origin and fetched ancestry,
  preserved generated `work`, created tracking `main`. Read AGENTS and shared
  START; startup gate passed. Used absolute Lean/Lake 4.35.0, `env_for('thesis')`,
  existing caches, two threads and the guarded runner. No installations,
  pin/setup/adapter/sibling/schedule edits, user-machine access or subagents.
- Commands: `source /workspace/shared/theorem-provers/env.sh`; shared `check.py`;
  guarded `lake build PhdThesisLean.SmithMinorFamily`; guarded `lake build
  PhdThesisLean DiscreteMetricRegression`; independent Lean `Audit.lean` and
  `ScopeChecks.lean`; `verify.py`; `git diff --check`. Targeted/full builds
  passed (3,223 / 9,351 jobs). Audit: 11 new names, one reused exposed lemma,
  ten previous endpoints; 22 standard-only reports, no warnings. Full build:
  1,508 standard-only, 42 axiom-free reports, 555 existing warnings, none in
  changed proof modules. Six checked scope specializations pass; these are
  theorem applications/identities, not uniform-machine execution tests.
  All 221 project/adapter Lean files scan clean. All ten dependency HEADs/
  tracked sources and reviewed pins are unchanged. Evidence is in ignored
  `.research/smith-minor-family-2026-11-17/`; failed intermediate diagnostics
  (update/multiplication normalization, mapped trace and dependent indices)
  are excluded from proof evidence. No proof limits were raised.
- Next: amortize width across alternating pivot-changing sweeps and stages, or
  verify a controlled-growth replacement. Stop after this coherent increment;
  parent handles Raksasa separately.
- Final unchanged shared gate passed all three exact-pin/artifact/import checks.


### 2026-11-17 UTC — total retaining binary-field parsers

- Closed field retention and canonical-prefix parsing, with actual total
  machine bounds. Added default-imported `RationalFractionPrefix.lean` and
  `RationalFractionPrefixMachine.lean`. `parse_iff`/`parse_none_iff` identify
  exact stored-fraction prefixes and rejection on every raw Boolean word.
  `computableInPolyTime` and `outputsInTime` execute the four-stack finite TM2
  in `4L+10` transitions, including suffix retention, rejection, cleanup,
  output reversal and reset. Success adds one delimiter and otherwise retains
  all original bits; failure emits the empty word. Unreduced fractions remain
  unreduced. `rationalOutputsInTime` matches original `encodeRat` inputs.
- `naturalComputer` is a second entry into the same transition system.
  `natural_iff`, `naturalOutputsInTime`, `naturalComputableInPolyTime` validate
  and retain canonical natural prefixes, including zero, in `4L+11` actual
  steps on every word. Count values remain binary; no unary expansion or
  arithmetic-runtime premise is used. This does NOT reject numerically
  oversized counts or validate record dimensions and data/certificate counts.
- Started clean at `710341e`; fetched/fast-forwarded `3d2a2f3`, preserving
  upstream Smith-minor work. Read automation memory, registry, AGENTS,
  status/TODO/current declarations/changes, thesis specification and the latest
  13 November human-literature checkpoint. Used installed macOS Lean 4.35.0.
  No fresh external search, sibling/dependency/adapter/schedule edits or SAT
  assumption. Thesis remains clean at
  `3ed947f5c3f82710ab2e253d235e604e3a9e97de`, with unchanged agenda/addendum
  hashes `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` /
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
  This is the retained-field parsing ingredient of
  `prop:regression-np-complete`; no discrepancy or thesis claim change.
- Validation: targeted/full `lake build PhdThesisLean DiscreteMetricRegression`
  pass (9,353 jobs). Separate audit covers all 59 new public declarations plus
  seven prior endpoints: 40 standard-only and 26 axiom-free. Full-build reports:
  1,512 standard-only, 42 axiom-free, 551 existing warnings, none new. Four
  kernel-checked actual-machine traces and 16,399 actual executions pass:
  every Boolean word through length 12 for both entry points, seven named
  fraction/suffix cases, five malformed words and five natural counts. Tests
  check independent prefix-language expectations, exact output, runtime bound,
  all scratch/input cleanup and state reset. Large fields include 129-bit
  magnitudes, a 1,000-bit suffix and `2^128` retained as a binary count.
  All 223 project/adapter sources scan clean; all ten dependencies match pins
  and have clean tracked sources. Configuration/toolchain/adapters unchanged.
  Failed intermediate proof/example diagnostics are excluded.
- Evidence: `/Users/gregb/Documents/Codex/2026-11-18/advance-the-formal-proof-programme-for/work/`:
  prefix-build.log, full-build.log, RationalPrefixAudit.lean,
  final-axiom-audit.log, RationalPrefixExamples.lean, examples.log,
  source-scan.log, dependency-audit.log, validation-summary.log and scripts.
- Remaining: bounded numerical dimension/count validation, `r*(d+1)` data
  length and `d` certificate length checks, record traversal/assembly into
  `RationalRegressionInternal.encoding`, and composition with the completed
  internal checker. Then NP membership and the binary-rational hardness
  bridge. Counting circuits, conditional transfer, sampling and applications
  remain pending. Do not repeat prefix recognition/retention next run.

## 2026-11-18 UTC — Smith minors across both phases of one pair

- Clean starting checkout and live main agreed at
  `25f48d548c3e7e290f41f03947e735e781c31a8d`; prior Smith commit `3d2a2f3` is
  preserved. Read repository/START instructions, TODO, status, plan and latest
  13 November literature checkpoint. Shared pinned preflight passed.
- Added `SmithCrossMinorFamily.lean`, imported by the default library. Order-one
  minor control supplies the actual midpoint width, closing the family through
  every addition prefix of one full column/row pair. The minor exponent is
  `d+9mc+9n(c+9mc+1)`; every minor uses at most `81s³+20s²+9s+1` magnitude bits
  in original dense input length `s`. Empty/rectangular/singular cases and both
  transformation inverses retain the unchanged integral trace semantics.
- The same cubic value gives a common transformed-entry prefix width for this
  one pair. Checked example `[[2,1],[1,7]] → diag(1,13)` refutes nonincreasing
  entry height despite pivot descent. Directly iterating the new width estimate
  still compounds; it is not a global polynomial witness or a runtime theorem.
- Target build: 3,224 jobs; both complete libraries: 9,354 jobs. Independent
  audit: all six new public declarations plus nine earlier endpoints, 15
  standard-only axiom reports. Eight independent scope specializations pass.
  Full build: 1,518 standard-only/42 axiom-free reports, 551 existing warnings,
  none in the new module. All 224 project/adapter sources pass the nested
  comment/string-aware prohibited-token scan; ten dependency checkouts and
  reviewed pins remain unchanged and clean. No installation, shared-state,
  schedule, credential or sibling-repository change was made.
- Exact invariant, original binary codec, literature limitations, failed
  unchanged-width argument, commands and next obstacle are recorded in the
  Smith plan. Successful audit/build/scope evidence and guarded runner are in
  ignored `.research/smith-cross-minors-2026-11-18/`; failed diagnostics are
  excluded. No proof/resource limit was raised.
- Stop after this coherent increment. Repeated-pair/stage amortization, uniform
  binary machine costs and optimizer composition remain open;
  `thm:max-polytime` remains **Partial**. Parent coordinates user-host sync.

## 2026-11-18 20:30 UTC — bounded binary count parsing (19 November Sydney)

- Started clean at `25f48d5`, fetched/fast-forwarded `d067799`, and preserved the
  upstream Smith cross-minor work. Read automation memory, repository guidance,
  current declarations/status/TODO/changes, the thesis specification and the
  13 November literature checkpoint. Used installed macOS Lean/Lake 4.35.0.
- Added default-imported `BoundedBinaryCountMachine.lean` and
  `BoundedBinaryCount.lean`. Closed bounded numerical count handling on all raw
  Boolean words: accept exactly a canonical framed count `n` with
  `n≤remainingPayload.length`, emit `n` unary marks plus delimiter and unchanged
  payload, otherwise reject with empty output. Output length is at most `2L+1`.
- Concrete seven-stack finite TM2 reverses binary digits and uses Horner
  evaluation with a payload-sized budget. It consumes budget before allocating
  marks. Success/overflow, unread-digit disposal, all scratch cleanup and state
  reset take at most `10*(M+1)^2` actual steps in validated intermediate length.
  Checked composition with the earlier total prefix parser gives polynomial
  time on every original raw binary word, without a runtime premise. No tight
  degree for the generic composed polynomial is claimed.
- Proved valid original regression row/column dimensions pass (positive rows
  required for column dimensions), with exact unary outputs `r*(d+1)` for data
  and `d` for certificates. These do not check arbitrary records' independent
  header relationships. Record traversal, dimension/count compatibility,
  internal-source assembly and whole-checker composition remain open; so do NP
  membership and the binary-rational hardness bridge. Later counting circuits,
  conditional transfers, sampling and applications remain pending.
- Compared this component to `prop:regression-np-complete` at unchanged thesis
  commit `3ed947f5c3f82710ab2e253d235e604e3a9e97de`. Agenda/addendum SHA-256 values:
  `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` /
  `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
  No discrepancy, thesis correction, external SAT hypothesis or fresh external
  literature/artifact audit is claimed.
- Warning-free targeted build; full `lake build PhdThesisLean DiscreteMetricRegression`
  passes (9,356 jobs). Independent type/axiom audit of all 74 new explicit public
  declarations and seven prior endpoints: 68 standard-only and 13 axiom-free
  reports. Full build: 1,534 standard-only/42 axiom-free reports; 555 existing
  warnings, none new. All 226 project/adapter sources scan clean; all ten
  dependencies match pinned revisions with clean tracked sources. Toolchain,
  configuration, adapters, siblings, thesis and schedules were unchanged.
- Four paired traces are kernel-checked. All 8,191 raw words through length 12
  pass both concrete machines against an independently enumerated oracle, with
  5,697 accepted. Another 27 boundary/huge-count and five malformed cases pass:
  8,223 input cases / 16,446 actual stage executions. Output, time, reset, empty
  private stacks and peak unary storage bounded by payload length are checked.
  Includes exact/one-past capacity, empty payload, zero, `2^128`, `2^1024`.
  Generic composed transfers rely on the universal proof, not an executable
  test of the noncomputable composition witness.
- Successful evidence: dated projectless `work/count-build.log`, `full-build.log`,
  `BoundedCountAudit.lean`, `final-axiom-audit.log`, `BoundedCountExamples.lean`,
  `examples.log`, `source-scan.log`, `dependency-audit.log`, `validation-summary.log`.
  Failed intermediate diagnostics are excluded. Updated THEOREM_STATUS and TODO
  with exact boundaries. Remote CI is not checked by this run.
- Next: use these bounded counters with the retaining fraction parser to check
  complete record shape and count agreement, traverse and assemble
  `RationalRegressionInternal.encoding`, then reuse the completed checker.
  Do not repeat prefix validation, oversized-count rejection or checker arithmetic.

### 2026-11-19 — Smith growth through a reachable second pair

- Question: can a fixed decrease in pivot magnitude pay a fixed additive bit
  allowance? Derived the two-pair family in the Smith plan and proved
  `SmithRepeatedPairGrowth.second_pair_unbounded_amplification` for every
  natural amplification factor. Symbolic matrix literals and a separate
  midpoint identity let Lean reduce both computed pairs without enumerating
  parameters. The result rules out this allowance. The global target is open.
- Sourced the saved environment and ran the shared `check.py`; all three exact
  toolchain/import checks passed. Used the guarded runner with the installed
  4.35 binaries and thesis environment for `lake build
  PhdThesisLean.SmithRepeatedPairGrowth` (3,225 jobs) and `lake build
  DiscreteMetricRegression PhdThesisLean` (9,357 jobs). Both passed. Independent
  `lake env lean Audit.lean` checked the new theorem, the one-pair prefix bound,
  cross invariance, empty decomposition, and the rational Smith optimizer
  formula. Each reported only propext, Classical.choice and Quot.sound.
  All 227 tracked/new Lean sources passed the prohibited-token scan.
- Next investigate higher-order incoming minors as an original-input budget:
  the amplified entry here is an original 2-by-2 minor. See the dated Smith
  plan entry for the exact family and the weekly literature checkpoint.


## 20 November 2026 Sydney — total counted rational-list traversal

- Started clean at `23a9952`; fetched/fast-forwarded `c60b62d`, preserving the
  repeated Smith-pair growth work. Read automation memory, registry, AGENTS,
  current status/declarations/TODO/changes, the thesis specification and the
  13 November literature checkpoint. Thesis remains clean at `3ed947f5`;
  agenda/addendum hashes and mathematical claims are unchanged.
- Added `RationalCountedFields`, `RationalCountedFieldsMachine` and
  `RationalCountedList`, imported by the default library. Exact arbitrary-word
  language/rejection and literal fraction/suffix retention are proved. The
  five-stack finite traversal takes at most `13M+6` actual transitions,
  including loading, failures, reversal and complete cleanup/reset. Composition
  with bounded binary-count parsing gives polynomial time on every original
  binary word and output length `2L+1`, without a runtime premise.
- Compared this completed parser ingredient with `prop:regression-np-complete`.
  Whole-record count compatibility, row/threshold assembly, exhaustion and
  final checker composition remain open; no whole-verifier, NP membership,
  NP-completeness, SAT-counter audit or ETH-refutation claim is made.
- Targeted and full `lake build PhdThesisLean DiscreteMetricRegression` pass
  (9,360 jobs). Independent 82-name audit: 75 new declarations + seven prior
  endpoints; 49 standard-only and 33 axiom-free. Full build: 1,544 standard-only,
  42 axiom-free, 555 existing warnings, none new. Four kernel three-stage
  traces and 33,814 input cases pass (101,442 actual stage executions), checking
  exact output, time, reset and every private stack. Includes exhaustive raw
  words through length 14, 1,047 constructed/boundary cases and malformed fields
  after valid prefixes. Generic composed transfers rely on the universal proof.
- All 230 project/adapter sources scan clean; all ten dependency pins/tracked
  sources clean. No toolchain/configuration/adapter/sibling/thesis/schedule
  edits. Successful evidence: `/Users/gregb/Documents/Codex/2026-11-20/advance-the-formal-proof-programme-for/work/`
  (`list-build.log`, `full-build.log`, `CountedListAudit.lean`,
  `final-axiom-audit.log`, `CountedListExamples.lean`, `examples.log`, source and
  dependency audits, validation summary). Failed diagnostic logs are excluded.

### 2026-11-20 UTC — Original-minor obstruction for Smith pair boundaries

- On clean main `acb8dd7`, asked whether the largest original minor pays for
  every boundary entry. A small integer search guided the witness selection.
  The kernel-checked `pair_boundary_exceeds_all_original_minors` proves a
  bound of 10 at every minor order and a boundary entry of magnitude 20.
- Read repository instructions and the shared START.md. A separate Start skill
  was absent from the checkout and exposed skill locations. Sourced env.sh and
  ran the published check.py successfully. Used its pinned Lean/Lake 4.35.0
  and guarded runner for `lake build PhdThesisLean.SmithOriginalMinorObstruction`
  and `lake build PhdThesisLean DiscreteMetricRegression` (9,361 jobs).
- Independent `#print axioms` on the new theorem, `decompose_valid`,
  `decompose_of_empty`, `polynomial_growth_iff`, `decompose_output_length_le`
  and `rhoMax_rational_smith` returned only propext, Classical.choice and
  Quot.sound. Scanned project Lean sources for prohibited proof shortcuts.
- Next bound the coefficients mixing original minors across pairs and later
  stages. Uniform binary-machine costs and optimizer composition remain open.


### 2026-11-20 UTC — Rectangular rational-data validation and row partitioning

- Started clean at `acb8dd7`, fetched and fast-forwarded `4324819`, preserving
  the upstream Smith original-minor obstruction. Read automation memory,
  registry, AGENTS, theorem status, TODO, current declarations/working tree,
  thesis agenda/addendum and the 13 November literature checkpoint.
- Added default-imported `RationalRectangularFields`,
  `RationalRectangularFieldsMachine` and `RationalRectangular`. Exact accepted
  language, actual count identity `r*(d+1)`, response/coefficient separation,
  retained field bits/suffix and output-length preservation are proved.
- Concrete six-stack finite TM2 consumes runtime unary dimensions and parsed
  field words. Column marks move to a restoration stack and are reused on each
  row. `step_cfg`, decreasing-potential `run` and `outputsInTime` charge all
  transitions, cleanup and reset: `4rd+21r+3d+4M+10`, hence `32(L+1)²` in complete
  stage input length. `originalDataOutputsInTime` gives `4S²+32S+14` in original
  combined bits, with positive row count. No unbounded arithmetic register,
  supplied runtime premise, or assumption of the rectangular count identity.
- `output_original_data` connects the exact counted-list output to the internal
  observation encoding under a fixed alphabet renaming. The stage requires
  already bounded unary dimensions and parsed fields. Original header routing,
  stage-input assembly/transfers, certificate-count agreement, threshold/final
  exhaustion and final checker composition remain open. Whole-verifier runtime,
  NP membership/completeness, hardness encoding bridge and later counting,
  transfer, sampling and applications remain pending. No SAT-counter hypothesis.
- Thesis comparison: partial machine ingredient of `prop:regression-np-complete`
  at unchanged thesis commit `3ed947f5c3f82710ab2e253d235e604e3a9e97de`;
  agenda/addendum hashes unchanged (`9a1de32f...b3768` / `25fa65a1...6c6`).
  No discrepancy, thesis correction, fresh external search or artifact audit.
- Targeted/full builds pass (9,364 jobs), with no new-module warnings.
  Independent 109-name audit: 101 new declarations plus eight old endpoints,
  67 standard-only and 42 axiom-free. Full-build reports: 1,557 standard-only,
  42 axiom-free, 551 existing warnings. Five kernel traces and 18,393 concrete
  stage executions pass, with independent split/count/group expectations and
  exact new-stage output/time/reset/private-stack checks. Detailed scope and
  cases are in THEOREM_STATUS; staged tests are not the missing routing machine.
- All 234 project/adapter sources scan clean, all ten pinned dependencies and
  tracked sources are clean, and diff checks pass. Updated THEOREM_STATUS/TODO.
  Evidence: `/Users/gregb/Documents/Codex/2026-11-21/advance-the-formal-proof-programme-for/work/`
  (`rectangle-build.log`, `full-build.log`, `RectangularAudit.lean`,
  `final-axiom-audit.log`, `RectangularExamples.lean`, `examples.log`, source and
  dependency audits and validation summary). Failed diagnostics excluded.
  No sibling/thesis/dependency/adapter/toolchain/schedule changes.


### 2026-11-21 UTC — original threshold/certificate suffix validation

`RationalPrefixRouting.lean`, `RationalTailAssembly.lean` and
`RationalCertificateTail.lean` close the certificate-dimension, threshold and
final-exhaustion obligations for the original binary suffix. The suffix begins
at the threshold and includes the original binary-counted certificate; the
expected column count is supplied in bounded unary form. For every such count
and every raw Boolean suffix, `output_success_iff` and `output_nil_iff` accept
exactly one valid stored threshold followed by exactly `d` valid stored
fractions with the canonical binary count header and no trailing symbols.
Signs, zero numerators, positive denominators, unreduced fields, ordering and
multiplicity are preserved. Malformed, oversized, truncated and mismatched
counts/fields reject. Empty certificates are supported.

The concrete three-stack prefix router changes the existing prefix delimiter
into pair tags in at most `2L+2` actual TM2 transitions. The five-stack assembly
machine loads the expected count, retains the threshold, consumes one mark per
certificate field, checks the final marker and exhaustion, and reorders the
output. `step_cfg` identifies every abstract step with one actual transition.
The decreasing potential is `4*count + 4*input.length + threshold.length +
saved.length + phaseWeight`. `Machine.outputsInTime` bounds all paths by
`5M+13`, including partial-output rejection, complete private-stack cleanup
and control reset. These are concrete finite-stack machines, not arithmetic
operation estimates or unbounded control registers.

`RationalCertificateTail.computableInPolyTime` composes the existing fraction
prefix and bounded counted-list parsers with the new routing and assembly
machines. All paired-machine preservation, copying and transfer costs are
included. The polynomial measures `d + rawSuffix.length`; no tight degree is
claimed for generic composition. `output_length_le` bounds output by twice
the raw suffix length, including rejection. `output_original` identifies the
exact existing internal certificate/threshold pair. `originalOutputsInTime`
charges this entire suffix pipeline by its proved polynomial evaluated at
`2S`, where `S` is the original combined input/certificate bit length, without
a positive-row premise.

Boundary: extracting both dimensions and routing the original data section
into `RationalRectangularFields`, retaining `d` and the rows while the suffix
machine runs, attaching the resulting certificate/threshold to those rows,
propagating rejection and composing `RationalRegressionInternal` remain open.
The `2S` bound does not execute construction of this suffix/dimension input.
Do not repeat suffix fraction parsing, certificate-count agreement or final
exhaustion in the next run. Whole-verifier runtime, NP membership and the
checked binary-rational hardness bridge remain pending. Semantic attainment
and polynomial certificate size remain complete. Counting circuits, conditional
algorithm transfers, sampling and the three applications remain pending.
No external SAT-counter hypothesis is used.

Thesis correspondence: a completed machine component of the binary-verifier
sentence in `complexity-regimes/eth-addendum.tex`, `prop:regression-np-complete`,
at unchanged thesis commit `3ed947f5c3f82710ab2e253d235e604e3a9e97de`.
Agenda/addendum SHA-256 values remain
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` and
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
The parser is prime-independent and admits zero columns; the enclosing thesis
statement has positive dimensions. No discrepancy or mathematical correction
was required. The latest recorded human-literature checkpoint (13 November,
nine days old) was read; no fresh literature search or external artifact audit
is claimed.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9367 jobs). Independent type/axiom audit
covers all 116 new explicit public declarations plus eight prior parser,
checker, certificate and hardness endpoints: 86 standard-only and 38
axiom-free reports. Full build: 1570 standard-only, 42 axiom-free reports,
551 existing warnings and no new-module warnings. Five complete staged
traces are kernel-checked. All 8,191 binary suffixes through length 12 are
checked at four expected dimensions against an independent bit-splitting oracle
(73,719 concrete stage executions). Another 517 constructed/malformed/boundary
suffixes pass six concrete stages (3,102 executions), and 13,116 arbitrary
three-symbol assembly inputs pass an independent delimiter-splitting oracle.
Total: 89,937 concrete executions, checking exact output, transition bounds,
reset and every private stack. Cases include signed/unreduced/repeated values,
129-bit numerators, counts `2^128` and `2^1024`, partial fields, zero dimensions,
and 1,000-bit trailing data. Generic noncomputable composition transfers rely
on the universal proof, not an execution test of that composed witness.

All 237 project/adapter Lean sources pass the prohibited-token scan; all ten
dependency pins and tracked sources are clean. Successful evidence is retained
in the 22 November projectless `work/` directory: `tail-build.log`,
`full-build.log`, `CertificateTailAudit.lean`, `final-axiom-audit.log`,
`CertificateTailExamples.lean`, `examples.log`, source/dependency audits and
`validation-summary.log`. Failed intermediate diagnostics are excluded.
Started clean at `101460f`; fetched origin without incoming changes and
preserved existing Smith work. No sibling, thesis, dependency, adapter,
toolchain or automation-schedule changes. Remote CI is not claimed.

## 22 November 2026 UTC — additive multiplier widths for Smith growth

Started from a clean generated work branch. Verified the authorized GitHub
origin, fetched main and checked ancestry before creating local main tracking
`bfa692fd1ed4d8fbdc458369d14f07926e057a7b`. Preserved the work branch.
The saved Start checks (`source /workspace/shared/theorem-provers/env.sh`,
`python3 /workspace/shared/theorem-provers/check.py`) verified Lean 4.35.0,
the recorded artifacts and representative imports. The refresh had no pin or
Lake configuration changes.

Used the guarded runner with the thesis environment and absolute pinned Lake
for `lake build PhdThesisLean.SmithMultiplierBudget` and `lake build PhdThesisLean`.
The module checks `budget_append`, `run_budget_bound` and
`polynomial_budget_iff`. Their `#print axioms` reports list only
`propext`, `Classical.choice` and `Quot.sound` or a subset. The library
audit also reports the same standard axioms for `decompose_valid`,
`decompose_of_empty` and `rhoMax_rational_smith`. Scanned 238 project and
adapter Lean sources for proof placeholders, unsafe code and axiom
declarations. The universal proofs cover rectangular and empty inputs.
No numerical experiment was needed.

Next bound the total multiplier charge in original input length by paying for
successive pairs and transferring the remaining budget between diagonal
stages. See the dated Smith plan entry for the exact equivalence and source.
The uniform machine and final optimizer composition remain open.

## 23 November 2026 — original binary dimensions and rational data pipeline

Started clean at `bfa692f`; fetched/fast-forwarded `0e4f82f`, preserving the
Smith multiplier-budget increment. Read AGENTS, current theorem status/TODO,
actual parser/checker declarations, working-tree changes, automation memory
and thesis specification. The latest recorded human-literature checkpoint is
13 November (ten days old); read it without claiming a fresh search or external
artifact audit. Thesis remains clean at
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`, with the unchanged agenda/addendum
hashes recorded in THEOREM_STATUS. No mathematical correction is needed.

Added default-imported `RationalDimensionRouting` and `RationalRecordPrefix`.
A concrete three-stack router keeps the unary count terminator so zero and
failure remain distinct; it runs in `2L+2` transitions with reset and cleanup.
`splitCount_eq_iff` checks the bounded canonical count language. The composed
`computableInPolyTime` starts from EVERY original Boolean word and executes
both bounded dimension parsers, both routers and counted rational-list parsing,
including all pair preservation and transfer costs. `complete_iff` identifies
exactly the successful stage markers, and `output_original` identifies both
dimensions and the existing `parsedData` word without altering any fraction
or suffix bit. The complete output has at most `8L+7` cells;
`originalOutputsInTime` charges the whole prefix machine in `P(S)` for original
combined input/certificate bits. Positive row count is needed only for the
original valid-input column capacity argument; zero columns are allowed.

This completes binary header reading and data-parser composition, not the
whole verifier. The remaining finite-machine conversion must turn the tagged
triple into the rectangle input while retaining `d`, carry validated rows
through the existing suffix machine, attach its certificate/threshold pair,
and propagate empty failure markers. Rectangular agreement, suffix validity
and exhaustion are not checked by this prefix, although their separate machines
are already proved. Original-format whole-verifier runtime, NP membership,
the checked binary-rational hardness bridge and NP-completeness remain open.
Later circuit/transfer/sampling/application milestones are pending. No external
SAT-counter assumption was introduced. Updated TODO with this exact next step.

Validation: targeted and full `lake build PhdThesisLean DiscreteMetricRegression`
pass (9,370 full-build jobs). Independent type/axiom audit covers all 47 new
explicit declarations plus nine earlier parser/checker/certificate/hardness
endpoints: 41 standard-only and 15 axiom-free reports. Full-build reports are
1,581 standard-only and 42 axiom-free, with 551 existing warnings and none in
the new modules. Four complete staged traces are kernel-checked. Independent
binary/delimiter oracles agree on 8,191 raw words through length 12 (73,719
actual stage executions, 1,949 complete prefixes), 684 constructed/boundary
records (6,156 executions), and 3,280 arbitrary tagged router words: 83,155
concrete executions in total. Exact output, transition bounds, state reset and
all private stacks are checked. Cases include zero dimensions, dimensions
`2^128` and `2^1024`, truncated/noncanonical fields, signed/unreduced/repeated
fractions, 129-bit numerators, 100 fields and 1,000-bit retained suffixes.
These staged tests do not execute the generic noncomputable composition
transfers; those are covered by the universal machine-composition proof.
All 240 project/adapter sources scan clean for prohibited tokens, all ten
pinned dependency checkouts have clean tracked sources, and diff checks pass.
Successful evidence is in the 23 November projectless `work/` directory:
`prefix-build.log`, `full-build.log`, `RecordPrefixAudit.lean`,
`final-axiom-audit.log`, `RecordPrefixExamples.lean`, `examples.log`,
source/dependency audit logs and `validation-summary.log`. Failed intermediate
diagnostics are excluded. Upstream Smith work is preserved; no thesis,
sibling, dependency, adapter, toolchain or automation-schedule changes.

### 24 November 2026 Sydney — Smith multiplier widths over one sweep

Can the sum of quotient widths be paid once from the selected column?
Proved the division width inequality, telescoped it through Euclidean
remainders, then retained the gcd width between successive row reductions.
Checked `SmithMultiplierBudget.gcdTrace_budget_credit`, `gcdTrace_budget_le`
and `sweepRows_budget`. The last also covers exact division and repeated targets.
The earlier global equivalence still needs an original-input bound across
perpendicular sweeps and stages. Next bound their combined incoming arm widths.

Based on verified origin/main 5c7afe4. Used the pinned runtime check, targeted
`lake build PhdThesisLean.SmithMultiplierBudget`, library build
`lake build PhdThesisLean`, prohibited-token scan and declaration axiom audit.
Read the existing composition-time API in the pinned dependency read-only.
The plan records the human-review evidence and its scope.


## 24 November 2026: original binary data-to-rectangle composition

- Started clean at `5c7afe4`; fetched and fast-forwarded `5b45cd6`, preserving
  upstream Smith work. Read automation memory, current declarations/status,
  repository guidance, working changes, thesis specification and the recorded
  13 November literature checkpoint. That checkpoint is eleven days old;
  no fresh external search or external artifact verification is claimed.
- Added default-imported `RationalRectangleAssembly` and `RationalRecordData`.
  A concrete four-stack TM2 checks terminated dimension words, duplicates the
  column count and constructs the rectangular input in at most `4L+10` steps,
  including all rejection cleanup and reset. Complete original binary parsing,
  assembly, copying, rectangular validation and transfers now compose in
  polynomial time. Exact raw acceptance is characterized by canonical bounded
  dimensions, valid counted fraction fields and count `r*(d+1)`.
- The result retains unary `d`, exact internal observation rows and the raw
  threshold/certificate suffix; output length is at most `8L+7`.
  `output_original` and `originalOutputsInTime` identify and execute the full
  pipeline from original input/certificate bits, requiring positive row count
  only for the original-record correspondence. Zero columns, arbitrary rank,
  repeated/conflicting observations and unreduced stored fractions are allowed.
- Compared with the binary-verifier component of `prop:regression-np-complete`
  at thesis `3ed947f5c3f82710ab2e253d235e604e3a9e97de`; agenda/addendum hashes
  unchanged. No discrepancy or mathematical correction. Semantic attainment and
  witness size remain complete; whole-verifier runtime, NP membership and the
  binary-rational hardness bridge remain open. No external SAT hypothesis.
- Validation: full 9,372-job build; independent audit of 61 new explicit names
  plus nine prior endpoints (50 standard-only/20 axiom-free); five kernel traces;
  164,055 concrete stage executions against independent oracles. All 242 project
  and adapter sources scan clean; all ten dependency pins/tracked sources clean.
  Full build has 1,593 standard-only/42 axiom-free reports and 551 existing
  warnings, none new. Successful evidence is in the 24 November projectless
  `work/` directory; failed diagnostics are excluded.
- Next: split the retained row/data-end/suffix stream, preserve rows during
  `RationalCertificateTail`, guard failures, attach certificate/threshold to the
  rows and compose `RationalRegressionInternal`. The original data routing and
  rectangular stages are no longer open; suffix count/exhaustion already have
  their own machine. Later counting circuits, conditional transfers, sampling
  and applications remain pending. No sibling, thesis, dependency, adapter,
  toolchain or schedule changes.

### 25 November 2026 Sydney — Smith first-turn bit widths

- Question: can the first perpendicular arm be charged to the original dense
  bit string? Proved injectivity of the row-major field positions in the
  selected column, summed their framed costs, and carried the actual multiplier
  budget through the existing five-matrix state bound.
- Checked `SmithMultiplierBudget.initial_column_budget` (≤18L) and
  `SmithMultiplierBudget.initial_turn_width` (≤number of targets · (19L+1)).
  Commands: sourced the published env, ran its `check.py`, then used the
  guarded pinned Lake for `build PhdThesisLean.SmithMultiplierBudget` and
  `build PhdThesisLean`. The module's two new `#print axioms` reports list
  propext, Classical.choice and Quot.sound. The changed Lean file passed the
  prohibited-token scan. No computational examples are used as proof.
- Latest human review consulted via the 21 November handoff and the plan's
  22 November verification. Next: pay for repeated changes to the same fields
  during isolation without applying the first-turn growth factor at each turn.
  Global output bits, uniform machine running time and optimizer composition
  remain open.

## 25 November 2026: total original binary regression-record parser

- Started clean at `5787ca2`; fetched and fast-forwarded `3564e07`, preserving
  Smith first-turn bit bounds. Read current guidance, status, changes, declarations,
  automation memory, thesis specification and the 13 November literature review.
  That recorded review is twelve days old; no fresh external search or artifact
  replay is claimed.
- Added default-imported `RationalRecordRouting`, `RationalRecordValidation`
  and `RationalRecordParser`. The new four-stack partition takes `2L+3`
  transitions, preserving the data-end marker with the rows and routing retained
  unary `d` with the raw suffix. Actual suffix validation runs while rows are
  preserved. A three-stack joint rejection guard takes `2M+2` transitions and
  clears either failure. All copying, transfers, reversals and reset/cleanup
  are included in the complete original-bit polynomial.
- `validated_iff` and final parser success/nil theorems characterize every raw
  word: canonical bounded dimensions, valid rectangular data count `r*(d+1)`,
  valid threshold, exactly `d` certificate fractions and complete exhaustion.
  The parser returns exact retained rows/certificate/threshold or empty failure;
  output is at most `16L+14`. `originalOutputsInTime` consumes only the original
  input/certificate bits and requires positive rows for correspondence, allowing
  zero columns, rank deficiency, repeats, conflicting responses and unreduced
  stored fractions. No arithmetic-cost assumption or external SAT hypothesis.
- Thesis correspondence: binary-verifier ingredient of
  `prop:regression-np-complete` at unchanged thesis `3ed947f5c3f82710ab2e253d235e604e3a9e97de`;
  agenda/addendum hashes unchanged. No discrepancy or mathematical correction.
  This closes parsing/validation, not loss evaluation or NP membership.
- Full 9,375-job build passes; independent audit of 79 new explicit names and
  nine prior endpoints gives 67 standard-only/21 axiom-free reports. Full build
  has 1,608 standard-only/42 axiom-free reports and 555 existing warnings, none
  new. Six kernel traces and 224,698 concrete executions pass independent oracles,
  exact output/time and full cleanup/reset. All 245 source files scan clean;
  all ten pins/tracked dependencies clean. Successful evidence is in the dated
  projectless `work/` directory; failed intermediate diagnostics are excluded.
- Next: prove every successful parse supplies a compatible typed internal source;
  relabel/reorder retained words, branch empty rejection to false, and compose
  `RationalRegressionInternal` with charged transfers. Then NP membership and
  the binary-rational hardness encoding bridge. Do not repeat original parsing,
  row preservation, suffix count/exhaustion or joint rejection. Later circuits,
  conditional transfers, sampling and applications remain pending. No sibling,
  thesis, dependency, adapter, toolchain or schedule changes.

### 2026-11-25 UTC — Pivot credit across later Smith turns

Can each later arm inherit the preceding pivot credit? Applied the sweep
bound to the actual transposed midpoint, proved budget invariance under
instruction transposition, then telescoped over consecutive pairs and
specialized to the computed isolation pass count. Checked declarations:
`SmithMultiplierBudget.crosses_budget_credit` and `isolate_budget_credit`.
The missing-pivot case already has an empty trace. Next bound the accumulated
nonpivot target charges in original framed binary input bits. This supplies
neither a stage-transfer bound nor a machine runtime.

Saved runtime check passed. Guarded pinned Lake ran
`build PhdThesisLean.SmithMultiplierBudget` and `build PhdThesisLean`.
Both builds passed. Both headline axiom prints list only propext,
Classical.choice and Quot.sound. The changed Lean source passed the
prohibited-token scan and `git diff --check`. Consulted the recorded
21 November Sydney human review and its 22 November Ji v2 source check.


## 26 November 2026: complete original-bit rational-loss verifier

- Started clean at `18eb3ce`; fetched/fast-forwarded `5754c52`, retaining Smith
  pivot-credit work. Read guidance, current status/declarations/changes, thesis,
  automation memory, the 13 November literature checkpoint and the Smith plan's
  record of the 21 November review / 22 November Ji check. No fresh external
  search or independent artifact replay; no schedule changes.
- Added default-imported `RationalRecordSource`, `RationalRecordAssembly`, and
  `RationalBinaryVerifier`. Every successful raw parse supplies compatible typed
  rows/certificate with literal fraction preservation. A five-stack machine
  reorders the source in at most `2L+5` transitions, including reset/cleanup and
  fixed rejection output. Empty failure maps to an empty source with threshold
  -1, whose arithmetic check is proved false.
- `computableInPolyTime` executes the whole original binary verifier, including
  parsing, shape/count/exhaustion checks, arithmetic and all transfers.
  `check_invalid`, `check_true_iff`, `check_stored_values`, `check_correct` and
  `originalOutputsInTime` prove total rejection, exact arithmetic on unreduced
  fields and thesis correspondence at `P(totalBits)`. Intermediate source length
  is at most `16L+21`. `shortOriginalOutputsInTime` charges short witnesses to
  `P(12L³+10L+1)` in instance bits; `threshold_iff_short_verifier` joins the size
  and semantic milestones. No runtime assumption or external SAT hypothesis.
- Thesis `prop:regression-np-complete` at unchanged commit
  `3ed947f5c3f82710ab2e253d235e604e3a9e97de`; agenda/addendum hashes unchanged.
  No mathematical discrepancy. Whole-verifier runtime is complete; formal NP
  membership, the binary-rational hardness bridge and affine composition remain
  open, as do the later counting, transfer, sampling and application milestones.
- Full 9,378-job build passes; independent audit covers 66 new declarations plus
  nine prior endpoints (65 standard-only, ten axiom-free). Full build has 1,627
  standard-only/42 axiom-free reports and 555 existing warnings, none new. Fifteen
  kernel examples and 222,651 concrete parsing/assembly executions pass output,
  time and cleanup/reset checks. Generic transfers and the complete arithmetic
  composition rely on universal proofs, not simulation. All 248 project/adapter
  sources scan clean; all ten pinned dependencies/tracked sources are clean.
  Failed intermediate diagnostics are excluded. No sibling, thesis, dependency,
  adapter, toolchain or configuration changes. Evidence: dated projectless work.
- Next: instantiate a binary rational NP language and its verifier, including
  arbitrary-certificate soundness and library pair packing; prove the checked
  hardness-encoding bridge and affine result. Do not repeat the completed
  original parser, compatibility, assembly, rejection or checker composition.

### 27 November 2026 Sydney — Smith target exposure

- From main `62cbb426f191ac5fa6872c72b49c837110ae517e`, tested whether a
  linear allowance in the original wire length suffices after turning from
  column to row. Chose a two-row input where one Euclidean quotient enters
  every remaining column. Symbolic reduction of the actual controller and
  an exact count using the dependency's binary-length lemma give n(n+1)
  exposed magnitude bits for 9n+17 input bits.
- Checked `SmithExposureLower.turn_entry`, `turn_width`, `input_length`
  and `no_linear_turn_bound` with `lake build PhdThesisLean.SmithExposureLower`
  and `#print axioms`. The audit reports only propext, Quot.sound and, for
  the finite sums, Classical.choice. The project source scan found no
  prohibited declarations or placeholders across 249 Lean files. The full
  `lake build PhdThesisLean` succeeded (9,377 jobs). The shared runtime passed
  `python3 /workspace/shared/theorem-provers/check.py` after fetching main.
- Next investigate how often a long quotient is copied into later arms
  and whether the cumulative charge admits a fixed polynomial. The
  all-stage budget, uniform machine and optimizer composition remain open.

### 27 November 2026 Sydney — ordinary rational regression NP membership

- Started clean at `62cbb42`; fetched/fast-forwarded `7b29c1e` and preserved
  the concurrent Smith target-exposure work. Read guidance, status, changes,
  theorem declarations, thesis specification and dated literature findings.
- Added default-imported `RationalCertificateSoundness` and `RationalRegressionNP`.
  Proved fixed-instance soundness for every binary certificate word, retaining
  unreduced fractions and requiring the exact count and complete exhaustion.
  The actual two-pass pair-tag remover takes `2S+2` transitions; its composition
  with the whole verifier charges all transfers. The short certificate bound
  is `12L³+9L+1` in original instance bits.
- `RationalRegressionNP.inNP` closes ordinary membership in the pinned library
  NP class. `accepts_original_iff` proves the thesis correspondence for positive
  rows and any number of columns. Instances are canonical binary-word subtypes;
  their semantic decoder is not a machine-cost premise. All certificate words
  are legitimate verifier inputs. No external SAT-counter assumption.
- Targeted/full `lake build PhdThesisLean DiscreteMetricRegression` passed
  (9,381 jobs); independent audit checked all 29 new public declarations plus
  nine prior endpoints/classes, all standard axioms only. Full build: 1,644
  standard-only and 42 axiom-free reports, 555 existing warnings, none new.
  Fourteen kernel examples passed, including two concrete tag-removal traces.
  All 251 project/adapter sources scan clean; all ten dependency pins/tracked
  sources are clean. Successful evidence is in dated projectless `work/`.
- Thesis `3ed947f5` and agenda/addendum hashes are unchanged; no discrepancy or
  mathematical correction. Reused the 13 November review (fourteen days old)
  and recorded 21/22 November findings, without a fresh search/artifact replay.
  Previous verifier CI `45696012803` and Smith CI `45877451559` passed.
- Next: actual dense binary-rational encoding reduction and affine membership.
  Binary variable labels need compaction before dense expansion, or use the
  already hard unary-index language with a polynomial conversion; handle empty
  rows. NP-completeness and later conditional milestones remain open. No
  sibling, thesis, dependency, adapter, toolchain or schedule changes.

### 27 November 2026 UTC — actual Smith first-cross multiplier bits

- Refreshed clean main to `a54acd9` and checked the shared pinned runtime with
  `python3 /workspace/shared/theorem-provers/check.py`. Consulted the 21
  November Sydney review and its 22 November source check recorded in the
  Smith plan. The pinned binary-list API supplies the magnitude-length lemma.
- Asked whether the 9n+17-bit family's quadratic exposure persists in the
  emitted trace. Expanded the two signed Euclidean steps, then proved by
  induction that distinct divisible targets retain their incoming quotients.
  The perpendicular sweep costs n(n+2) and the whole first cross n²+3n+17.
- Checked `divisible_sweep_budget`, `turn_row`, `perpendicular_budget` and
  `first_cross_budget` with `lake build PhdThesisLean.SmithExposureLower`
  and `#print axioms`. Only propext, Quot.sound and Classical.choice occur.
  The complete `lake build PhdThesisLean` passed (9,379 jobs).
  Scanned 251 Lean sources for prohibited tokens; the sole lexical hit
  is the word “axiom” in an existing documentation comment.
- Next seek an original-input bound across successive pivot changes and
  stage transfer. This example now accounts for its own multiplier costs.
  The uniform decomposition machine and optimizer composition remain open.

### 28 November 2026 — affine binary rational regression is in NP

- Started clean at `a54acd9`; fetched/fast-forwarded `411b408`, preserving the
  Smith first-cross multiplier result. Read repository guidance, current
  declarations and changes, thesis specification and dated literature findings.
- Added default-imported `RationalAffineData` and `RationalAffineNP`. The
  three-stack insertion machine adds the unit column and retained count mark
  in at most 10M+4 stage transitions with complete cleanup. Its original-word
  correspondence retains every threshold/certificate suffix verbatim.
- `RationalAffineNP.inNP` packages the full original-bit machine and existing
  affine minimizer-size bound, `28(L+1)³+9(L+1)+1`, in the pinned NP class.
  Soundness covers all certificate words, including unreduced fractions;
  `accepts_original_iff` matches the affine thesis objective. Whole-machine
  runtime, including all parsing, arithmetic and transfers, is polynomial in
  original combined bits; the short clock is P(28(L+1)³+10(L+1)).
- Targeted/full `lake build PhdThesisLean DiscreteMetricRegression` passed
  (9,383 jobs). Independent audit of 72 new public declarations plus nine prior
  endpoints/classes: 72 standard-only and nine axiom-free. Full build: 1,661
  standard-only and 42 axiom-free reports, 555 existing warnings, none new.
  Thirteen kernel examples and 11,231 actual insertion-machine executions passed
  with independent output/time/reset/private-stack checks. All 253 project/adapter
  sources scan clean; all ten dependency pins/tracked sources are clean.
- Thesis `3ed947f5` and agenda/addendum hashes unchanged; no discrepancy or
  mathematical correction. Reused the 13 November review (fifteen days old)
  and recorded 21/22 November findings, without fresh search/artifact replay.
  Prior NP CI `45891437579` and Smith CI `46054670303` passed.
- Next: checked dense binary-rational hardness reductions for both models,
  using compact labels or the already hard unary-index source, handling empty
  rows and preserving affine intercept pinning. Both NP memberships are now
  complete; NP-completeness and later conditional milestones remain open.
  No external SAT-counter assumption, sibling, thesis, dependency, adapter,
  toolchain or schedule changes. Evidence is in dated projectless `work/`.

### 29 November 2026 — sparse-to-dense hardness conversion and bit bound

- Started clean at `a602e52`; fetched origin with no incoming change. Read
  instructions, current declarations/status/changes, thesis and dated literature
  records. Prior affine NP CI `46064547699` is confirmed successful.
- Added default-imported `RationalDenseReduction`. Its single conversion from
  the already hard unary-index source preserves ordinary and affine acceptance.
  It uses exactly L dense columns, retains every nonempty source row, and handles
  empty row lists separately. In particular, affine intercept-pinning zero rows
  are retained; empty-input padding preserves acceptance, not every affine loss.
- Proved a complete binary-output bound `2L³+9L²+13L+8`, in actual source symbols,
  covering dimensions, signs, denominators, framing, zeros and threshold. This
  closes semantic/size obligations; no serializer runtime or NP-completeness
  claim is made. Next build the finite-machine witness for this exact `convert`
  and compose both hardness results with their existing NP memberships.
- Targeted/full build passed (9,384 jobs). Independent audit of 37 new public
  declarations plus seven prior endpoints: 40 standard-only and four axiom-free.
  Full build: 1,664 standard-only/42 axiom-free reports, 551 existing warnings,
  none new. Thirteen kernel examples and 5,683 independent count/residual/bit-word
  oracle cases passed; these evaluations are not machine execution evidence.
  All 254 project/adapter sources and ten dependency pins/tracked sources passed
  their audits. Failed intermediate elaborations are excluded.
- Compared with the hardness-composition step of `prop:regression-np-complete`;
  thesis `3ed947f5` and agenda/addendum hashes unchanged. No discrepancy or thesis
  edit. Reused dated 13/21/22 November literature records without a fresh search
  or artifact replay. No external SAT hypothesis, sibling, dependency, adapter,
  toolchain or schedule changes. Exact next obligation recorded in TODO.
- Evidence: dated projectless `work/`, including full build, independent axiom
  audit, `DenseExamples.lean`, `examples-final2.log`, and source/dependency scans.

### 30 November 2026 — finite sparse coefficient and binary field machines

- Started clean at `5f2f6ce`; fetched/fast-forwarded `05bdee8`, preserving the
  two-row Smith numerator result. Read guidance, status, changes, declarations,
  thesis and dated literature records. Prior size/Smith CI runs passed.
- Added default-imported `RationalDenseCoefficient` and
  `RationalDenseCoefficientBinary`. A six-stack finite TM2 computes a runtime
  coordinate's signed coefficient in 3S transitions, with all matching repeated
  literals and cancellation retained. Its full run resets control and clears
  private stacks. A second finite machine emits the exact original binary
  rational field, including sign, framing and denominator one.
- The composed endpoint has the explicit clock `100(S+1)²+7S+4`, including the
  physical intermediate transfer. `query_length` charges S≤2L+2 to the full
  unary source length for padded rows and coordinates 0..L. This does not
  execute query generation or the outer dense matrix traversal. Those plus
  dimension/count/threshold assembly remain before both hardness compositions
  and NP-completeness; the checked per-field machine must be reused.
- Targeted/full build passed (9,386 jobs). Independent audit of all 68 new
  explicit declarations plus seven prior endpoints: 58 standard-only and
  17 axiom-free. Full build: 1,676 standard-only/42 axiom-free, 551 existing
  warnings and none new. All 256 project/adapter sources and all ten dependency
  pins/tracked sources passed their audits.
- Sixteen kernel examples and 33,296 concrete component executions passed.
  Scans use an independent signed-occurrence oracle and check exact time,
  reset and all stacks; binary serializers use independent binary framing and
  check the clock, halting and all stacks. Serializer state reset and composed
  transfer follow from the universal proofs. Failed diagnostics are excluded.
- Compared the precise component with the hardness step of
  `prop:regression-np-complete`; thesis commit and agenda/addendum hashes are
  unchanged. No thesis correction, SAT-counter assumption, sibling, dependency,
  adapter, toolchain or schedule change. Reused stale 13 November and dated
  21/22 November literature records without a fresh search or artifact replay.
- Evidence: dated projectless `work/`, including full build, independent axiom
  audit, `CoefficientExamples.lean`, `examples.log` and source/dependency scans.

## 30 November 2026 UTC — second Smith pivot on two rows

- Question: can the original entry widths pay for the whole second isolator
  when the first midpoint pivot is nonzero and divides its row?
- Used the signed two-column numerator to bound each bottom width and then
  summed. Proved that already-isolated zero additions preserve all five state
  matrices, and followed the executable branch count to charge the extra pass.
  For N ≥ 2 the result is 18[(N−1)(1+h₀)+H−h₀]+2N multiplier-charge units.
- Checked declarations in `SmithMinorFamily`: `twoRow_cross_trailing_width`,
  `twoRow_last_isolate_budget`, `twoRow_second_isolate_budget`. All three
  `#print axioms` reports list only propext, Classical.choice and Quot.sound.
  Ran shared `check.py`, guarded `lake build PhdThesisLean.SmithMinorFamily`,
  full guarded `lake build`, and a prohibited-token scan of all 256 tracked Lean
  files. Both builds passed. The sole match
  is the word “axiom” in an existing documentation comment.
- Used the recorded 21 November human review and 22 November targeted source
  reading; no newer weekly review was located in this checkout. The computed
  lower-bound family was unnecessary for the upper bound and remains unproved.
- Next investigate the first nonexact perpendicular sweep. Its column mixing
  breaks the numerator identity used here. Uniform runtime and optimizer
  composition for `thm:max-polytime` remain open.

## 2026-12-01: Complete sparse-to-dense row machine

- Read the automation record, repository guidance/status/current declarations,
  clean working tree and thesis specification. Fast-forwarded `3516ea5` to
  `e95af3b`, preserving concurrent Smith work; predecessor CI runs passed.
- Closed executed query generation and complete coefficient traversal for a
  runtime unary dimension and sparse row. `RationalDenseRow.outputsInTime`
  proves the actual composed clock `200(S+1)³`, including every copy, embedded
  coefficient call, transfer, collection, reversal and cleanup. Exact output
  equals the original dense conversion's response-first row (`bits_dense_row`).
- Original-source row preparation, the outer row traversal, dimension/data-count
  headers and threshold serialization remain open. Do not repeat the complete
  row converter. NP membership remains complete for both models; dense hardness
  and NP-completeness are still pending. No SAT-counter hypothesis is used.
- Full build passed (9,389 jobs); all 87 new declarations and seven prior
  endpoints independently audited, 81 standard-only and 13 axiom-free reports.
  Full build has 1,689 standard-only/42 axiom-free reports and 551 existing
  warnings, none new. All 259 project/adapter sources and ten dependency pins
  passed their audits. Ten kernel examples, two universal endpoint examples,
  5,272 concrete generator runs and 5,272 independent binary-word checks passed.
  Concrete tests do not simulate the composed traversal; its run is proved.
- Compared with the hardness-composition step of `prop:regression-np-complete`;
  thesis commit and agenda/addendum hashes unchanged. No discrepancy or thesis
  correction. No sibling, dependency, adapter, toolchain or schedule changes.
- Evidence: 1 December projectless `work/`, including full build, independent
  axiom audit, `DenseRowExamples.lean`, `examples-checked.log`, source/dependency
  scans and `validation-summary.json`. Failed intermediate logs are excluded.

## 2 December 2026 Sydney — nondividing first Smith pivot

- Question: does the original tail-width estimate survive column mixing?
  Followed the full determinant through integer transvections and expanded
  the isolated row. For a nonzero final pivot on a 2×2 input this bounds
  the remaining entry directly in the original four widths.
- Tested the rectangular extension on rows (2,1,1,1,1,1) and
  (0,1024,0,0,0,0). The kernel proves that the proposed allowance is 31
  while both the cross and full-isolator bottom tails occupy 56 bits.
- Checked `square_run_det`, `square_isolate_det_transfer`,
  `twoByTwo_isolate_trailing_width`, and `mixed_tail_exceeds_exact_allowance`
  in `SmithMinorFamily`. Their axiom reports contain only `propext`,
  `Classical.choice` and `Quot.sound`.
- Next bound how much width later targets inherit from a mixed pivot
  column. The general rectangular growth bound, five-output machine
  runtime and final optimizer composition remain open.
- Ran the shared startup `check.py` before and after the checkout refresh,
  guarded `lake build PhdThesisLean.SmithMinorFamily` (3,224 jobs), guarded
  `lake build` (9,387 jobs) and an independent Lean import with four
  `#print axioms` commands. All passed. Scanned all 259 tracked Lean files
  for prohibited tokens. The only match was an existing documentation comment.


## 2 December 2026 Sydney — executed original sparse-source preparation

- Read automation memory, current guidance/status/declarations/changes and both
  thesis specifications. Started clean at `04e1428`, fetched/fast-forwarded
  `07de661`, and preserved the nondividing Smith-pivot work. Both predecessor
  exact-commit CI runs passed.
- Closed original-source preparation with `RationalDenseSource`. The finite
  seven-stack machine scans/counts the complete unary source length L, separates
  the threshold, counts/preserves the data rows, pads only an empty row list,
  and emits every exact row/dimension query with unary r, L, T headers.
  `outputsInTime`/`computableInPolyTime` prove at most `10(L+1)²` transitions,
  including counter copying/restoration, header emission and complete cleanup.
  `prepared_length` separately bounds the intermediate output by `5(L+1)²`.
- Next retain those headers while traversing the existing complete row converter,
  concatenate its binary output, compute/serialize r*(L+1), and emit the original
  binary dimensions and rational threshold. Charge all physical transfers.
  Do not repeat source preparation. Dense NP-hardness and NP-completeness remain
  pending; both NP memberships remain complete. No SAT-counter hypothesis used.
- Full build passed (9,390 jobs). Independent audit of all 34 new declarations
  and seven prior endpoints: 37 standard-only and four axiom-free reports.
  Full build: 1,697 standard-only/42 axiom-free, 555 existing warnings, none new.
  All 260 project/adapter sources and ten dependency pins passed their audits.
  Seven kernel examples, one universal endpoint, a snapshot identity and 7,579
  concrete executions passed independent output/time/reset/stack/size checks.
  The snapshot identity justifies avoiding interpreter closure accumulation in
  tests. Failed earlier diagnostics are excluded from verification evidence.
- Compared with the hardness-composition part of `prop:regression-np-complete`;
  thesis commit and agenda/addendum hashes unchanged. No mathematical discrepancy
  or thesis correction. No sibling/dependency/adapter/toolchain/schedule changes.
- Evidence: 2 December projectless `work/`, including `source-build-final.log`,
  `full-build.log`, `final-axiom-audit.log`, `examples-success.log`, both audit
  sources, source/dependency scans and `validation-summary.json`.

## 2026-12-03 — P-adic regression: original source to binary dense data

- Started clean at 3936380; fetched and fast-forwarded d8b5f30, retaining the
  upstream Smith changes. Read AGENTS, status, TODO, current source and changes,
  automation memory, and the unchanged thesis agenda/addendum. The local latest
  literature checkpoint is 13 November (twenty days old); no fresh search or
  external artifact audit is claimed. Predecessor and upstream push CI passed.
- Added default-imported `RationalDenseRows` and `RationalDenseData`.
  `body_run`, `iteration_cycle`, `run_bounded` and `headers_run` establish actual
  embedded row execution, input loading, collection, reversal and header
  retention. `RationalDenseData.outputsInTime`/`computableInPolyTime` compose
  original source preparation and all-row conversion in `6000(L+1)^4` actual
  TM2 transitions, including physical transfers, reset and private cleanup.
- `output_eq` proves literal equality of the data suffix with all canonical
  rational fields of the existing dense conversion, in response-first row order.
  Repeated rows, empty rows, missing coordinates, signed cancellation and the
  prior empty-source padding are retained. The three headers remain Boolean
  unary fields; final binary record assembly is still open.
- Next: consume those headers, compute/serialize r*(L+1), serialize r and L,
  preserve the data stream and append T/1 in the original binary codec, with
  actual machine time. Then compose both dense hardness results with the
  completed NP memberships. The full thesis proposition remains Partial.
  No SAT-counter hypothesis, new axiom, arithmetic-cost premise, thesis change,
  sibling edit, dependency/toolchain change or schedule change was introduced.
- Seven kernel examples and two universal runtime/correspondence checks pass.
  7,577 semantic output-word comparisons against independent source-length,
  padding, signed-occurrence and framing oracles pass, including thresholds
  1,024, labels 1,000, 1,000 repeated terms, cancellations and 1,000 empty rows.
  These tests do not simulate the composed machine; its universal execution
  theorem is the runtime evidence. Failed intermediate logs are not validation.
- Independent audit checks 45 public explicit new declarations and six earlier
  source/row/correctness/NP endpoints: 48 standard-only and three axiom-free
  reports. Private simulation proofs are covered transitively. The 262 project
  and adapter sources contain no prohibited proof tokens; all ten pinned
  dependencies match the manifest and have clean tracked sources.
- Evidence: 3 December projectless `work/` contains `full-build.log`,
  `DenseDataAudit.lean`, `final-axiom-audit.log`, `DenseDataExamples.lean`,
  `examples.log`, source/dependency audit scripts and logs, and validation JSON.
  User-facing report: `outputs/proof-progress-2026-12-03.md`.
- Final full build passes with 9,392 jobs, 1,709 standard-only/42 axiom-free
  reports and 551 inherited warnings (none in the two new modules). Statement
  comparison matches the thesis hardness-composition ingredient, not the full
  proposition. A final cleanup removed an unused simp argument; the full build
  and axiom audit were repeated on that source before commit.


## 4 December 2026 — rational binary NP-completeness

Closed the final encoding-machine bridge and both NP-completeness proofs.
`RationalDenseAssembly.outputsInTime` executes all outer record arithmetic,
framing and output in `300(r+d+T+2)^4+4z` transitions.
`RationalRegressionComplete.computableInPolyTime` gives `50000(L+1)^4`
transitions from original unary source to the exact binary rational record.
`RationalPositiveComplete` supplies ordinary/affine NP-completeness at the
thesis's exact r,d ≥ 1 boundary, preserving input words and existing verifiers.
`prop:regression-np-complete` is now Complete; later conditional counting,
sampling and compiler applications remain open. No external SAT hypothesis.

Full build 9,395 jobs; independent 67-declaration standard-only axiom audit;
265-source prohibited-token scan and ten dependency checks pass. Seven kernel
examples, three universal endpoints, 7,577 independent binary-record checks
and 195 complete assembler executions pass. Full build has 551 inherited
warnings and none new. Thesis clean and unchanged at 3ed947f5, source hashes
unchanged; no mathematical correction. Current status entry records exact
correspondence and evidence. Reused stale 13 November literature checkpoint;
no fresh external compatibility audit. Preserved upstream f846849 Smith work,
all sibling repositories and schedules. Next: linear unique-extension balanced
population-count/3-CNF construction, not more rational bridge work.

## 5 December 2026 — parsimonious circuit encoding

Closed the gate-equivalence/unique-extension obligation in the proof of
`prop:sparse-compiled-subexp`. `CountingCircuitCNF` compiles acyclic binary
truth-table and constant gates to four width-three clauses each, with an
output unit clause. `Circuit.parsimonious_encoding` proves exact n+g variables,
4g+1 clauses and equality of the satisfying-assignment and accepted-input
counts. `unique_extension` and `acceptingEquiv` prove the actual extension
bijection. Zero-input constants, unused inputs and repeated gate inputs are
covered. Consecutive `Fin` renumbering preserves counts but is noncomputable;
no compiler runtime or binary-machine bridge is claimed.

Full build, all-36-new-declaration plus two earlier-endpoint axiom audit,
266-source scan and ten dependency checks pass. Audit: 27 standard-only,
11 axiom-free; full build: 1,725 standard-only, 42 axiom-free, 553 warnings
(551 inherited plus two new mathlib import-style advisories). Nine kernel
examples, one universal example and 512 actual emitted CNFs evaluated on all
32,768 assignments pass independent semantic/count/unique-extension/size
oracles. No new axiom, unfinished proof or external SAT-counter assumption.

The full conditional proposition remains Partial. Next: balanced population
count with sum semantics and a linear gate bound, then local finite-domain
circuits/comparator, concrete compiler runtime, and explicit-counter time/space
transfers. Sampling and applications remain open. Thesis clean at 3ed947f5,
agenda/addendum hashes unchanged; no mathematical discrepancy. Started at
4d9fcad, fast-forwarded 03a4fc3 and preserved its Smith work; both prior CI
runs passed. No siblings, dependencies, toolchain, adapters or schedules changed.
Evidence and detailed correspondence: 5 December entry in THEOREM_STATUS and
projectless work/ files. The historical literature checkpoint was read; no new
external literature or SAT artifact compatibility audit is claimed.


### 6 December 2026: linear balanced population-count circuits

`BalancedPopulationCount` constructs actual acyclic binary/constant circuits
in the existing `CountingCircuitCNF.Circuit` syntax. `full_value` verifies a
five-gate full adder, and `add_correct` verifies a ripple adder with exactly
five gates per operand bit and a retained carry. Sequential circuit composition
preserves evaluation and adds the actual syntactic gate counts.

`count_correct` proves that the balanced tree computes the sum of its leaf
bits. At height h it returns h+1 bits. `gateCount_exact` establishes the exact
identity G(h)+5h+11 = 11*2^h, including all per-adder constant carry gates.
This closes the linear gate bound directly, without assuming a size bound
or replacing it with an arithmetic-operation estimate.

`population_correct` handles an arbitrary list of m input wires, preserving
order and multiplicity. It pads a complete tree with one constrained false
wire, so padding introduces no independent choices. Empty lists return zero;
repeated and unused input wires are allowed. For m>0 the chosen height is
floor(log2 m)+1, with at most 2m leaves; the empty case uses one false gate.
`population_gates` proves at most 22m+1 actual gates. `population_cnf` composes
with the previous truth-table encoding: at most n+22m+1 variables and
88m+4 clauses, all of width three, with exactly one gate extension for each
original input assignment. These clauses enforce the sum circuit; they do
not yet enforce a threshold predicate.

This completes the balanced population-count component of the proof of
`complexity-regimes/eth-addendum.tex`, `prop:sparse-compiled-subexp`, especially
its lines 143–146. The full proposition remains Partial. Next: construct
finite-domain validity and bounded-arity predicate circuits, add the threshold
comparator, and compose the entire counting-preserving threshold encoding with
O(n+m) variables and clauses. Concrete binary serialization and compiler
machine time remain separate obligations, followed by the explicit-hypothesis
optimisation/counting/recovery time and space transfers. Sampling and the three
applications remain open. No SAT-counter hypothesis is used by this increment;
no external artifact compatibility or ETH-refutation claim is made.

Thesis comparison: unchanged clean thesis commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`; agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`
and addendum SHA-256
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
The construction matches the stated balanced binary-adder argument. No
mathematical discrepancy or thesis correction was needed.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,397 jobs). Independent type/axiom audit of
all 39 new explicit declarations plus the two positive-dimension rational
NP-completeness endpoints gives 26 standard-only reports and 15 axiom-free
reports. The standard axioms are only `propext`, `Classical.choice`,
`Quot.sound`. Full-build reports are 1,730 standard-only and 42 axiom-free;
all 553 warnings are inherited, with none in the new module. All 267
project/adapter Lean sources pass the prohibited-token scan. All ten
dependency pins and tracked sources remain unchanged and clean.

Five concrete kernel examples and two universal endpoint examples pass.
Independent Python evaluation checks 16 actual emitted circuits on 1,071
complete input assignments, including all lengths 0–9, repeated wires, unused
inputs and sixteen repeats of one input. It checks 131,039 gate extensions
against the actual four-clause gate blocks, along with complete CNF acceptance,
sum semantics, exact/linear gate counts, output widths and chronological wire
indices. The universal Lean proofs establish the general result. Initial
failed elaborations are excluded from validation evidence.

Started clean at `c2431cc`, fetched and fast-forwarded `0175a66`, preserving
upstream Smith work. Exact predecessor/upstream CI runs 47419236583 and
47559317691 passed. Read the historical 13 November literature checkpoint
(23 days old); no fresh literature search or external SAT artifact audit is
claimed. Sibling repositories, thesis, dependencies, adapters, toolchain and
schedules are unchanged. Evidence is in the 6 December projectless `work/`:
`target-build.log`, `full-build.log`, `PopulationAudit.lean`,
`final-axiom-audit.log`, `PopulationExamples.lean`, `circuits.jsonl`,
`check_circuits.py`, `oracle.log`, source/dependency audits and
`validation-summary.json`.

### 7 December 2026 Sydney — Smith multiplier bits at a strict pivot halving

- Started from fetched main `21e6f75` after preserving the generated work branch.
  Both second-stage candidates were complete. Asked how much one strict
  drop can cost when its target is large.
- `SmithMultiplierBudget.halving_visit_budget` computes size(k)+23 bits
  on magnitudes 2d and (2k+1)d, for positive d,k. A signed replay for six
  rectangular matrices suggests repeated strict drops can reuse the same
  large quotient. Parameters, wire lengths and charges are recorded in the
  Smith plan. The family-wide lower bound is still conjectural.
- Used the shared readiness checker, pinned Lean 4.35, the guarded library
  build (9,395 jobs), a prohibited-token scan and in-module `#print axioms`. The headline
  declaration uses propext, Classical.choice and Quot.sound. Read the
  pinned composition machine's run-time premises without editing dependencies.
- Next prove the sweep formula for the descending power-of-two targets.
  Global width, uniform runtime and optimizer composition remain open.


## 7 December 2026 — population-threshold 3-CNF

- Added default-imported `PopulationThreshold`: actual little-endian threshold
  comparator, numeric carry invariant, and composition with the balanced sum.
  `threshold_correct`, `threshold_gates`, `threshold_satisfies`,
  `threshold_unique_extension`, `threshold_count`, and `threshold_cnf` close
  semantic thresholding, exact counts and the linear CNF bound for supplied
  Boolean cost wires: ≤23m+5 gates, ≤n+23m+5 variables, ≤92m+21 clauses.
- Covers empty/repeated/unused wires, zero threshold and arbitrarily high t.
  No new axioms or SAT assumptions. Finite-domain predicate compilation,
  concrete binary compiler time, conditional algorithm time/space, sampling and
  applications remain open. Rational NP-completeness remains complete.
- Targeted/full builds pass (9398 jobs); 21 audited declarations: 18 standard-only,
  3 axiom-free. All 268 project/adapter sources and ten dependency pins clean.
  Ten kernel examples, two universal examples; independent oracle checks 260
  emitted circuits, 11721 inputs and 733407 unique gate extensions.
- Started clean21e6f75; fast-forwarded c216297, preserving Smith work.
  Exact predecessor/upstream CI47565132265/47686030656 passed. Thesis commit
  3ed947f unchanged; checked agenda/addendum hashes and statement correspondence.
  Read stale13Nov local literature checkpoint; no new external artifact audit.
  No sibling/dependency/adapter/toolchain/schedule changes. Evidence in the
  7 December projectless `work/`; details and boundaries in THEOREM_STATUS.md.

### 8 December 2026 Sydney — multiplier bits across successive Smith pivot halvings

- Started from clean fetched main `1a720d1` with the generated branch
  preserved. Asked whether the pivot-width decrease could pay for all
  nondividing visits with a linear allowance in the original input length.
  Reused the exact single-visit result at `c216297`.
- Proved the induction on distinct targets in `SmithMixedLower.halving_sweep_budget`
  using gcd magnitude and preservation of unvisited rows. Applied it to
  the two-row family reached after the first column sweep. The exact mixed
  cost and the whole perpendicular trace budget are n(b+24), on
  n²+10n+2b+19 input bits. Taking b=n² disproves a linear allowance for
  these visits. It leaves polynomial upper bounds and machine time open.
- Checked the saved runtime with `source /workspace/shared/theorem-provers/env.sh`
  and `python3 /workspace/shared/theorem-provers/check.py`. Used the guarded
  pinned Lake build, the source token scan, and in-module `#print axioms`
  for `halving_sweep_budget`, `turn_row`, `perpendicular_mixed_budget`,
  `input_length` and `no_linear_mixed_budget`. The combined
  `lake build PhdThesisLean.SmithMixedLower PhdThesisLean` passed all
  9,397 jobs. A separate import audited the same five theorems plus
  `polynomial_budget_iff` and `decompose_valid`. Each reported only
  propext, Classical.choice and Quot.sound. Both edited Lean files passed
  the prohibited-token scan.
- The latest available separate review was 21 November Sydney. Its closest
  source, Ji v2, was rechecked on 7 December UTC. Next bound the widths
  of transformed targets reused across turns and their transfer between
  diagonal stages. Details and source are in the Smith proof plan.


### 8 December 2026 Sydney — local predicates and finite code domains

- Added default-imported `LocalPredicateCircuit`: actual Shannon truth-table
  circuits, exactly 4*2^k−3 gates, batch evaluation with preserved multiplicities,
  domain-code validity and constrained cost thresholds. `assignmentEquiv` and
  `domains_cnf` prove exact code-domain assignment counts, unique gate extensions
  and O(n+m) variables/clauses for fixed code width and Boolean arity.
- Matched the truth-table/domain-guard/threshold steps of
  `prop:sparse-compiled-subexp`; it remains Partial. Next bridge the explicitly
  listed rational domains and coordinate predicates to these codes/tables;
  then prove binary compiler runtime and conditional time/space transfers.
  No external SAT counter, new axiom or ETH-refutation claim.
- Target/full builds pass (9400 jobs). Independent all40 new+2 prior endpoint
  audit:31 standard-only/11 axiom-free; full1736 standard-only/42 axiom-free.
  All270 sources prohibited-token clean;all10 dependency pins/sources unchanged.
  Eight kernel examples; independent checks of986 emitted circuits,11348 inputs,
  592916 unique gate extensions and4810 accepted assignments pass.
- Started clean1a720d1;fast-forwarded d944bb7 preserving Smith work.
  Predecessor CI47697128992 passed; no CI run found for upstream d944bb7.
  Thesis remains clean3ed947f with unchanged agenda/addendum hashes.
  Historical13Nov literature checkpoint read;no new compatibility audit.
  No thesis/sibling/dependency/adapter/toolchain/schedule edits.
  Evidence:8December projectless work/; details in THEOREM_STATUS.md.

### 9 December 2026 Sydney — complete 2×2 Smith multiplier and output bounds

- Started on fetched main `f94d3ca` after verifying that the clean generated
  branch was its ancestor. Read the 21 November Sydney Smith literature
  findings preserved in the plan and rechecked Ji v2 on 8 December UTC.
  Both suggested second-pivot results were already present. Asked whether
  one original allowance could cover every mixed pass of a 2×2 input.
- Tracked the second coordinate through each signed Euclidean exchange.
  Bounding the four entries and the sum of absolute determinant products
  survives each complete sweep and transposition, including zero pivots.
  At original encoded length s, the complete trace costs at most
  B=(s+1)(36(2s+1)+2) multiplier bits. The five-matrix wire uses at most
  80(s+B+1)+145 bits. All ranks are included.
- Used the shared `env.sh` and `python3 /workspace/shared/theorem-provers/check.py`
  before Lean work and rechecked after the fast-forward. Used the guarded
  pinned `lake build PhdThesisLean.SmithTwoByTwoBudget PhdThesisLean`.
  The in-module audits cover `gcdTrace_pivot_scaled`, `crosses_budget`,
  `decompose_budget`, `decompose_prefix_bound` and `decompose_output_length`.
- Next test the scaled pivot-coordinate estimate against the target-numerator
  identity when a third column lies outside the pair. General dimension,
  uniform machine cost and the optimizer composition remain open.
- The combined build passed all 9,399 jobs. A separate import audited the
  five new theorem names above plus `decomposeTrace_valid` and
  `polynomial_budget_iff`. Each used only propext, Quot.sound and, where
  needed, Classical.choice. A comment-aware prohibited-token scan covered
  all 271 project Lean sources, with zero matches.


### 9 December 2026: rational-domain threshold 3-CNF bridge

`RationalDomainCNF` closes the representation gap between the thesis's listed
rational domains/coordinate predicates and the previous Boolean code-domain
construction. `alphabet_length` identifies the deduplicated palette length with
the cardinality of the union of domains. `code_injective` and `decode_code`
prove a q-bit indicator encoding and its executable inverse for every palette
value when that union has at most q elements. q need not be minimal: unused
code bits are excluded by domain guards. Using q bits instead of a logarithmic
width preserves the required linear size because q is fixed in the thesis.

`valueEquiv` and `domainEquiv` give explicit inverse maps on rational values
and assignments. Duplicate domain-list entries do not multiply assignments.
`Cost.compile_arity` expands each coordinate occurrence to q Boolean wires;
`Cost.compile_correct` proves exact predicate semantics on encoded rational
assignments. Repeated coordinates, repeated predicate occurrences and unused
variables are retained. The original predicate is supplied as a truth table
function on its ordered coordinate values; no machine cost for accessing that
function is assumed or proved.

`encoding_correct`, `encoding_unique_extension` and `thresholdEquiv` connect
the actual circuit acceptance, unique gate extension and threshold-restricted
assignment bijection. `rational_cnf` now starts directly from rational domains
whose union has at most q elements and m predicates of coordinate arity at
most a. Writing H=(4*2^max(q,aq)+23)(n+m)+11, it proves at most nq+H variables,
at most 4H+1 clauses of width at most three, and exactly as many CNF models as
original rational assignments of cost at most t. This is O(n+m) for fixed q,a.
Empty domains, n=0, q=0, zero-arity predicates and arbitrary thresholds are
included. Nonempty domains are not needed for this encoding theorem.

This completes the finite-domain counting-preserving threshold 3-CNF size
obligation in `complexity-regimes/eth-addendum.tex`,
`prop:sparse-compiled-subexp`. The proposition itself remains **Partial**.
Next: concrete binary numbering, explicit truth-table/input serialization and
compiler machine time, charging rational comparisons, code construction,
truth-table access and clause emission. The indexed CNF still uses the prior
noncomputable `Fintype.equivFin`; the temporary test exporter supplies no
formal replacement or machine theorem. Explicit-counter optimisation,
optimal-assignment counts, recovery and time/space transfers remain open,
followed by sampling and the three applications. No external counter hypothesis
is used here and no ETH-refutation or external-artifact verification is claimed.

Thesis comparison: unchanged clean commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`, agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
The fixed-length code and local predicate step matches the proposition's
proof. No mathematical discrepancy or thesis correction was needed.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,402 jobs). Independent type/axiom audit of
all 30 new public declarations and the two earlier positive-dimension rational
NP-completeness endpoints gives 27 standard-only and five axiom-free reports.
Only `propext`, `Classical.choice`, `Quot.sound` occur. Full-build reports are
1,741 standard-only and 42 axiom-free; all 557 warnings are inherited, with none
from the new module. All 272 project/adapter Lean sources pass the prohibited-
token scan. All ten dependency pins and tracked sources are unchanged/clean.

Six kernel-checked examples include two universal endpoints. Independent Python
evaluation checks 175 actual emitted circuits on 2,770 complete Boolean inputs,
1,032,513 unique gate extensions and 162 accepted extensions, comparing counts
with direct set-valued rational-domain enumeration. It also checks actual
clauses, alphabet union, padding, widths, chronological indices, linear size,
duplicate domain entries, empty domains, repeated predicates/coordinates,
nonintegral negative/positive values, and thresholds through 1,024. Failed
intermediate elaborations are excluded from validation evidence.

Started clean at `f94d3ca`, fetched and fast-forwarded `749ff30`, preserving
upstream Smith work. Predecessor CI 47912305732 passed; no separate run for
fetched `749ff30` was found. The full local build includes that work. Read the
historical 13 November literature checkpoint (26 days old); no fresh literature
search or external compatibility audit is claimed. Thesis, sibling repositories,
dependencies, adapters, toolchain and schedules are unchanged. Evidence is in
the 9 December projectless `work/`: `target-build.log`, `full-build.log`,
`BridgeAudit.lean`, `final-axiom-audit.log`, `BridgeExamples.lean`,
`circuits.jsonl`, `check_bridge.py`, `oracle.log`, source/dependency audits and
`validation-summary.json`.

### 10 December 2026 Sydney — Smith transfer through a third column

- Started from clean live `fe125c9`, preserving the generated `work` branch.
  Both proposed exact-midpoint tasks and the complete 2×2 result were present.
  Asked how the determinant of the pivot and a later target changes as the
  controller processes other columns.
- Replayed outside minors as coordinates in the signed Euclidean reducer.
  After a top row is cleared, the determinants between trailing columns
  vanish. Combining the resulting pivot estimate with the target numerator
  transports each scaled bottom entry through a full pair using only earlier
  trailing entries. The first stays bounded through every pass, and the
  second gains at most the first's width per pass. Handled the zero seed
  separately using the checked seeding-pair bound.
- `cross_scaledTail`, `crosses_two_tail` and `dense_isolate_two_tail` give
  cubic and quartic wire-length bounds for the first two bottom targets of
  every 2×N input with N ≥ 3. `twoByThree_second_isolate_budget` pays for
  the actual complete second isolator on 2×3 inputs of every rank.
- Next control the lower pivot coordinate used by the first isolator's
  repeated row reductions. Its charges, arbitrary-dimensional growth,
  uniform machine time and the final optimizer composition remain open.
- Sourced `/workspace/shared/theorem-provers/env.sh` and ran the shared
  `check.py` before proof work, including after selecting live main.
  Guarded Lean 4.35.0 `lake build PhdThesisLean.SmithMinorFamily
  PhdThesisLean.SmithOutsideMinor PhdThesisLean DiscreteMetricRegression`
  passed all 9,403 jobs on the final sources. A separate `lake env lean`
  import audited eight new or newly exposed theorem declarations plus
  `decomposeTrace_valid`, `polynomial_budget_iff` and
  `rhoMax_rational_smith`. All eleven reported only standard Lean axioms
  from `propext`, `Classical.choice` and `Quot.sound`. The comment-aware
  prohibited-token scan passed across 273 project and adapter Lean files.
  The three configuration hashes and all ten dependency revisions matched.


## 10 December 2026: canonical binary threshold CNF

- Added default-imported `CircuitBinaryCNF`: executable consecutive gate/input
  numbering, accepting-assignment equivalence, canonical binary CNF codec,
  exact parser round trips/injectivity, and complete output bit-length bounds.
  `rational_binary_cnf` composes with the existing rational-domain construction
  and preserves its exact counts and O(n+m) variables/clauses.
- This closes concrete output numbering/serialization and size. It does not
  close explicit predicate-table input encoding, compiler machine time,
  counter-based optimisation/counting/recovery, sampling or applications.
  No counter assumption, new axiom or ETH-refutation verification claim.
- Target/full builds pass (9,404 jobs). All 32 new explicit declarations plus
  two earlier NP-completeness endpoints pass the separate audit, using only
  standard axioms. Full audit: 1,748 standard-only/42 axiom-free; 553 inherited
  warnings, none new. All 274 sources pass the prohibited-token scan; all ten
  dependency pins/tracked sources remain unchanged and clean.
- Twelve kernel examples pass. Independent parser and rational-count oracle
  check 175 emitted binary formulas, 10,672,115 bits, 2,770 complete inputs,
  1,032,513 gate extensions and 162 accepting extensions.
- Clean fe125c9 fast-forwarded to 562e6d8; preserved upstream Smith work.
  Predecessor and upstream CI passed. Thesis commit/hashes unchanged; statement
  comparison found no discrepancy. Read historical 13 November literature
  checkpoint (27 days old), without a fresh search or external artifact audit.
  No sibling, thesis, dependency, toolchain, adapter or schedule changes.
- Detailed correspondence and limitations are in THEOREM_STATUS; validation
  evidence is in the 10 December projectless work directory. Failed intermediate
  diagnostics are excluded. Next: encoded input/truth tables and finite-machine
  compiler construction time.

### 10 December 2026 UTC — Lower pivot growth during 2×3 isolation

Can the lower pivot operand of the next pass be bounded from the two
incoming trailing minors? The midpoint makes this coordinate zero. Applying
the scaled Euclidean estimate to the two column visits in order gives
max(1,D₂)D₁+D₂ when the incoming top row is cleared and its pivot is nonzero.
The exact-division branch preserves the pivot coordinate. Lean checked
`SmithOutsideMinor.twoByThree_cross_lower` with just propext, Classical.choice
and Quot.sound. Both originally suggested second-stage candidates were
already present in upstream main. The next step is to sum first-isolator
charges using this bound, separately seeding the initial pass.

The shared runtime check passed. Pinned Lean/Lake 4.35.0 built
`PhdThesisLean.SmithOutsideMinor` and the full `PhdThesisLean` library
with the guarded runner. The library-source prohibited-token scan and
`git diff --check` passed.

## 11 December 2026 — explicit finite objective input

Closed the input representation obligation in `FiniteObjectiveInput`: finite
true-tuple predicates with semantic/table-count preservation; canonical binary
input and exact round trips; binary-input to binary-CNF exact objective counts;
full input bit charges and quadratic output-length bound for fixed q,a.
The new `compile` uses supplied finite tables, not an unencoded predicate oracle.
No finite-machine compiler time, external counter compatibility, transfer or
ETH-refutation claim. The full thesis proposition remains Partial.

Target/full builds pass (9,405 jobs). All 39 new declarations plus two prior NP
endpoints audited: 37 standard-only, four axiom-free. Full build 1,749 standard-only,
42 axiom-free; 553 inherited warnings, none new. Eleven kernel examples, malformed
input tests and the independent 174-formula/2,763-input oracle pass (1,031,344
unique gate extensions; 163 accepted). All 275 sources pass the prohibited-token
scan; all ten dependency pins/tracked sources clean and unchanged.

Started clean e538ffc; fetched/fast-forwarded 6886597, preserving Smith work.
Both exact-commit CIs passed. Thesis clean/unchanged 3ed947f5c3f82710ab2e253d235e604e3a9e97de;
agenda/addendum hashes and statement comparison are in THEOREM_STATUS. Read the
historical 13 November checkpoint; no fresh search or external counter audit.
No sibling, thesis, dependency, adapter, toolchain or schedule changes.
Evidence: 11 December projectless `work/`, including InputAudit.lean,
InputExamples.lean, MalformedExamples.lean, check_input.py and validation-summary.json.
Next: actual finite-machine compiler runtime on these input/output words,
then explicit-counter optimisation/counting/recovery time and space, sampling
and the three applications. Failed intermediate diagnostics are excluded.

## 12 December 2026 Sydney — complete signed 2×3 Smith trace budget

Starting main 52d90a6 included the 10 December lower-pivot lemma. Could
its two minor bounds pay for every first-stage multiplier? Summed actual
exposed targets by induction, retaining pivot-width credit, then separately
bounded the unrestricted seed by the original fields and first-turn width.
Both branches of the executable pass counter and the second-stage budget
give the full two-stage result. See the dated proof-plan entry for bounds,
the human-literature comparison, and the dimension-uniform obstacle.

Ran the published check.py before and after refresh, then guarded pinned
`lake build PhdThesisLean.SmithOutsideMinor` and `lake build PhdThesisLean`.
The three new SmithOutsideMinor declarations twoByThree_cleared_passes_budget,
twoByThree_first_isolate_budget and twoByThree_decompose_budget audit to
propext, Classical.choice and Quot.sound. The tracked Lean-source token
scan found only the existing word “axiom” in a documentation comment.
Next seek dimension-independent control of the accumulated widths for
third and later trailing columns. Uniform machine execution and optimizer
composition remain separate.


### 12 December 2026: finite-machine rational truth-table lookup

`FiniteTableLookupMachine` closes a machine-runtime component of
`complexity-regimes/eth-addendum.tex`, `prop:sparse-compiled-subexp`.
The four-stack finite TM2 loads a query, compares each candidate word in full,
restores the query between candidates, accumulates membership by Boolean
disjunction, and clears all workspace before halting. Its finite control stores
only Booleans and optional single symbols. Word lengths and row counts are not
unbounded control-state data.

`row_run` and `row_restored` charge full comparisons and query restoration;
`table_run` charges traversal. `outputsInTime` proves initial-to-halted execution
in at most 3(L+1)^2 transitions for L stored symbols, including query loading,
all row boundaries, cleanup and halting. Empty tables, empty words, unequal
lengths, repeated entries, and matches followed by nonmatches are covered.

`tuple_membership` uses injectivity of the existing canonical rational tuple
codec to identify word membership with exact rational tuple membership.
`predicateOutputsInTime` emits exactly `Predicate.toCost.value` for the ordered
coordinate values. Tuple lengths, order, rational signs and denominators matter;
duplicate true rows do not multiply answers. Wrong-arity rows cannot match.
`predicate_storage_le` bounds storage by Q+1+2P for Q query bits and P original
predicate bits, and `predicateBitBound` bounds lookup by 12(Q+P+2)^2 transitions.
These are actual finite-machine execution bounds, not arithmetic-operation counts.

The storage alphabet is `Option Bool`: Boolean payloads and a separating symbol.
The source query and true rows use unchanged canonical `encodeRats` payloads.
The machine starts with the query followed by separated table rows already
prepared. **Preparing this internal storage from `FiniteObjectiveInput.Input.encode`
is not proved here.** The bit-length bound does not discharge that preparation
cost. No rejection contract for malformed internal storage is claimed.
The full compiler and `prop:sparse-compiled-subexp` remain **Partial**.
Next: source parsing/routing, coordinate selection, palette/code construction,
and clause emission, composed with this lookup. Conditional counter-based
optimisation, counts, recovery, time/space transfer, sampling and applications
remain open. No SAT-counter hypothesis was used; no external artifact
compatibility or ETH-refutation verification is claimed.

Thesis comparison: unchanged clean commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`, agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
This supplies exact finite-table access needed for the explicit bounded-arity
predicates; it adds no assumptions to the thesis and requires no correction.

Started clean at `52d90a6`, fetched and fast-forwarded `356af50`, preserving
upstream Smith work. Exact predecessor/upstream CI runs 48640324579 and
48857003335 passed. Read the historical 13 November literature checkpoint
(29 days old); no fresh literature search or external-counter compatibility
audit is claimed. Thesis, siblings, dependencies, adapters, toolchain and
schedules are unchanged.

Validation: targeted and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,406 jobs). Separate type/axiom audit covers
all 32 new explicit declarations and the two prior positive-dimension rational
NP-completeness endpoints: 26 standard-only and eight axiom-free reports.
Only `propext`, `Classical.choice`, `Quot.sound` occur. Full-build reports are
1,756 standard-only and 42 axiom-free; 555 warnings are inherited, none in the
new module. All 276 project/adapter Lean sources pass the prohibited-token scan;
all ten dependency pins and tracked sources remain unchanged/clean.

Five kernel-checked examples pass. Actual execution of the new TM2 on 6,586
inputs (6,002 binary-word cases and 584 rational-tuple cases) takes 196,033
transitions in total. Independent Python validates the emitted membership bit,
cleared workspace, reset finite control, exact transition count and quadratic
bound for every execution. It independently parses rational payloads and compares
exact fractions. Tests cover empty data, every binary word through length three
against every table of at most three words of length at most two, duplicate
rows, longer words, tuple order, negative/nonintegral values and mixed arities.
Failed intermediate elaborations are excluded from validation evidence.
Evidence is in the 12 December projectless `work/`: `target-build.log`,
`full-build.log`, `LookupAudit.lean`, `final-axiom-audit.log`,
`LookupExamples.lean`, `machine-executions.jsonl`, `check_lookup.py`,
`oracle.log`, source/dependency audits and `validation-summary.json`.


### 13 December 2026: binary coordinate selection with complete parser costs

`FiniteCoordinateMachine` closes the coordinate-selection runtime component
needed for explicit finite predicates in `prop:sparse-compiled-subexp`.
`select_encode` starts with the existing binary natural index followed by
`encodeRats` of a rational assignment and an arbitrary raw suffix. It returns
the selected rational's unchanged canonical bits, a delimiter, and the exact
suffix. Zero-based indices, signed/nonintegral values, duplicate values and
empty suffixes are supported. `select_out_of_range` rejects every index at
least the assignment length, including empty assignments and enormous binary
indices. The bounded index parser prevents an oversized number from causing
an uncharged unary expansion.

`Machine.outputsInTime` is total on all tagged input words and proves at most
3M+5 transitions for M symbols, including all failure cleanup. Its four stacks
hold the input, unary count, saved output and final output. Control and alphabets
are finite; the count is not hidden in finite control. `computableInPolyTime`
and `originalOutputsInTime` compose the actual binary index parser and routing,
counted rational-list parser, pair-preservation adapters, selection and all
transfers. The complete time polynomial is evaluated in the original binary
word length L. `select_length` bounds emitted storage by 4L+3 symbols.

This is single-coordinate access from a serialized assignment, not a complete
compiler. Repeated coordinate traversal and tuple assembly, preservation of the
assignment for repeated lookups, nested objective-input parsing, palette/code
construction and clause emission remain to be composed. In particular, this
machine does not yet prepare the full query/table storage consumed by
`FiniteTableLookup`. The reused fraction parser allows unreduced fractions;
this module does not assert canonical rejection for arbitrary raw rationals.
Its canonical rational-input theorem is exact. Complete canonical objective
input validation remains a separate obligation.

The headline remains Partial. Rational regression NP-completeness remains
complete. Conditional counter-based optimisation/counting/recovery time and
space, sampling and the three applications remain open. No external SAT-counter
hypothesis or artifact compatibility claim is introduced.

Thesis comparison: clean unchanged commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`, agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
The result supplies access to a listed assignment at a binary coordinate;
it requires no correction to the thesis claim. Started clean at `60029c4`,
fetched origin and confirmed parity. Its exact-commit CI run 48867798294 passed.
Read the historical 13 November literature checkpoint (30 days old); no fresh
literature search or external-counter audit is claimed. Thesis, siblings,
dependencies, adapters, toolchain and schedules remain unchanged.

Validation: full `lake build PhdThesisLean DiscreteMetricRegression` passes
(9,407 jobs), including the warning-free new module. The separate type/axiom
audit checks all 56 new explicit declarations and the two existing rational
NP-completeness endpoints: 44 standard-only and 14 axiom-free reports. Only
`propext`, `Classical.choice`, `Quot.sound` occur. Full-build reports are
1,760 standard-only and 42 axiom-free; all 555 warnings are inherited. All 277
project/adapter sources pass the prohibited-token scan. All ten dependency
pins and tracked dependency sources remain unchanged/clean.

Six kernel-checked examples pass. Actual selector-machine execution on 3,008
inputs takes 66,668 transitions in total. Independent Python checks output,
cleared workspace/reset control, the 3M+5 transition bound and both output-size
bounds. Tests include all 1,555 words of at most four symbols over the six-symbol
input alphabet and 1,453 original binary cases. The latter run the existing
parser functions to prepare the physical selector input; Python independently
parses the original binary words and checks the emitted value/suffix. These
executions test the selector, not the entire composed machine. The universal
composed-runtime theorem is established by Lean. There are 686 successful
selections; empty/malformed data, out-of-range and oversized indices, negative
and fractional values, repeated values and several suffixes are included.
Failed intermediate elaborations are excluded from final validation evidence.
Evidence: the 13 December projectless `work/` directory, including
`full-build.log`, `CoordinateAudit.lean`, `final-axiom-audit.log`,
`CoordinateExamples.lean`, `machine-executions.jsonl`, `check_coordinate.py`,
`oracle.log`, source/dependency audits and `validation-summary.json`.


### 14 December 2026: repeated coordinate traversal and rational tuple assembly

`FiniteTupleMachine` closes the repeated-selection runtime component for
`complexity-regimes/eth-addendum.tex`, `prop:sparse-compiled-subexp`.
The five-stack finite TM2 stores one assignment, scans to each requested
coordinate, emits that field, and restores the consumed assignment prefix before
continuing. `cycle` proves restoration for each lookup; `queries_run` proves
ordered traversal of a runtime-length coordinate list. Repeated coordinates
produce repeated tuple entries, and empty queries and zero-variable assignments
are covered. The machine also supports empty word fields, although canonical
rational encodings are nonempty. No unbounded index or word is stored in finite
control.

`outputsInTime` proves at most 3M²+8M+5 actual transitions in complete prepared
storage length M. This includes assignment loading, all skips and copies,
restoration, final output reversal, clearing every private stack and resetting
control. `rationalOutputsInTime` emits exactly the ordered canonical rational
fields selected from the original assignment. For assignment bit length A and
k valid coordinates, `source_length_le` gives M≤2A+k(A+1). If S includes the
original binary coordinate-list encoding as well as the assignment, then
`binarySizeBound` bounds this machine's execution by
3(S²+3S)²+8(S²+3S)+5.

**The source is prepared storage, not the original binary objective word.**
Coordinates in that storage are unary; the in-range hypothesis bounds them by
the assignment length. The original-bit bound does not charge constructing the
storage. The output is a delimited list of rational fields, not yet the canonical
count-prefixed Boolean tuple used by `FiniteTableLookup`. This module does not
claim malformed-input rejection. Next connect binary coordinate-list parsing to
this traversal, frame its tuple output, and prepare the complete query/table
storage. Nested objective parsing and canonical validation, palette/code
construction, clause emission and full compiler composition remain open.

The headline proposition remains Partial. Rational regression NP-completeness
remains complete. Conditional counter-based optimisation/counting/recovery with
time and space bounds, sampling and the three applications remain open. No
external counter assumption or ETH-refutation verification is claimed.

Thesis comparison: clean unchanged commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`, agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
This supplies ordered coordinate access for the explicit bounded-arity predicates
without changing their values or multiplicities. No mathematical correction was
needed. Started clean at `1675b65`, fetched origin and confirmed parity. Its exact
CI run 49023667457 passed. The historical literature checkpoint was inspected;
no fresh literature or external-counter compatibility audit is claimed. Thesis,
siblings, dependencies, adapters, toolchain and schedules are unchanged.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,408 jobs), with no new-module warnings. The
separate type/axiom audit covers all 42 new explicit declarations and the two
existing positive-dimension rational NP-completeness endpoints: 31 standard-only
and 13 axiom-free reports. Only `propext`, `Classical.choice`, `Quot.sound` occur.
The full build reports 1,763 standard-only and 42 axiom-free declarations; its
559 warning occurrences are inherited. All 278 project/adapter sources pass the
prohibited-token scan. All ten dependency pins and tracked dependency sources
remain unchanged and clean.

Four kernel-checked examples pass. Actual execution on 3,777 prepared sources
(2,817 word cases and 960 rational cases) takes 400,087 transitions. Independent
Python checks exact ordered fields, repeated indices, cleared workspace/reset
control, exact transition counts and the quadratic bound. It independently parses
original rational and binary coordinate words for the rational cases and checks
the storage and original-bit execution bounds. Cases include empty assignments,
empty queries and word fields, negative and fractional rationals, repeated and
reordered coordinates, and longer 50-entry assignments. These tests execute the
new traversal machine, not a full binary-input preparation pipeline. Failed
intermediate elaborations and test-harness diagnostics are excluded from final
validation evidence.

Evidence: the 14 December projectless `work/`, including `target-build.log`,
`full-build.log`, `TupleAudit.lean`, `final-axiom-audit.log`,
`TupleExamples.lean`, `machine-executions.jsonl`, `check_tuple.py`,
`execution-validation.json`, source/dependency audits and `validation-summary.json`.


### 15 December 2026: canonical tuple framing and traversal composition

`FiniteTupleFraming` closes the tuple-framing runtime component of
`complexity-regimes/eth-addendum.tex`, `prop:sparse-compiled-subexp`.
The six-stack finite TM2 scans delimited fields, increments a binary counter
at every field boundary, preserves every payload bit, and prepends the existing
self-delimiting binary count. Carries, restoration, payload reversal, count
framing and final cleanup all execute on finite control and finite alphabets.
`outputsInTime` proves total execution on every raw `Option Bool` word in at
most 8(L+1)² transitions. `output_length` bounds its Boolean output by 3L+1.
`rationalOutputsInTime` emits exactly `RationalWitnessEncoding.encodeRats`,
including empty tuples, signed/nonintegral values and repeated values.
`computableInPolyTime` packages the total raw-storage pass for later composition.

`tupleOutputsInTime` composes the previous repeated-coordinate traversal with
this machine and charges the actual intermediate transfer. The resulting
`tupleComputer` starts with delimited assignment fields and valid unary
coordinates and emits the canonical Boolean tuple in coordinate order, with
all multiplicities retained. `selected_length` bounds intermediate storage by
M² in the complete prepared-source length M. The composed execution is bounded
by 8(M²+1)²+7M²+8M+9 transitions, including transfer, framing and cleanup.

This closes the previously missing conversion from traversal output to the
lookup tuple codec. **Original binary coordinate-list parsing and prepared-source
construction are still unproved.** The total framing function treats delimiters
as boundaries and copies all payload bits; it does not reject malformed rational
fields. No canonical-validation claim for arbitrary raw storage is made. Full
query/table storage preparation, nested objective parsing, palette/code
construction, clause emission and end-to-end compiler runtime remain open.
The headline proposition remains Partial. Rational regression NP-completeness
remains complete. Conditional counter-based optimisation, optimal counts,
witness recovery, time/space transfer, sampling and applications remain open.
No external counter assumption, compatibility audit or ETH-refutation
verification is claimed.

Thesis comparison: clean unchanged commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`, agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
This is an encoding/runtime ingredient for explicit bounded-coordinate predicates,
with exact rational tuple equality preserved; no thesis correction is needed.
Started clean at `b42bc56`, fetched origin and confirmed parity. Its exact CI
run 49159304382 passed. Read the historical 13 November literature checkpoint
(32 days old); no fresh literature search or external-counter audit is claimed.
Thesis, siblings, dependencies, adapters, toolchain and schedules are unchanged.

Validation: targeted and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,409 jobs), with no new-module warnings.
The separate type/axiom audit covers all 42 new explicit declarations and the
two existing positive-dimension rational NP-completeness endpoints: 36
standard-only and eight axiom-free reports. Only `propext`, `Classical.choice`
and `Quot.sound` occur. Full-build reports are 1,768 standard-only and 42
axiom-free declarations; all 559 warning occurrences are inherited. All 279
project/adapter sources pass the prohibited-token scan. All ten dependency pins
and tracked dependency sources remain unchanged and clean.

Five kernel-checked examples pass. Actual finite-machine execution on 4,351
inputs takes 380,678 transitions: 3,389 framing cases and 962 executions of the
complete traversal/transfer/framing machine. Independent Python checks exact
canonical bits and rational values, tuple count, coordinate order and repeated
values, all private stacks cleared, reset control, exact transition counts
(including composition transfer), and the polynomial time/output bounds.
Cases include every raw three-symbol word through length seven, binary carry
boundaries through 256 fields, empty fields/tuples, negative/nonintegral values,
reordered/repeated coordinates and longer assignments. These execute the
composed prepared-source machine, not the missing binary source parser.
Failed intermediate elaborations and test-harness diagnostics are excluded
from final validation evidence.

Evidence: the 15 December projectless `work/`, including `target-build.log`,
`full-build.log`, `FramingAudit.lean`, `final-axiom-audit.log`,
`FramingExamples.lean`, `machine-executions.jsonl`, `check_framing.py`,
`oracle.log`, `execution-validation.json`, source/dependency audits and
`validation-summary.json`.

## 16 December 2026 Sydney — trailing Smith widths at arbitrary two-row width

Could one allowance cover every trailing column across the complete first
isolation? The older product estimate can raise the polynomial degree at
each new column. Weighting each minor's bit width by the current pivot
magnitude pays for the possible doubling at a mixed visit. The proof
follows the real visit order and the isolator's zero and nonzero seed
branches. For 1 ≤ gcd(first column) ≤ input length, it gives a degree-five
bound on the second isolator's multiplier bits for any N ≥ 2. The exact-turn
bound and quadratic witness proposed for this run already existed.

Started from clean origin/main at `9cc6b08`. Sourced the shared env and ran
`python3 /workspace/shared/theorem-provers/check.py` successfully. All 225
library outputs from the saved receipt's source revision were present. The
49 missing library outputs on fetched main corresponded to sources added
since that revision. Ordinary pinned Lake builds compiled those sources
with the existing dependency caches.

The guarded pinned `lake build PhdThesisLean.SmithTailCredit` and
`lake build PhdThesisLean` passed (3,228 and 9,408 jobs). A separate
`lake env lean` import audited all five public `SmithTailCredit` theorems,
the four exposed `SmithOutsideMinor` helpers, `twoByThree_decompose_budget`,
`decompose_valid` and `rhoMax_rational_smith`. Their only axioms were subsets
of `propext`, `Classical.choice` and `Quot.sound`. A whole-word scan of the
changed Lean sources found no prohibited tokens. Three kernel reductions
checked that the example with rows (6,4,0) and (0,1,1) occupies 35 bits,
has first-column gcd 6 and presents the nondividing pair (6,4) at the midpoint.
The quantified theorems supply the proof for all eligible inputs.

Next bound the accumulated Euclidean coefficients in the seed pivot's
binary width and the lower pivot operand entering later passes. The general
trace budget, uniform machine and optimizer composition remain open.


### 16 December 2026: binary tuple-source preparation for fixed arity

`FiniteTuplePreparation` closes the fixed-arity source-preparation runtime
component for `complexity-regimes/eth-addendum.tex`, `prop:sparse-compiled-subexp`.
For every fixed k, `computableInPolyTime` supplies one finite machine that reads
k ordinary binary coordinate prefixes followed by a counted rational assignment.
It executes all bounded prefix parsers, retains earlier coordinates during later
parsing, parses the assignment, and routes the results into the storage consumed
by `FiniteTuple`. Each unary expansion is bounded by the remaining payload;
large binary integers cannot cause an uncharged expansion. The polynomial is
in original binary input length, with k fixed as the thesis fixes the arity.
No joint polynomial in an unbounded k is asserted.

`prepare_encode` identifies the exact physical output on in-range coordinates,
including zero arity, empty assignments, signed/nonintegral values, repeated
coordinates and their order. `originalOutputsInTime` gives the corresponding
initial-to-halted machine execution, charging the parsers, pair-preservation
adapters, routing, transfers and cleanup. `prepare_length_le` bounds prepared
storage on every raw word by (k+1)(2L+1) symbols for L original bits. The new
routing machine itself takes exactly 2M+3 transitions on M intermediate symbols
and clears all its private stacks and observations.

The rational-list parser's final delimiter is retained as one extra empty field.
`selected_guard` proves that every valid original coordinate still selects its
original canonical rational field; the marker is beyond every such coordinate.
This is a storage convention, not an extra domain value.

**The machine parameter k is fixed; its input starts at the first coordinate,
after the coordinate-list count header.** Selecting the right machine from
that encoded count (bounded by the fixed arity limit), extracting this segment
from `Input.encode`, range checking arbitrary raw indices, and composing the
prepared source with traversal/framing still need a complete execution theorem.
Although the preparation function is total on raw words, it does not have a
whole-input rejection contract: earlier parsed coordinates can survive later
parse failure, and the reused fraction parser permits unreduced fractions.
No canonical objective validation is claimed. Full query/table preparation,
palette/code construction, clause emission and the complete compiler runtime
remain open. The headline stays Partial. Rational regression NP-completeness
remains complete; counter-based time/space transfer, sampling and applications
remain open. No external counter hypothesis or ETH verification claim is used.

Thesis comparison: unchanged clean commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`, agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
This proves a fixed-arity binary data-access ingredient, retaining exact values
and multiplicities. It does not change the thesis claim or its assumptions.
Started clean at `9cc6b08`, fetched and fast-forwarded `9c22e85`, preserving its
Smith-tail-credit work. Exact predecessor CI 49385661125 passed. Read the
historical 13 November weekly checkpoint and the Smith plan's later recorded
21/22 November findings; those are stale literature records, not a fresh search
or external-counter compatibility audit. Thesis, siblings, dependencies,
adapters, toolchain and schedules are unchanged.

Validation: targeted and full `lake build PhdThesisLean DiscreteMetricRegression`
pass (9,411 jobs), with no new-module warnings. A separate type/axiom audit covers
all 42 new explicit declarations and both existing positive-dimension rational
NP-completeness endpoints: 41 standard-only and three axiom-free reports. Only
`propext`, `Classical.choice` and `Quot.sound` occur. Full-build reports are
1,778 standard-only and 42 axiom-free; 559 warnings are inherited. All 281
project/adapter sources pass the prohibited-token scan, and all ten dependency
pins and tracked dependency sources remain unchanged and clean.

Five kernel-checked examples pass. Executable validation runs the routing TM2
8,710 times (4,865 arbitrary tagged words and 3,845 binary-source cases), taking
249,970 transitions. Of the binary cases, 2,822 valid sources additionally run
the complete existing traversal/transfer/framing machine, taking 1,062,011
transitions. Independent Python checks original natural/rational parsing,
bounded expansions, source size, coordinate order and multiplicity, the extra
marker, canonical selected tuple bits, exact routing transition counts and
cleared workspace/reset control. The 1,023 raw-binary cases include every word
through seven bits at arities zero through three and oversized indices up to
2^64. Valid cases include empty data, negative/fractional values, repeated
coordinates, 30-entry assignments and arity 30.

The executable checks run parser functions to prepare the routing machine's
input; they do not execute the entire composed preparation machine. Its complete
runtime is the universal Lean theorem. Downstream executions check compatibility
with traversal/framing; a single composed original-input tuple execution theorem
remains open. Failed intermediate elaborations and test-harness diagnostics are
excluded from final validation evidence.

Evidence: the 16 December projectless `work/`, including `target-build.log`,
`full-build.log`, `PreparationAudit.lean`, `final-axiom-audit.log`,
`PreparationExamples.lean`, `machine-executions.jsonl`, `check_preparation.py`,
`oracle.log`, source/dependency audits and `validation-summary.json`.

### 16 December 2026 UTC — Smith pivot-width obstruction

Reviewed 9c22e853 and the plan's 12 December Sydney literature summary.
The latest standalone review in this checkout ends 13 November UTC. The
question concerned this controller's mixed Euclidean visits and required no
new external theorem. Tested the signed pair recurrence on several inputs,
then replayed the distinguishing 2×3 input using Lean's actual `cross`.
The new `SmithPivotWidthObstruction.cleared_pass_increases_credit` proves
that both incoming credits are 200 while one outgoing credit is 216.
The proof uses kernel reduction. An independent integer replay and Lean
evaluation helped select the witness. Only the theorem is proof evidence.

Commands: shared runtime `check.py`, guarded pinned Lake builds of
`PhdThesisLean.SmithPivotWidthObstruction` and `PhdThesisLean`, changed-source
token scan, `git diff --check`, and `#print axioms cleared_pass_increases_credit`
(propext and Quot.sound). Next try charging earlier targets' widths to
the growing minor. A proof must account for reuse of those targets across
passes. The general five-matrix bit bound and machine runtime remain open.


## 17 December 2026: original binary tuple composition

Closed the fixed-arity original-input execution obligation with
`FiniteTupleBinary.outputsInTime`: one actual finite TM2 parses binary
coordinates and the counted rational assignment, constructs the source,
traverses it and frames the exact canonical selected tuple. All transfers and
cleanup are charged. For L original bits and M=(k+1)(2L+1), the time bound is
P_k(L)+8(kM+1)^2+3M²+12M+4kM+13, where P_k is the checked preparation
polynomial. Output length is at most 3kM+1. Empty arity, signed fractions,
reordered and repeated coordinates are covered. The inaccessible parser marker
is handled by the general word-tuple execution theorem.

The input still starts after the coordinate-list count header; k is a fixed
program parameter. Dispatch, nested objective extraction, malformed/canonical
validation, query/table preparation and complete compiler runtime remain open.
No whole-input rejection, unbounded-k uniform polynomial, external-counter
compatibility or ETH-refutation claim. Rational NP-completeness remains complete;
conditional time/space transfers, sampling and applications remain open.

Started clean a21572e; fetched/fast-forwarded 58931e9 and preserved Smith work.
Predecessor CI 49639113881 succeeded. Thesis clean and unchanged at 3ed947f5;
agenda/addendum hashes unchanged. Statement comparison needs no correction.
Historical literature checkpoint and later Smith scope notes read; no fresh
search or external artifact audit. Dependencies, siblings, thesis and schedules
unchanged.

Validation: warning-free new module, targeted/full build (9413 jobs), all six
new declarations and both rational NP endpoints audited standard-only. Full
build: 1782 standard-only/42 axiom-free reports, 559 inherited warnings. All
283 project/adapter sources prohibited-token clean; ten dependency pins and
tracked sources unchanged/clean. Three complete-machine kernel examples pass;
six full machine reductions execute 11237 transitions. Independent Python
checks exact canonical bits, input exhaustion and output bounds. Universal
Lean proof supplies runtime and all-private-stack cleanup. Failed intermediate
elaborations excluded. Evidence in the 17 December projectless work directory;
see THEOREM_STATUS for exact theorem boundaries and evidence filenames.

## 18 December 2026 Sydney — second-pivot multiplier cost for every signed 2×4 input

Question: Can the third trailing column be bounded in the original input bits
after arbitrary mixed passes, without a bound on the numerical first-column
gcd? The optional exact-midpoint and example-family tasks were already
settled in e95af3b and f846849. The 12 December literature summary reports
no new applicable human theorem. The source/version, access date and scope
are recorded in today's Smith plan entry.

Used the ordered prefix product from `cross_scaledTail`. The first width
allowance stays fixed, the second grows at most linearly in the pass count,
and summing these two charges gives a quadratic allowance for the third.
`crosses_three_tail` applies even with more columns following these three.
`twoByFour_second_isolate_budget` uses the actual stopping count or immediate
zero stop, the original dense 2×4 encoding and the complete last-isolator
bound. The resulting degree-five polynomial covers every rank and gcd.

Verification: sourced the saved runtime and ran
`python3 /workspace/shared/theorem-provers/check.py`, then used pinned Lake
4.35.0 with the guarded runner for `lake build PhdThesisLean.SmithOutsideMinor`
and `lake build`. Both new declarations have explicit `#print axioms`
audits (propext, Classical.choice, Quot.sound). No prohibited declaration
or term in the 283 tracked Lean sources. Read the pinned dependency's
`MachineComposition.compositionMachine_outputsInTime` contract: it takes
both component runs as premises and charges intermediate transfer.

Next: bound the lower pivot coordinate after three trailing visits in a
cleared 2×4 pass to address the first-stage charge. For arbitrary dimensions,
a degree independent of the column index, global prefix/output bounds and
a uniform machine with optimizer composition are still required.

### 18 December 2026: total bounded arity-header decoding

`FiniteArityHeader` closes the bounded coordinate-list header-decoding component
of `complexity-regimes/eth-addendum.tex`, `prop:sparse-compiled-subexp`.
For each fixed arity bound a, `computableInPolyTime` supplies one finite TM2
on arbitrary original binary words. It consumes a canonical count header,
checks the count against a, and emits a `Fin (a+1)` tag followed by the exact
unchanged suffix. The composed execution charges canonical parsing, bounded
unary expansion, routing, transfers, the finite arity guard and cleanup.
`outputsInTime` gives its polynomial time bound in original input bits.

`output_success_iff` and `output_nil_iff` characterize all accepted/rejected
words: input must be `encodeNat n ++ rest`, with n≤a and n≤rest.length.
The payload-length guard prevents an uncharged expansion. `coordinates_output`
and `coordinatesOutputsInTime` prove that this extra guard always holds for
an actual encoded coordinate list and retain every coordinate bit and following
field in order. No range check on coordinate values is asserted. Zero arity
works, including an empty suffix; failure remains distinct from a valid zero
count. Noncanonical, truncated and oversized headers are rejected. The output
has at most L+1 symbols for L original bits. The new finite guard takes at most
2M+2 transitions on any M-symbol intermediate word, clears private stacks and
resets control, including on rejection. The arity bound is a fixed machine
parameter; no unbounded integer is kept in finite control.

**Dispatch from the finite tag into the appropriate tuple program remains open.**
This machine prepares that dispatch but does not perform tuple selection or
validate its suffix. Extraction from the nested objective record, invalid-index
and canonical-payload rejection, complete query/table storage, palette/code
construction, clause emission and whole-compiler runtime remain open. The
headline proposition stays Partial. Rational NP-completeness and the balanced
counting circuit remain complete; conditional counter time/space transfers,
sampling and applications remain open. No external SAT-counter hypothesis or
compatibility claim was introduced, and no ETH-refutation verification is claimed.

Thesis comparison: clean unchanged commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`; agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
This is a partial encoding/runtime ingredient for explicit bounded-arity
predicates, with no change to the mathematical claim. Started clean at
`85e7a75`, fetched and fast-forwarded `f792360`, preserving its Smith work.
Predecessor CI run 49895087014 passed. Read the historical 13 November literature
checkpoint; no fresh literature search or external-counter audit is claimed.
Thesis, siblings, dependency pins, adapters, toolchain and schedules are unchanged.

Validation: targeted and full `lake build PhdThesisLean DiscreteMetricRegression`
pass (9,414 jobs); the new module is warning-free. Separate type/axiom audit
covers all 38 new explicit declarations plus both positive-dimension rational
NP-completeness endpoints: 28 standard-only and 12 axiom-free reports. Only
`propext`, `Classical.choice`, `Quot.sound` occur. Full-build reports are 1,788
standard-only and 42 axiom-free; all 559 warning occurrences are inherited.
All 284 project/adapter sources pass the prohibited-token scan. All ten dependency
pins and tracked dependency sources are unchanged and clean. Diff check passes.

Four kernel-checked complete-machine examples pass. Ten further kernel reductions
execute the entire composed binary-input decoder, including the parsers, in
1,857 transitions total. Independent Python checks canonical acceptance/rejection,
exact finite tags, suffix bits, input exhaustion and output-size bounds.
Executable checks additionally run the new guard on all 15,624 tagged words
through length five at arity bounds zero through three, taking 135,156 transitions.
An independent recognizer checks every output, exact transition count, the
linear bound, cleared input/workspace and reset control. The universal theorem
proves cleanup for the complete composition; the ten complete-machine tests
check input exhaustion, not every private stack. Failed intermediate elaborations
and test-harness diagnostics are excluded from final validation evidence.

Evidence: the 18 December projectless `work/`, including `target-build.log`,
`full-build.log`, `HeaderAudit.lean`, `final-axiom-audit.log`,
`HeaderExamples.lean`, `machine-executions.log`, `check_executions.py`,
`oracle.log`, `execution-validation.json`, source/dependency audits and
`validation-summary.json`.

## 2026-12-18 UTC — lower pivot entry of a 2×4 pass

Can the three incoming pivot minors control the lower pivot coordinate
after all three trailing visits? Applied the signed one-visit estimate
successively, retaining the untouched third column and the decreasing
pivot magnitude. Lean checked `SmithOutsideMinor.twoByFour_cross_lower`.
The 12 December weekly summary and the 16 December Sydney source check
in the plan remain the literature basis. [Ji v2](https://arxiv.org/html/2607.22524v2),
Theorem 2.1 and §6.2, treats nonsingular square inputs and arithmetic
leaves. The present bound uses the project's rectangular controller.
Read-only inspection of the pinned `compositionMachine_outputsInTime`
confirmed it requires time bounds for both component runs.

Checks: sourced the saved runtime, ran `check.py`, guarded
`lake build PhdThesisLean.SmithOutsideMinor PhdThesisLean`, scanned
new Lean lines for prohibited tokens, and used `#print axioms` on the
new declaration (propext, Classical.choice, Quot.sound).
Next combine this lower-entry estimate with the existing three-minor
width bounds and pass count to bound the first isolator's full charge.
The arbitrary-shape bit and runtime bounds remain open.

### 19 December 2026: dispatch from the binary arity header

`FiniteTupleDispatch.outputsInTime` closes bounded-arity dispatch for the
coordinate-access ingredient of `complexity-regimes/eth-addendum.tex`,
`prop:sparse-compiled-subexp`. For each fixed a, ONE finite TM2 accepts a
canonical binary coordinate-list count and coordinates followed by a counted
rational assignment. For every valid coordinate list of length k≤a, it emits
exactly the canonical `encodeRats` of the selected values, in order and with
repeats retained. The header is now part of the original input; k is selected
at runtime, rather than being a parameter chosen outside the execution.

`FiniteMachineDispatch.outputsInTime` supplies the actual dispatch program for
a fixed finite family. It consumes the selector, copies the suffix into the
selected program, simulates every component transition, transfers the result,
and clears all private stacks and resets all control. Its overhead is exactly
2B+2R+5 transitions beyond the supplied component execution, where B and R are
its binary input and output lengths. The finite family, its stack indices,
labels and states are built into the machine; no unbounded index or rational
value is stored in finite control.

For L original input bits, let H_a be the header decoder polynomial and P_k the
existing fixed-arity tuple polynomial. The complete execution is bounded by
H_a(L) + sum_{k=0}^a P_k(L) + 6L + 6a(a+1)(2L+1) + 15.
The finite sum is a polynomial for each fixed a. Parsing, bounded unary
construction, arity selection, repeated traversal, framing, all transfers and
cleanup are included. This supplies no polynomial uniform in an unbounded a.

The execution theorem assumes canonical rational data and in-range coordinates.
It does not assert rejection of arbitrary malformed payloads, nor does it
preserve the preceding decoder's rejection contract through dispatch. Extraction
from `FiniteObjectiveInput.Input.encode`, invalid-index/canonical-payload
rejection, complete query/table storage, palette/code construction and clause
emission remain open. The headline proposition remains Partial. Rational
NP-completeness and balanced counting circuits remain complete; conditional
counter time/space transfers, sampling and applications remain open. No external
counter hypothesis, compatibility audit or ETH-refutation verification is used.

Thesis comparison: clean unchanged commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`; agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
This is a partial machine-runtime ingredient for explicit bounded-arity
predicates, with no change to the mathematical claim. Started clean at
`42c4a8f`, fetched and fast-forwarded `efd4908`, preserving its Smith work.
Read the historical 13 November literature checkpoint and the current TODO's
12 December review summary; these are historical records, not a fresh literature
search or external-counter audit. Thesis, siblings, dependencies, adapters,
toolchain and all schedules are unchanged.

Validation: full `lake build PhdThesisLean DiscreteMetricRegression` passes
(9,416 jobs). Both new modules are warning-free. The separate type/axiom audit
checks all 35 explicit named declarations plus both positive-dimension rational
NP-completeness endpoints: 34 standard-only and three axiom-free reports.
Only `propext`, `Classical.choice` and `Quot.sound` occur. Full-build reports
comprise 1,791 standard-only and 42 axiom-free reports; all 559 warning
occurrences are inherited. All 286 project/adapter sources pass the prohibited
token scan. All ten dependency pins and tracked sources remain unchanged and
clean. Diff check passes. Failed intermediate elaborations are excluded from
final evidence.

Two kernel-checked complete-machine examples pass. Seven further kernel
reductions execute the complete composed machine, including header parsing and
dispatch, in 15,076 transitions (168, 537, 1,153, 2,839, 4,244, 5,967 and 168).
Independent Python re-encoding confirms every output bit, coordinate order and
multiplicity, and checks input-stack exhaustion and output-size bounds. The
same machine at a=3 exercises all four branches; cases also include a=0, empty
assignments, zero, negative and fractional values. The universal theorem proves
all private-stack cleanup and the polynomial bound; finite checks inspect input
exhaustion. Two larger `decide` checks encountered reduction limitations and
were excluded; their executions are covered by the successful full kernel
reductions and independent oracle in the clean final harness run.

Evidence: the 19 December projectless `work/`, including `target-build.log`,
`full-build.log`, `DispatchAudit.lean`, `final-axiom-audit.log`,
`DispatchExamples.lean`, `machine-executions.log`, `check_executions.py`,
`oracle.log`, `execution-validation.json`, source/dependency audits and
`validation-summary.json`.

### 20 December 2026 Sydney — cleared 2×4 pass budget

Can the one-pass lower-pivot estimate pay for all later visits? The checked
induction in `SmithOutsideMinor.twoByFour_cleared_passes_budget` propagates
three determinant widths and a lower-pivot width through the actual trace.
Starting with a cleared top row and nonzero pivot, t pairs cost at most
t(68K+4) plus the released pivot width. The polynomial K allowance and
all hypotheses appear in the Smith plan. Next handle the unrestricted seed
and substitute the pass-count bound in the original dense wire length.

Verified the runtime with `check.py` before and after refreshing main.
Guarded pinned Lake builds of `PhdThesisLean.SmithOutsideMinor` and
`PhdThesisLean` passed. The added Lean lines passed the prohibited-token
scan. The headline axiom report contains propext, Classical.choice and
Quot.sound. The 19 December digest summary supplied to the run reported no
change; its full source record was unavailable. No external computation
was used as proof.

### 21 December 2026 Sydney — unrestricted opening Smith pass

Can the initial column and row sweeps be charged before assuming a cleared
top row? Starting at 96e937f, applied the one-pair pivot credit to the dense
input and expanded the transpose sweep's charge as 17 times the exposed
width sum plus the number of targets. Explicitly identified the one-pair
replay with the completed cross. Lean checked
`SmithMultiplierBudget.initial_cross_budget_credit`, retaining the final
pivot width for the subsequent passes. For 2×4 at k=0 this costs at most
987s+54 in original wire bits. No computational sampling was used.

Commands: sourced the shared environment, ran its check.py, fetched origin
main, and used the guarded pinned Lake runner for
`lake build PhdThesisLean.SmithMultiplierBudget PhdThesisLean`.
The declaration's #print axioms lists propext, Classical.choice and Quot.sound.
The changed module has no prohibited tokens. The dependency's
compositionMachine_outputsInTime requires time bounds for both component
runs. It supplies no missing Smith runtime. The project records only the
19 December literature summary. Next instantiate the cleared 2×4 horizon
and handle the zero seed exit to obtain the full first-isolator bound.

### 22 December 2026 Sydney — complete first isolator on 2×4 inputs

Can the cleared-pass recurrence be paid in original wire bits for every seed?
Starting at 47cbfbd, used the controller's zero-seed exit and its nonzero pass
count t ≤ s. Three dense seed minor bounds at W = seedWidth(s) give the
common allowance K = (s+2)²W+2. The opening credit pays the incoming pivot
width for the remaining passes. Lean checked
SmithOutsideMinor.twoByFour_first_isolate_budget with bound 987s+54+s(68K+4).
The first build needed explicit types for the two dimension checks.
Sourced the shared environment and ran check.py. Guarded pinned
`lake build PhdThesisLean.SmithOutsideMinor PhdThesisLean` passed (9414 jobs).
The changed module passed the prohibited-token scan. The headline
`#print axioms` listed propext, Classical.choice and Quot.sound.
The dependency's compositionMachine_outputsInTime requires a timed run
for each component. This proof supplies a trace charge only. The latest
weekly summary in the checkout is from 19 December; its full review was
unavailable. Next combine both 2×4 stage bounds and bound the encoded output.

### 24 December 2026 Sydney — second-stage charge with a large surviving pivot

Can the final pivot pay for trailing entry widths even when the opening
pivot is larger than the input length? On main at 4a69c0b both optional
exact-turn candidates were already proved. Retained the final pivot factor
in the existing two-row minor credit through the actual stopping time,
including the zero branch. Cancelling that positive factor bounds the
complete second-stage multiplier charge by K+s(17K+2) when P ≤ F·s,
with K=s·seedWidth(s) and pivot magnitudes floored at one. This is a
conditional degree-five bound at variable column count. The next obstacle
is large pivot loss, which can make this multiplicative allowance too weak.
The 19 December literature summary survives in the plan; its full review
was unavailable. No external theorem was needed.

Sourced the saved environment and ran check.py. Verified the unchanged
pins after refreshing main. The guarded Lean 4.35 build checked
`SmithTailCredit.dense_isolate_tail_credit` and
`SmithTailCredit.second_isolate_budget_of_pivot_ratio`. Both axiom audits
listed propext, Classical.choice and Quot.sound. The changed Lean file
passed the prohibited-token scan. Read the dependency's
`compositionMachine_outputsInTime`: its two timed runs remain separate
machine obligations.
The guarded `lake build PhdThesisLean.SmithTailCredit PhdThesisLean` completed successfully (9414 jobs).

### 26 December 2026 Sydney — repeated first-isolator target charges

How much width can the same perpendicular target expose across passes?
Refreshed the clean checkout to edaedcd. Both optional exact-midpoint
candidates were already checked there. Used the earlier-target product in
`cross_scaledTail`. Summing its binary-width contributions over earlier
targets gives Pascal's recurrence, and summing over the controller's actual
passes gives the binomial bound in the proof plan. This takes account of a
zero opening pivot and the per-visit charge even when the target is zero.

Lean checked `midpoint_target_width`, `dense_isolate_target_charge` and
`dense_isolate_target_charge_wire` in `SmithTargetExposure`. For a target
with d predecessors, the original-input bound has degree d+4, regardless
of the number of later columns. Next track which earlier mixed visits can
actually contribute to successive passes. The present estimate permits
exponential growth when both position and pass count vary.

Consulted the 19 December review summary. Its full source record was
unavailable. The targeted Ji v2 scope check is recorded in the Smith plan.
The pinned dependency's `compositionMachine_outputsInTime` requires timed
runs for both component machines. The present proof measures an exposed
target and supplies no such machine execution.

Sourced the saved environment and ran `python3 /workspace/shared/theorem-provers/check.py`
before and after refreshing main. The guarded pinned command
`lake build PhdThesisLean.SmithMultiplierBudget PhdThesisLean.SmithTargetExposure PhdThesisLean`
passed (9,415 jobs). A separate `lake env lean` audit ran `#print axioms`
on the three declarations above, both opening-width lemmas,
`polynomial_budget_iff` and `decompose_valid`. All seven reported only
propext, Classical.choice and Quot.sound. The prohibited-code-token scan
passed for all 287 repository Lean sources. The final staged diff passed
`git diff --cached --check`.

### 27 December 2026 Sydney — divisible midpoint entries in a sweep prefix

Can an earlier column be large but irrelevant to growth at a later target?
Both proposed second-stage examples already had proofs. Starting from
fdbaa18, generalized the prefix product to positive weights. Its induction
uses divisibility of each new pivot into its predecessor. Specializing to
weight one for midpoint-divisible entries gives a bound for the actual
cross pair. The older unfiltered bounds follow as corollaries.

Checked `SmithOutsideMinor.sweep_parallel_minor_weighted` and
`SmithOutsideMinor.cross_scaledTail_midpoint` with the pinned Lean 4.35.0
`lake build PhdThesisLean.SmithOutsideMinor`. Both axiom reports contain
only propext, Classical.choice and Quot.sound. The shared runtime check passed,
the edited Lean file passed the prohibited-token scan, and the dependency
encoding API was inspected read-only. The plan records the available
literature handoff and its limitation. Next, bound the total width of factors
from initially nondivisible entries over successive midpoint sweeps using
the original dense input length. The optimizer theorem remains partial.
The guarded full library build (`lake build`) passed with 9415 jobs.

## 28 December 2026 (Sydney) — actual visits in a Smith sweep prefix

Can a midpoint entry lose its growth charge after the pivot changes?
On main at 600199f, proved a prefix estimate by following the reducer through
each visit. An exact step leaves the outside minor unchanged. A mixed step
spends one power of the magnitude cap. The completed-pass bound now uses
the existing pivot-credit visit counter; see the proof plan for hypotheses
and the scope of the 19/26 December literature handoffs.

Checked declarations in SmithOutsideMinor: sweep_parallel_minor_mixedVisits
and cross_scaledTail_mixedVisits. Commands: shared env.sh and check.py;
guarded pinned lake build PhdThesisLean.SmithOutsideMinor and lake build;
#print axioms on both declarations; prohibited-token scan of the changed
Lean module and git diff --check. The dependency's BinaryArithmetic API was
inspected read-only. Next: bound the cumulative widths of the large entries
at actual mixed visits in original encoded bits, uniformly in column count.
Final module and library builds passed (3227 and 9415 jobs). Both axiom
reports contained only propext, Classical.choice and Quot.sound.

## 29 December 2026 (Sydney) — individual mixed-visit quotients

Question: after replacing prefix length by actual mixed visits on 28
December, can each such visit pay only its own target-to-gcd quotient?
The mixed-coordinate inequality and exact gcd division give
`sweep_parallel_minor_gain`. The determinant identity and the existing
prefix-to-pass estimate give `cross_scaledTail_gain`. These bounds hold for
parallel prefixes and cleared two-row passes respectively. Next bound the
sum of binary widths of the resulting products across passes and stages.
The exact-first-pivot upper bound and matching family are already checked.

Used the saved Start instructions, shared `check.py`, verified the clean
checkout and fetched main, then inspected the pinned MachineCompositionRuntime
component-time hypotheses read-only. The latest available weekly Smith
handoff and source limitations are recorded in the proof plan. In-module
`#print axioms` reports propext, Classical.choice, and Quot.sound for both
theorems. The changed Lean source passed the prohibited-token scan.
The guarded pinned `lake build PhdThesisLean.SmithOutsideMinor PhdThesisLean`
completed successfully for the changed module and full library.

## 30 December 2026 Sydney — can a rational pair certify max loss?

The tracked statement needs both outputs. Compared the integer trace, Ji
and direct elimination in the Smith plan. Used a pointwise upper bound to
avoid a nonempty maximum assumption. After correcting the implicit prime
argument to padicNorm.nonneg, the new module built. MaxObjective.dual_lower
and MaxObjective.checkDual_sound give a universal lower bound and accepted
pair soundness. Both #print axioms lists contain only propext,
Classical.choice and Quot.sound. No prohibited tokens in the new source.
Shared check.py and guarded pinned lake build PhdThesisLean passed (9416 jobs).
Next prove one minimum-valuation pivot lifts the certificate. Construction,
global bit bounds and uniform runtime remain open.

## 31 December 2026 Sydney — does one rational pivot lift both witnesses?

Used the trailing pairing on each column and right-hand side, avoiding
a separate isometry proof. Back substitution keeps all trailing residuals
and fits the first row. MaxObjective.Pivot.pairing, residual and
checkDual_lift passed #print axioms with propext, Classical.choice and
Quot.sound only. Removed two sequencing warnings. Shared check.py and
guarded pinned lake build PhdThesisLean.MaxObjectivePivot and lake build
PhdThesisLean passed (9417 jobs for the library). No prohibited tokens
in changed Lean files. Full 26 December review unavailable. Next select
and permute the pivot or skip a zero column. Total construction and
uniform polynomial bit cost remain open.

## 1 January 2027 Sydney — can every nonempty first column be processed?

Scanned by norm and transported the dual pairing by reindexing the sum.
A zero maximum allows dropping the column and prepending coefficient zero.
MaxObjective.Pivot.exchange_max, exchange_zero, checkDual_rows,
checkDual_skip and checkDual_selected passed #print axioms with only
propext, Classical.choice and Quot.sound. Shared check.py passed. Guarded
pinned lake build PhdThesisLean.MaxObjectiveScan PhdThesisLean passed
(9418 jobs). No prohibited tokens in changed Lean files. Full 26 December
review unavailable. Next handle empty shapes and recurse on column count.
Global binary growth and uniform machine time remain open.

## 2 January 2027 Sydney — can the reductions return both outputs?

Used a largest observation for zero columns and zero weights for zero rows.
Recursed on columns with the certificate proof carried in a subtype.
MaxObjective.Pivot.noColumns, certified and solve_spec passed #print axioms
with only propext, Classical.choice and Quot.sound. Shared check.py and
guarded pinned lake build PhdThesisLean.MaxObjectiveSolve PhdThesisLean
passed (9419 jobs). No prohibited tokens in changed Lean files. Full
26 December review unavailable. Next bound augmented entries by minors,
then handle lifts and uniform encoded cost. thm:max-polytime stays Partial.
