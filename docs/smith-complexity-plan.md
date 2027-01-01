# Polynomial-bit-complexity Smith decomposition

The mathematical max-objective formula is already checked in
`PhdThesisLean/MaxObjectiveSmith.lean`. Its assumptions provide integral matrices
`U,U',V,V'`, `U' * U = 1`, `V * V' = 1`, and a rectangular matrix `U*A*V`
whose off-diagonal entries vanish. It does **not** compute those matrices. The
remaining target is a uniform polynomial-time algorithm, measured in encoded bits,
not a theorem assuming its own runtime witness.

The 19 December Sydney weekly review summary reported no change to the Smith
plan. Its full record was unavailable on 26 December. The latest standalone
checkpoint in this checkout is [13 November 2026 UTC](2026-11-06-literature-review.md#13-november-2026-checkpoint).
The [26 December proof note](#repeated-charges-at-one-target-26-december-2026-sydney)
records a targeted primary-source recheck.

The [12 November computed-trace reduction](#computed-trace-growth-reduction-12-november-2026-utc)
proves that a polynomial transformed-entry prefix width suffices for all five
matrices, and is equivalent to the forward-map growth obligation. Neither
polynomial witness nor a uniform machine bound has been constructed.
The [13 November exact-division increment](#exact-division-phases-13-november-2026-utc)
proves a restricted local invariant for phases with divisible incoming arms;
it does not discharge the global obligation. The
[14 November two-position minor increment](#minors-across-two-exact-positions-14-november-2026-utc)
bounds two successive exact pairs cubically in their common incoming height,
while proving that their divisibility premises need not propagate.
The [15 November arbitrary exact-stage increment](#selected-minors-through-arbitrary-exact-stages-15-november-2026-utc)
now controls any finite exact run, including zero pivots, through selected
incoming minors. The unconditional computed-trace growth witness remains open.
The [16 November transport increment](#selected-minor-transport-through-one-euclidean-reducer-16-november-2026-utc)
bounds selected minors through a single pivot mixing in an outside row;
it does not yet control successive mixtures or close the global witness.
The [17 November minor-family increment](#all-minor-families-through-a-complete-sweep-17-november-2026-utc)
closes all fixed-order minors through successive reducers within one sweep.
It does not bound the incoming width of subsequent alternating sweeps.
The [18 November pair increment](#all-minor-families-across-a-complete-pair-18-november-2026-utc)
now propagates the updated midpoint width across both directions of one pair,
with a cubic original-input minor-bit bound. Repeated pairs/stages and the
uniform machine remain open.

## Output and input contracts

Return an executable finite record containing dimensions, `U,U',V,V',S`, with
`U*A*V=S`, integral inverse identities, and rectangular diagonality. For canonical
Smith form additionally require nonnegative diagonal entries, nonzero entries
before zero entries, and successive divisibility. Those stronger conditions are
useful for the standard Smith interface but are not needed by the existing
max-objective formula. Keep the weaker projection and the canonical result named
separately; do not claim the max formula assumes a divisibility chain.

Use decoder-checked finite Boolean encodings: signed binary integers (canonical
zero), framed row-major entries, and explicit dimension headers. A suitable first
interface uses unary dimensions and binary integer entries so each dimension is
bounded by actual source bit length `s`. Binary dimensions alone cause an edge
case: a `0 × 2^k` input has a short dimension header but a dense `2^k × 2^k`
identity transformation cannot be polynomial output. Either pay for dimensions
explicitly, or use compact transformation descriptions and prove their connection
to the matrix interface. State the choice before attempting a runtime theorem.
Preserve rectangular and empty cases. Do not generalize this encoding claim to
other matrix representations without efficient conversion proofs.

## Checked encoding increment (22 October 2026)

`PhdThesisLean.SmithEncoding.Dense` stores runtime dimensions and a row-major
`List ℤ` with length exactly `rows * cols`; `Dense.toMatrix` interprets it as
`Matrix (Fin rows) (Fin cols) ℤ`. No square or nonempty restriction is imposed.
`SmithEncoding.lean` reuses `LeanNPHardness.BinaryNatLists` framing and parsing
rather than implementing another generic binary-natural foundation.

The concrete format is `true^m, false, true^n, false`, then `m*n` signed fields.
Each field is a sign bit (`false` for nonnegative), followed by the library's
unary-length-framed standard binary encoding of its absolute value. Zero uses
positive sign and the empty binary magnitude. The structural parser checks both
entry count and exhaustion; the complete decoder re-encodes the parsed matrix
and rejects noncanonical strings, including negative zero. `decode_encode`
proves `decode (encode A) = some A`; `encode_of_decode` proves every accepted
string equals that canonical encoding. The exact cost is

```
m + n + 2 + sum_entries (2 * binaryLength(abs(z)) + 2).
```

`dimensions_le_length`, `cells_le_length` and
`accepted_dimensions_le_length` charge headers even for `0 × n` and `m × 0`.
`encode_length_le_of_entry_bits` gives the upper bound
`m + n + 2 + m*n*(2*b + 2)` when every entry's binary magnitude has length at
most `b`. This is a conditional serialization bound, not a global growth bound.
The same codec is available for each returned matrix; no combined decomposition
result, conversion machine, serializer runtime, or polynomial bound on its entries
is supplied by that increment. The output-contract portion of its next step
is addressed below; constructing a decomposition remains open.

## Supplied-output contract increment (23 October 2026)

`SmithDecomposition.Block m n` is a shape-checked view of the existing `Dense`
storage. `Result m n` stores `U,Uinv,V,Vinv,S`. The decidable `Valid` predicate
checks both integral inverse directions, `U*A*V=S`, and rectangular diagonality;
`check_eq_true_iff` specifies the executable checker exactly. `Canonical` adds
nonnegative diagonal entries, nonzeros before zeros, and consecutive divisibility,
with all diagonal conditions indexed by `Fin (min m n)` to preserve empty cases.
`Valid.maxHypotheses` supplies the weaker optimizer assumptions, and
`rhoMax_of_valid` derives the rational max formula for a valid supplied result.
Neither theorem computes that result.

Output serialization consists of five `BinaryNatLists.frame`-framed matrix
encodings in the fixed order `U,Uinv,V,Vinv,S`. Its exact length is twice the
sum of the five matrix encoding lengths plus five. When every stored entry's
binary magnitude length is at most `b`, `encode_length_le_of_entry_bits` gives

```
2 * (5*m + 5*n + 10 + (2*m*m + 2*n*n + m*n)*(2*b+2)) + 5.
```

`encode_length_le_of_input_bits` bounds this by `2*(5s+10+2s²*(2b+2))+5`
for actual input bit length `s`. These are conditional serialization bounds;
there is no proved polynomial bound on `b`, combined output decoder, serializer
machine, or runtime bound for the checker. The first algorithmic obligation is
still to construct a result satisfying `Valid` with controlled coefficient growth.
No paper-dependent algorithm was chosen in this interface increment. The latest
Smith-specific weekly human literature findings were unavailable in the saved
workspace; the first check was reportedly scheduled for 24 October Sydney.
This limits the source review and does not establish absence of external progress.

## Trace execution increment (25 October 2026, Australia/Sydney)

The first unfinished construction obligation is approached through an executable
trace interpreter, not a supplied final decomposition. `SmithTrace.Op m n`
contains distinct-row and distinct-column additions with integer multipliers.
`step` updates the current matrix and the relevant forward/inverse maps together;
row updates accumulate the inverse on the right, column updates on the left.
`run_invariant` proves all four integer inverse identities and `U*A*V=S` for
every finite trace. It has no nonempty, square, rank or determinant hypothesis.

`pack_matrix` proves that enumerating a matrix into the existing dense row-major
storage preserves every entry. `executeDense` accepts `SmithEncoding.Dense` and
returns a finite `Result` after executing the additional trace.
`execute_equivalence` proves its five algebraic identities;
`execute_valid_of_diagonal` yields `Valid` **only given diagonality of the computed
output**. No trace selection is provided. Kernel execution examples cover
noncommuting row and column updates, a rank-deficient rectangular matrix, and
both empty orientations with nontrivial updates to transformations.

The existing signed-binary/unary-dimension input and five-matrix output formats
are reused. Their bit-count theorems still apply, conditional on an entry-bit
bound; the trace is extra input with no claimed encoding, size or runtime bound.
There is no new growth theorem. Permutations, sign normalization and bounded
Bezout/pivot selection are not yet implemented in this interpreter. The next
construction step needs a computable pivot operation and a controlled-growth
selection invariant for singular rectangular inputs, including inverse widths.

Source comparison, accessed **25 October 2026 Australia/Sydney**: reused the
[24 October review](2026-10-24-literature-review.md) and inspected Ji's
[v2, §§4.1, 6.2, 7.3–7.4](https://arxiv.org/html/2607.22524v2), together with
[`Bounds.lean`](https://github.com/JJYYY-JJY/lean-normal-forms/blob/3f80f9524d88a124a49330eb36a2acb5ed41e179/NormalForms/Research/KannanBachem/Bounds.lean)
and [`PolynomialBounds.lean`](https://github.com/JJYYY-JJY/lean-normal-forms/blob/3f80f9524d88a124a49330eb36a2acb5ed41e179/NormalForms/Research/KannanBachem/PolynomialBounds.lean)
at commit `3f80f9524d88a124a49330eb36a2acb5ed41e179`.
The source endpoint requires nonzero determinant; inverse accumulation reverses
composition order. Its width recurrences use pivot-size descent and a determinant
width controlling recursive blocks. Our arbitrary rectangular traces have neither
invariant, so that bound cannot be transferred here. Structural operations and
serialization runtime remain excluded there. This is targeted source inspection,
not independent replay or axiom audit of the external artifact; its Lean 4.32.0
runtime was not installed. No code was copied. The original Kannan–Bachem full-text
access limitation in the weekly review remains; no new broad search is claimed.

## Proof sequence

### Two-row pivot increment (25 October 2026 UTC)

The first unfinished target is still an executable function
`decompose (A : SmithEncoding.Dense) : SmithDecomposition.Result A.rows A.cols`
with `∀ A, Valid A.toMatrix (decompose A)`, followed by the separate global
encoded-bit and uniform-runtime obligations. `SmithPivot.lean` advances its
local pivot component; it does not provide that function.

For arbitrary `State m n`, distinct `r,s : Fin m`, and `j : Fin n`, `gcdTrace`
computes a finite row-addition trace from the two current entries `a,b`.
One quotient subtraction and three additions implementing the signed swap
`(x,y) ↦ (y,-x)` give `(a,b) ↦ (b,-(a.tmod b))`, where the quotient is
`a.tdiv b` (truncated toward zero). The exact absolute remainder is
`a.natAbs % b.natAbs`; strict descent proves termination without a rank or
nonzero-pivot hypothesis. `gcdTrace_correct` proves the second selected entry
is zero, the first has magnitude `Int.gcd a b`, and every outside row is
unchanged. `gcdTrace_preserves_zero` preserves a column whenever both selected
rows were zero there. The sign of the resulting gcd pivot is unspecified.

`pivotDense` materializes all five matrices in the existing unary-dimension,
signed-binary storage. `pivotDense_correct`, `pivotDense_equivalence` and
`pivotDense_preserves_zero` prove the corresponding stored-output properties,
including both inverse directions and `U*A*V=S`. Indices are supplied finite
data; no index/trace codec or machine runtime is claimed. Existing complete
output-bit bounds remain conditional on the width of all five output matrices.
This primitive needs two distinct rows and a column; the eventual controller
must handle missing rows/columns, including empty inputs, without invoking it.
The existing unrestricted interpreter and storage contracts remain in force.

**Retired attempt:** nonnegative Euclidean remainder combined with the signed
swap is a poor complexity choice: `(-N,-(N-1))` goes to
`(-(N-1),-(N-2))` for `N ≥ 3`, admitting linearly many divisions in magnitude.
Truncation sends the same pair to `(-(N-1),1)` and then `(1,0)`. This algebraic
observation motivated the implementation change; only the truncating variant
is committed. The checked termination theorem is not a proved logarithmic
operation bound. No uncontrolled-growth pivoting scheme is promoted to a
polynomial-bit algorithm.

Reused the [24 October weekly review](2026-10-24-literature-review.md) and the
prior source comparison above, read on **25 October 2026 UTC**. Ji
[v2, Theorem 2.1 and §6.2](https://arxiv.org/html/2607.22524v2), accessed in the
recorded 24/25 October reviews, requires nonsingular square matrices and omits
structural machine costs. It does not supply this project's singular rectangular
growth invariant. No new external theorem or code is used, and no fresh broad
search, external replay or new source-access claim is made here. The existing
Kannan–Bachem full-text limitation remains. Local pinned Lean integer APIs supply
truncating division, absolute-value remainder and gcd identities. Read-only
inspection of the pinned `lean-np-hardness` binary arithmetic machines found no
signed binary division/gcd machine to reuse; its unary divisibility machinery
does not establish the required binary costs.

The next mathematical obstacle is a rectangular active-block controller and
controlled-growth invariant for both transformations and inverses. Pairwise
termination and preserved zeros alone do not bound growth over alternating
row/column pivots. Sign normalization, pivot divisibility/selection, full
diagonalization, global widths, machine costs and optimizer composition remain
separate open obligations.

### Active-column controller increment (27 October 2026 UTC)

The target remains `decompose A : Result A.rows A.cols` with
`∀ A, Valid A.toMatrix (decompose A)`, followed by separate polynomial encoded-bit
and uniform-machine proofs. `SmithColumn.lean` advances one controller pass.

`clearColumn Q k` internally enumerates exactly the rows `i.val > k`, computing
each pair pivot from the **updated** entries in column `k`. Its list recursion
and the existing truncating-division pivot are total. If either the kth row or
column is missing, it returns `Q`. No rank, square, nonzero-pivot or nonempty
hypothesis is imposed on this controller. `sweep_clears` proves every listed
nonpivot entry is zero afterward and every pre-existing nonpivot zero survives;
it even permits repeated target rows. `sweep_outside` fixes unselected rows.
`sweep_preserves_zero` preserves columns zero on the pivot and all targets.

The exact protected-prefix invariant is

```
(∀ i l, k ≤ i.val → l.val < k → Q.S i l = 0) →
  ∀ i l, (i.val < k ∨ l.val < k) → (clearColumn Q k).S i l = Q.S i l.
```

`clearColumn_next_zero` advances that zero lower-left block boundary to `k+1`:
all rows `i.val ≥ k+1` are zero in columns `l.val < k+1`. Entries above the
diagonal can remain, so this is a column-elimination invariant.

`clearColumnDense A k` materializes all five matrices using the existing dense
storage. The stored-output theorems prove clearing, that prefix invariant, both
integral inverse directions and `U*A*V=S`. For `A.cols ≤ 1`, the pass at zero
already returns `Valid` (`clearColumnDense_valid_of_cols_le_one`), including
zero-column inputs; this is the weak diagonal contract, not canonical Smith
normalization. General empty orientations also retain the no-op/equivalence
theorems. Kernel-checked specializations cover a 4-by-3 protected prefix with
successive pivots, the weak contract for a signed/initially-zero one-column
input, both empty orientations, `0 × 0`, and a missing diagonal position in a
nonempty rectangle. Separate evaluator regression checks return `[-3,0,0]`
from `[0,-30,21]` and leave an all-zero active column unchanged. Those evaluated
outputs are computational evidence; the universal theorems supply the proofs.

The input remains unary-dimension/signed-binary `Dense`, and the output remains
the five framed matrix encodings. `k` is supplied control data, without a new
index encoding or machine claim. The existing complete-output length bound is
still conditional on the entry width of **all five** matrices. Finitely many
pair calls and terminating division do not prove polynomial arithmetic counts,
global width or serialization time. A following column-operation pass can
reintroduce entries cleared here; a general alternating controller still needs
a progress measure and a controlled-growth invariant for both maps and inverses.
No full diagonalization, sign normalization, divisibility chain, global bound,
uniform machine or optimizer composition is supplied by this increment.

Source record: read the [24 October human-literature review](2026-10-24-literature-review.md)
and the recorded 25 October source comparison on **27 October 2026 UTC**.
Ji [v2, Theorem 2.1 and §6.2](https://arxiv.org/html/2607.22524v2), with artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179),
was externally accessed in those 24/25 October records, not re-accessed today.
Its nonsingular-square arithmetic-trace hypotheses still do not supply the
singular/rectangular growth or structural TM2 invariants above. This controller
uses the already checked local pivot, without a new paper-dependent step or code
copying; no broad daily search, external replay or new literature finding is
claimed. The original Kannan–Bachem full-text access restriction remains a source
limitation, and the signed nonnegative-remainder approach remains retired.
Read-only inspection of pinned `lean-np-hardness` `FinEncoding` and
`BinaryArithmetic` reuses its existing encoding/machine boundary; its binary
successor, predecessor, comparison and addition machines do not supply signed
binary division/gcd or matrix-controller costs. No dependency changes are made.

### Divisibility-aware reduction increment (28 October 2026 UTC)

Question: can the existing pairwise gcd sweeps simply be alternated to isolate
each diagonal entry? **Retired approach:** unmodified alternating gcd pivots
can cycle even on a nonsingular 2-by-2 matrix. Kernel-checked examples in
`SmithReduction.lean` show the transformed matrix
`[[2,2],[0,2]]` becoming `[[2,0],[2,2]]` after a column-operation gcd pivot,
then returning to the original matrix after the corresponding row-operation
pivot. The accumulated transformations need not return; the cycle is in `S`.
Thus termination of each pairwise Euclidean pivot alone is insufficient for
termination of that alternating controller.

`reduceRows` instead tests whether the current pivot `a` divides target `b`.
If so it adds `-(b.tdiv a)` times the pivot row to the target row, fixing the
entire pivot row and clearing the target. This includes `(a,b)=(0,0)`; a zero
pivot with nonzero target goes through the existing terminating gcd branch.
`reduceRows_correct` proves target clearing, gcd magnitude and outside-row
preservation. `reduceRows_preserves_zero` retains common zero columns.
For **nonzero** `a`, `reduceRows_strict` proves strict `natAbs` descent when
`a` does not divide `b`; `reduceRows_progress` gives the alternative of a fixed
pivot row or strict descent. There is no claim that a zero pivot cannot increase.

`transposeState` exchanges the forward maps and inverses using transposition,
with `transposeState_invariant` proving both integral inverse directions and
`U*A*V=S` in the transposed shape. `reduceCols` reuses that construction rather
than a second Euclidean implementation. `reduceCols_clear_or_descend` proves
that a column reduction at a nonzero pivot either retains every zero in the
pivot column outside the pivot row or strictly decreases its magnitude. This
is the local progress invariant needed before assembling alternating passes;
it does not prove termination or growth for such a controller.

`reduceAtColumn` and `reduceAtRow` accept natural control indices and are no-ops
when the pivot/target is missing or equal. `reduceDense` materializes all five
matrices; `reduceDense_equivalence` proves their five integral identities for
both orientations without rank, square or nonempty hypotheses. Universal guards
and kernel-checked examples include both empty orientations, `0 × 0`, a missing
position, equal indices, negative exact division, a nondivisible pair and a zero
pivot. The cycle example also becomes weakly diagonal under exact division.
These specializations are proofs of finite cases, not evidence of an asymptotic
complexity bound.

Encoding remains the existing unary-dimension/signed-binary `Dense` input and
five framed dense output matrices, including both inverse matrices. The Boolean
orientation and two natural control indices are additional input, without a
new control codec or machine claim. The existing output-bit bound is still
conditional on the entry width of **all five** matrices. Strict descent in
numeric magnitude is not a polynomial bit-cost bound: it supplies neither a
logarithmic descent count nor bounds on the other entries or transformations.

Source record: read the [24 October human-literature review](2026-10-24-literature-review.md)
and the recorded 25 October comparison on **28 October 2026 UTC**. Ji
[v2, Theorem 2.1 and §6.2](https://arxiv.org/html/2607.22524v2), with artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179),
was externally accessed in the 24/25 October records, not re-accessed today.
Its nonsingular-square arithmetic-trace hypotheses still do not supply our
singular/rectangular global-growth or structural TM2 obligations. This increment
uses only the existing local pivot and pinned integer/matrix APIs; it is not
derived from a newly inspected external theorem or copied code. No broad daily
search, external replay or fresh source-access claim is made. The original
Kannan–Bachem full-text restriction remains a source limitation. Read-only
inspection of pinned `lean-np-hardness` `FinEncoding` and `BinaryArithmetic`
confirmed the existing binary successor, predecessor, comparison and addition
machines, without a signed binary division/gcd machine to discharge these costs.
No dependencies or pins changed.

Validation/research log: sourced the prepared environment and ran
`python3 /workspace/shared/theorem-provers/check.py` successfully; verified the
clean authorized origin and ancestry, preserved generated `work`, and created
tracking `main` at `8ef42f0`. The saved Start skill was absent from exposed
`.agents` and executor skills; shared `START.md` and repository `AGENTS.md` were
read. Guarded `lake env lean PhdThesisLean/SmithReduction.lean`,
`lake build PhdThesisLean.SmithReduction` and `lake build` passed (the full build
completed 9290 jobs). The source scan found no proof placeholders, unsafe code
or project axiom declarations; the recorded pin hashes stayed identical.
Twenty new `#print axioms` checks, plus `MaxObjectiveSmith.rhoMax_rational_smith`
and `SmithDecomposition.rhoMax_of_valid`, use only `propext`, `Classical.choice`,
`Quot.sound` or subsets. Early proof-script failures concerned a simplification/equality
orientation and a nested finite example, and were repaired; no mathematical
assumption was added. Resource-guarded commands use the prepared Lean 4.35.0
runtime with two threads, without installation or cache changes.

Next: assemble active-block passes using the exact-division branch and lift
the fixed-column/strict-descent alternative across a finite sweep, handling
zero pivots explicitly before claiming an alternating controller terminates.
Controlled global growth of `S,U,Uinv,V,Vinv`, polynomial operation counts,
uniform encoded machines and optimizer composition remain open. The headline
`thm:max-polytime` remains partial.

### Remaining construction sequence

1. Establish elementary operations over **integers**, with explicit inverse
   transformations and local growth bounds. `SmithRowOperations.lean` is the first
   increment: reversible row addition, equality with mathlib transvection
   multiplication, `natAbs ≤ (C+1)*H`, and the power-of-two bound
   `natAbs ≤ 2^(a+b+1)`. It has no operation-count or machine-runtime theorem.
   `SmithTrace.lean` now connects row/column additions to a finite transformation
   trace preserving `U*A*V=S` and both inverse identities, with dense output.
   `SmithPivot.lean` adds a signed swap and terminating pairwise gcd pivot;
   sign normalization and controlled active-block selection remain to connect.
2. Select and cite a controlled-coefficient polynomial Smith algorithm, such as
   the Kannan–Bachem route already cited by the thesis. Inspect the primary
   algorithm before fixing invariants. The [24 October literature baseline](2026-10-24-literature-review.md)
   identifies Ji's existing Lean Kannan–Bachem artifact as a priority comparison:
   inspect its growth recurrences and inverse accumulation, while retaining our
   singular/rectangular cases and full structural TM2 costs. Its stated theorem
   covers nonsingular square inputs and arithmetic traces only.
   Existence of Smith form over a PID or
   termination of naive Euclidean pivoting does not provide this complexity bound.
   Mathlib's field-valued transvection diagonalization is not an integer
   unimodular replacement.
3. Formalize executable pivot/gcd/divisibility steps and an invariant proving
   termination, integral equivalence, and the required normal form. Prove the
   global coefficient-growth invariant: the local row bound by itself can
   compound exponentially when repeated, so it is insufficient.
4. Prove polynomial operation count, polynomial intermediate binary lengths, and
   bounds for transformation matrices **and inverses**, not only `S`. Supply
   finite-machine costs for signed binary arithmetic, gcd/division, indexing,
   copying and serialization. Compose to one `TM2ComputableInPolyTime` witness
   uniform over all runtime dimensions, with no unit-cost integer arithmetic.
5. Instantiate the checked max-objective formula. Include rational denominator
   clearing and its output-bit cost, rational optimizer serialization, the cost of
   `U*b`, and prime/valuation/threshold handling under the thesis's actual input
   model. Specify fixed-prime versus prime-as-input costs explicitly. A polynomial
   decomposition alone does not automatically finish these remaining adapters.

No canonical-library upgrade or duplicated complexity core is part of this queue.
The separate Complexitylib adapter is coordinated independently.

## Exact daily research prompt

> Work in phd-thesis-lean on the missing polynomial-bit-complexity Smith
> decomposition ingredient of thm:max-polytime. Read repository instructions,
> TODO.md, docs/smith-complexity-plan.md and THEOREM_STATUS.md; inspect current
> HEAD/status and preserve unrelated work. Bootstrap the repository's pinned
> stable Lean/mathlib environment using docs/cloud-bootstrap.md; check disk and
> resources before builds. Review the latest weekly human literature findings
> as required by TODO.md before choosing research. Begin with the first unfinished
> proof-plan obligation, state its exact theorem, computational encoding and
> unresolved invariant, and
> make a bounded serious attempt at one coherent increment. Preserve integer
> unimodularity, rectangular/empty cases, and actual binary input/output costs.
> Keep local arithmetic, algorithm correctness, global growth bounds and uniform
> machine runtime as separate claims. Build changed modules and the library,
> audit headline declarations, update status and commit/push verified increments
> to the existing authorized origin. Do not reopen the completed all-different
> CSP queue, duplicate the Complexitylib adapter, upgrade pins, change schedules,
> publish environment configuration, or count routine maintenance as mathematics.
> Report exact verified progress, failed approaches and the next unresolved step;
> an inconclusive run is acceptable.

## Stopping criteria

- Stop an increment at one coherent proved invariant or interface with successful
  builds and explicit axiom audits. No `sorry`, project axioms or assumed runtime
  evidence may be hidden in a completed claim.
- If the selected algorithm's global growth invariant is unresolved, record the
  obstacle rather than promoting local bounds or scalar-operation counts to a
  polynomial-bit theorem. Do not fill an inconclusive run with certificate churn.
- Stop commands at bootstrap disk/memory/time guards, pin drift, unexpected remote
  identity, conflicting work, or unsupported required setup. Report the exact
  command and blocker. Do not delete unrelated caches or force a build into the
  roughly 3 GiB remaining in the current validation worker.
- Mark `thm:max-polytime` complete only after a concrete uniform machine,
  encoded-bit polynomial bound, total correctness and the final max-objective
  composition all build and pass axiom audits.

## Research log — 30 October 2026 (Australia/Sydney)

**Question and exact obligation.** The first unfinished construction target is
still a computable `decompose (A : Dense) : Result A.rows A.cols` with
`∀ A, Valid A.toMatrix (decompose A)`. Can the pairwise fixed-pivot/strict-descent
alternative now be lifted across complete active sweeps? The unresolved
controller invariant must survive *later* pair reductions, rather than just
establishing progress at one intermediate matrix. Controlled global growth of
all five matrices is a further, separate unresolved invariant.

**Checked increment.** `SmithSweep.lean` computes `sweepRows` with the existing
divisibility-aware pair reduction and quotients from the updated entries.
`sweepRows_nonzero_le` proves that a nonzero pivot stays nonzero and never grows
in magnitude. Thus later operations cannot undo an earlier strict decrease.
`sweepRows_progress` proves that the whole pivot row is fixed or its magnitude
strictly decreases. Visited nonpivot entries and pre-existing zeros are cleared
and remain clear, including with repeated targets; outside rows and common
zero columns are preserved.

`cross Q k` computes an active-column sweep followed by the transposed
active-row sweep, reusing `SmithColumn.activeRows`. For `r = ⟨k, hr⟩`,
`c = ⟨k, hc⟩`, `P = cross Q k`, the exact new controller theorem is

```
Q.S r c ≠ 0 →
  ((∀ i, k < i.val → P.S i c = 0) ∧
   (∀ j, k < j.val → P.S r j = 0)) ∨
  (P.S r c).natAbs < (Q.S r c).natAbs.
```

`cross_isolated_or_descend` proves this without square, rank or determinant
hypotheses. `cross_nonzero_le` retains nonzeroness and nonincrease.
`cross_prefix` fixes every earlier row or column provided both zero blocks
between the protected prefix and active block were zero. That preservation
does not require a nonzero pivot. Missing diagonal positions are no-ops,
including both empty orientations. `crossDense_equivalence` materializes all
five outputs and proves both integral inverse directions and `U*A*V=S`;
`crossDense_isolated_or_descend` and `crossDense_prefix` apply to those outputs.

The encoding remains unary dimension headers and signed binary row-major
entries, with all five framed dense output matrices, including both inverses.
`k` is additional control data, without a new codec or machine-cost claim.
The existing complete-output bit bound remains conditional on *all five*
matrices' entry widths. Numeric descent alone is not a polynomial bound in
binary input length. There is no recursive diagonalizer, global coefficient
bound, operation-count theorem, uniform machine or optimizer composition here.
Zero pivots are processed by the total passes but excluded from the nonzero
progress theorem; the checked `1 × 2` specialization `[0,6]` becomes `[6,0]`.

**Sources and reuse.** Read the latest [24 October human-literature review](2026-10-24-literature-review.md)
and its recorded 25 October source comparison before selecting this increment.
Ji [v2, Theorem 2.1 and §6.2](https://arxiv.org/html/2607.22524v2), with artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179),
was externally accessed in the 24/25 October records, not re-accessed today.
Its nonsingular-square arithmetic-trace theorem does not supply our rectangular
global-growth invariant or structural TM2 costs. No new external theorem or
code is used, external artifact replayed, or broad daily search claimed. The
original Kannan–Bachem publisher full-text restriction remains a source limit.
The signed nonnegative-remainder variant and unmodified alternating gcd sweeps
remain retired. Read-only inspection of the pinned `lean-np-hardness`
`FinEncoding`, `BinaryNatLists` and `BinaryArithmetic` APIs confirmed existing
framing and binary successor/predecessor/comparison/addition machines; none
supplies the signed binary division/gcd or matrix-controller cost obligation.
No generic encoding or machine foundations were duplicated.

**Attempts and validation.** Verified the selected published environment source
version, clean authorized origin and fetched ancestry; preserved generated
`work`, then created tracking `main` at `d9e3a29`. No other Lean worker was
running. The saved Start skill was absent from exposed skill locations and the
executor catalog; shared `START.md` and repository `AGENTS.md` were read.
Sourced `/workspace/shared/theorem-provers/env.sh`; the required
`python3 /workspace/shared/theorem-provers/check.py` passed with exact runtime,
pins, dependency HEADs and imports, without installation. Used `prepare.py`'s
resource-guarded runner with two threads, the existing cache and unchanged
limits. The general proofs checked on the first attempt; subsequent finite
examples needed explicit row-list/Euclidean unfolding and the repository's
existing `backward.isDefEq.respectTransparency=false` elaboration setting.
Those proof-script repairs added no mathematical assumptions.

`lake env lean -Dbackward.isDefEq.respectTransparency=false PhdThesisLean/SmithSweep.lean`,
`lake build PhdThesisLean.SmithSweep`, and `lake build` passed; the final library
build completed 9292 jobs. Thirty new `#print axioms` checks and the existing
`MaxObjectiveSmith.rhoMax_rational_smith` / `SmithDecomposition.rhoMax_of_valid`
use only `propext`, `Classical.choice`, `Quot.sound` or subsets. Kernel-checked
examples cover negative exact division with repeated targets, a protected
prefix in a rectangle, a zero pivot, both empty orientations,
`0 × 0` and a missing position. Separate guarded evaluator outputs show
`[[6,4,0],[0,6,0]]` becoming `[[-2,0,0],[6,-18,0]]` after one pass and
`[[-2,0,0],[0,-18,0]]` after two; these are regression evidence, not a universal
two-pass theorem or an asymptotic bound. Source scanning found no proof
placeholders, unsafe code or project axiom declarations; recorded pin hashes
remain identical.

**Next.** Define a recursive active-pivot isolator from the checked alternative,
with explicit zero-pivot seeding/block selection and protected-prefix induction,
then connect active-block recursion to `Valid`. Before claiming polynomial bit
complexity, still establish a suitable global growth invariant for
`S,U,Uinv,V,Vinv`, polynomial operation counts, concrete binary arithmetic and
structural machines, and final optimizer composition. `thm:max-polytime` remains
partial. This run stops at the audited finite-pass invariant.

### Recursive single-position isolation (30 October 2026 UTC)

**Question and exact obligation.** The first unfinished construction target
remains `decompose A : Result A.rows A.cols` with
`∀ A, Valid A.toMatrix (decompose A)`. The next coherent component now checked
in `SmithIsolation.lean` is the total function `isolate Q k`. For arbitrary
runtime rectangular dimensions and `hr : k < m`, `hc : k < n`, its exact
isolation theorem is

```
Isolated (isolate Q k) k hr hc
```

where `Isolated P k hr hc` means
`(∀ i, k < i.val → P.S i ⟨k,hc⟩ = 0) ∧
 (∀ j, k < j.val → P.S ⟨k,hr⟩ j = 0)`.
There is no nonzero, square, rank or determinant hypothesis.

**Zero handling and termination.** `sweepRows_eq_of_zero` proves that if the
resulting pivot of a finite row sweep is zero, the entire state is unchanged,
including both maps and both inverses. Its proof uses the pair's gcd identity:
a zero gcd forces both input entries to be zero, so exact division has multiplier
zero. Thus `cross_isolated_of_zero` proves that a seeding pair of passes whose
resulting pivot is zero already has both active arms clear. Otherwise the result
enters `isolateNonzero`, which repeats the existing `cross` until the decidable
arm test succeeds. Every recursive call strictly reduces the **numeric** pivot
magnitude by `cross_isolated_or_descend`; `cross_nonzero_le` keeps it nonzero.
The initial seeding pass is outside that descent claim and can increase a zero
pivot. No new nonzero-entry search is necessary for this weak contract: an
isolated zero may precede a nonzero trailing block. Canonical zero ordering
remains a separate problem.

**Preserved invariants and encoding.** `isolate_invariant` retains both integral
inverse directions and `U*A*V=S`. `isolate_prefix` fixes every earlier row or
column under the two prior zero-block hypotheses. `isolate_next_zero` advances
both boundaries to `k+1`, including when the isolated pivot is zero. Missing
positions return the original state (`isolate_of_missing`), covering `0 × n`,
`m × 0` and `0 × 0`. `isolateDense` packs all five computed matrices into the
existing unary-dimension/signed-binary row-major format; its equivalence,
isolation and prefix theorems refer to that stored output. The natural control
index is still additional input with no new codec or machine claim. Existing
complete-output bit bounds remain conditional on the entry width of **all five**
matrices. Numeric descent gives termination, not a polynomial bound in binary
input length, intermediate widths, arithmetic cost or structural machine steps.

**Sources and reuse.** Before choosing work, searched the current repository
for newer literature reviews; the latest remains the
[24 October human-authored-research review](2026-10-24-literature-review.md).
Read it and the recorded 25 October comparison on **30 October 2026 UTC**.
Ji [v2, Theorem 2.1 and §6.2](https://arxiv.org/html/2607.22524v2), artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179),
was externally accessed in the 24/25 October source records, not re-accessed
today. Its nonsingular-square arithmetic-trace result still lacks our
rectangular/global-growth and uniform-machine scope. This increment depends
only on the existing checked local reductions and sweeps, without a new external
theorem or copied code. No broad daily literature search, external replay or
fresh source-access claim is made. The Kannan–Bachem publisher full-text access
limitation remains. The signed nonnegative-remainder and unmodified alternating
gcd-sweep approaches stay retired. Read-only inspection of pinned
`lean-np-hardness` `FinEncoding`, `BinaryNatLists` and `BinaryArithmetic`
reconfirmed existing codecs and binary successor/predecessor/comparison/addition
machines; they do not provide signed division/gcd or matrix-controller costs.
No generic foundation, dependency or pin was changed.

**Attempts and checked evidence.** Verified the selected published source version
and clean authorized origin, fetched `main` at `d702a27`, checked ancestry and
preserved generated `work` while creating tracking `main`. No overlapping Lean
worker was running. The saved Start skill is still absent from the exposed
executor catalog and `.agents` skill locations; used repository `AGENTS.md` and
shared `START.md`. Sourced the published environment; required `check.py` passed
for exact toolchains, pins, dependency sources and imports, without installation.
Used the unchanged resource-guarded runner and two threads. Early proof scripts
needed conditional reduction in the hypothesis, explicit zero-update function
equalities and an explicit `Fin.val = k` goal; these were elaboration repairs,
not additional assumptions or a repeated failed mathematical approach.

Targeted `lake build PhdThesisLean.SmithIsolation` and full
`lake build PhdThesisLean DiscreteMetricRegression` passed (9297 full-build jobs).
An import/type/axiom audit of eighteen new declarations plus
`MaxObjectiveSmith.rhoMax_rational_smith` and `SmithDecomposition.rhoMax_of_valid`
passed with only `propext`, `Classical.choice`, `Quot.sound` or subsets.
Kernel-checked specializations cover protected prefixes, an initially zero pivot,
both empty orientations, `0 × 0` and a missing position. Guarded evaluator
regressions show multi-pass isolation of `[[6,4,0],[0,6,0]]` to
`[[-2,0,0],[0,-18,0]]`, row and column seeding of zero pivots, and an isolated
zero with trailing entry `5`. Those outputs are computation evidence; the
universal theorems prove the claims. A comment/string-aware scan of 167
project/adapter Lean files found no prohibited proof placeholders, axiom
declarations, unsafe code or `native_decide`; recorded pin hashes and all
dependency HEADs/clean tracked sources were unchanged. `git diff --check` passed.
Detailed build, audit and scan evidence is in the ignored
`.research/smith-isolation-2026-10-30/` directory.

**Next unresolved step.** Recurse over all diagonal positions, using
`isolate_next_zero` and prefix preservation to prove rectangular diagonality
and return `Valid` for every input. That will still be correctness of a weak
diagonalizer, not a polynomial-bit Smith result. Global bounds for
`S,U,Uinv,V,Vinv`, bit-polynomial operation counts, concrete binary arithmetic
and structural machines, and optimizer composition remain separate obligations.
`thm:max-polytime` stays Partial. This run stops at audited single-position
isolation rather than starting another research increment.

### Full weak diagonal decomposition (31 October 2026 UTC)

**Checked increment.** The first unfinished construction obligation is now
proved exactly:

```lean
decompose (A : SmithEncoding.Dense) : SmithDecomposition.Result A.rows A.cols
decompose_valid (A : SmithEncoding.Dense) :
  SmithDecomposition.Valid A.toMatrix (decompose A)
```

Both declarations are in `PhdThesisLean.SmithDiagonalization`. This is the weak
integer diagonal contract consumed by the optimizer, without canonical signs,
zero ordering or successive divisibility. The function takes the input alone;
there is no supplied trace, decomposition, nonzero-pivot witness or assumed
runtime witness. It covers arbitrary singular/rectangular matrices and empty
orientations. All five matrices are materialized, including integral inverses
in both directions.

**Invariant and proof.** `Prefix Q k` says every off-diagonal entry touching a
row or column strictly before `k` is zero. This includes the completed diagonal
block as well as both zero-block boundaries; the boundaries alone would not
state that earlier diagonal positions were completed. `isolate_prefix_succ`
combines the existing protected-prefix theorem and advancement of both block
boundaries. The new `finish Q k` recurses on `min m n - k`, using the existing
terminating isolation at each available position. `finish_invariant` retains
`Uinv*U=U*Uinv=1`, `V*Vinv=Vinv*V=1` and `U*A*V=S`. `finish_diagonal` concludes
that every off-diagonal entry is zero when all available positions are done.
Packing the final state therefore yields `decompose_valid` and
`decompose_check`. `finish_of_done` and `decompose_of_empty` retain the complete
initial state when the rectangular diagonal is empty. A zero diagonal entry
may still precede a nonzero entry; that is permitted by `Valid`.

**Encoding and limits.** Input is still the checked unary-dimension,
row-major signed-binary `Dense` encoding. Output is still the five framed dense
matrices, charging signs, dimensions, all four transformations and their entries.
There is no extra control-index input to `decompose`. The existing full-output
bound `2*(5s+10+2s²*(2b+2))+5` remains conditional on a common bit-width bound
`b` for all entries. No polynomial bound on `b` is proved, and this terminating
algorithm is not asserted to have controlled growth. The outer dimension
recursion does not bound the inner numeric-magnitude descent, intermediate
coefficients, arithmetic operations, parsing, traversal or serialization.
There is no uniform machine or final optimizer composition. Consequently
`thm:max-polytime` remains Partial.

**Literature and reuse.** Read the newer
[30 October weekly review](2026-10-30-literature-review.md) before choosing work
on **31 October 2026 UTC**; it supersedes the 24 October review as the current
checkpoint. Reuse its source inspection and versions/access dates, without a
new external access or broad daily search. Ji
[v2, Theorem 2.1 and §6.2](https://arxiv.org/html/2607.22524v2)
(1 August 2026), artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179),
was re-accessed **30 October** by that review. Its explicit `hdet : A.det ≠ 0`
and square input are stronger assumptions than our arbitrary rectangular,
possibly singular input, and its arithmetic-trace bound excludes structural
machine costs. The review classifies that evidence as source inspection, not
independent replay or axiom audit. The review's descriptive-complexity v1.4.0
artifact and norm-oracle preprint likewise supply no Smith runtime theorem.
The Kannan–Bachem full-text access gap remains. This increment uses only the
existing isolation theorems, with no copied external proof or new dependency.
The signed nonnegative-remainder and unmodified alternating gcd-sweep
approaches remain retired. Read-only inspection of pinned `lean-np-hardness`
`FinEncoding`, `BinaryNatLists` and `BinaryArithmetic` confirms the reusable
binary codecs and finite-machine addition interface; it provides no global
matrix-growth invariant or general signed division/gcd controller here.

**Validation and attempt record.** Read repository `AGENTS.md` and the saved
shared `START.md`; no separately exposed Start skill was found. Sourced
`/workspace/shared/theorem-provers/env.sh` and passed the required `check.py`
before any proof command; no installation was needed. Verified the clean
`solresol/phd-thesis-lean` origin, fetched `b812845`, preserved generated `work`
and created tracking `main` after verifying identical ancestry. Refreshed pins
still matched the prepared receipt. The runtime status exposes a `cecfg`
identifier different from the parent's supplied `asenvcfg` identifier; no
identity equivalence is inferred. The exact runtime/toolchain/pin/artifact
checks passed, without configuration changes.

The first elaboration failed only when rewriting an ordinary conditional in a
dependent-conditional goal in `finish_of_done`. Explicit case splitting repaired
it; failed output containing elaborator-generated placeholders is not accepted
proof evidence. The final guarded target build passed (3,202 jobs) and full
`lake build PhdThesisLean DiscreteMetricRegression` passed (9,300 jobs), with
two threads, the existing cache and unchanged resource guards. A separate
import/type/axiom audit covers all eleven new declarations and the existing
`MaxObjectiveSmith.rhoMax_rational_smith` and `SmithDecomposition.rhoMax_of_valid`.
Only `propext`, `Classical.choice`, `Quot.sound` or subsets occur. Kernel-checked
specializations cover rectangular, negative/rank-deficient and empty inputs;
guarded evaluations separately check multi-pass output, a zero diagonal before
a nonzero one, and supplied-output checker acceptance. These computations are
regression evidence, not the universal proof or a complexity bound. Build/audit
and source-scan evidence is retained under ignored
`.research/smith-diagonalization-2026-10-31/`.

The comment/string-aware scan of 170 project/adapter Lean files found no
prohibited tokens. All 1,215 axiom reports in the full build likewise use only
the three standard axioms above or subsets. Build logs replay existing module
and deprecation warnings (22 in the target closure, 551 in the full library);
the new module and separate final audit have no warnings or errors. The exact
prepared pin hashes, all dependency HEADs and clean tracked dependency sources
were rechecked. `git diff --check` passed.

**Next unresolved step.** Establish a controlled-growth algorithm/invariant for
all five matrices, including inverse widths, and bit-polynomial operation
counts; the current naive recursion has no such guarantee. Compare the
rectangular/singular hypotheses before transferring any Kannan–Bachem bound.
Then implement the actual signed-binary arithmetic and structural machines and
compose the optimizer with denominator clearing and residual evaluation costs.
This run stops at the audited total-correctness increment.

### Binary descent for one isolation (1 November 2026 UTC)

**Question and chosen subobligation.** Can the numeric descent of the existing
weak diagonalizer be sharpened to a bit-length bound before attempting a global
growth proof? The first unfinished obligation remains a controlled-growth
algorithm, not mere existence of diagonal form. The bounded increment here is
the semantic sweep-pair count for one call of its already checked isolator:

```lean
isolationPasses_le_input_length (A : SmithEncoding.Dense) (k : ℕ) :
  isolationPasses (SmithTrace.initial A.toMatrix) k ≤
    (SmithEncoding.encode A).length + 1

isolate_eq_bounded_crosses (A : SmithEncoding.Dense) (k : ℕ) :
  ∃ count ≤ (SmithEncoding.encode A).length + 1,
    crosses (SmithTrace.initial A.toMatrix) k count =
      SmithIsolation.isolate (SmithTrace.initial A.toMatrix) k
```

The namespace is `PhdThesisLean.SmithIsolationCount`. The counter follows the
existing branches; replay equality covers the entire five-matrix state. A
semantic transition has no assigned arithmetic, evaluation or machine cost.

**Proof and encoding.** Each selected gcd divides the incoming pivot magnitude;
this composes across both sweeps. Strict descent therefore implies
`2*new ≤ old` (`cross_failure_halves`) and strict binary-size descent
(`cross_failure_size`). `nonzeroPasses_le_size` counts at most one pair per
incoming pivot bit, including the successful pair. For zero seeding,
`cross_pivot_le` bounds the seed by the incoming matrix height: a column sweep
ending in zero was entirely idle, while a nonzero result cannot grow during
the row sweep. The dependency's `BinaryNatLists.encodeNat_length_eq_size`
and new `entry_size_le_input_length` charge pivot bits to the exact encoding.
The extra one pays for seeding; missing positions take zero pairs.

The existing unary-dimension/signed-binary dense input and five framed output
matrices retain signs, canonical zero, framing, empty-dimension costs and both
integer inverses. Supplied `k` has no new codec. There are no square, rank or
nonzero initial-pivot hypotheses; exact replay preserves integral equivalence.

**Unresolved invariant.** Later diagonal stages receive transformed matrices;
their encoded lengths have no proved polynomial bound in the original input.
Repeated local row-addition bounds compound their factors. Pivot halving alone
bounds neither the other entries of `S,U,Uinv,V,Vinv` nor internal Euclidean
work. The inspected controlled-Hermite route requires nonzero-minor hypotheses
unavailable for a general singular rectangle; no global-bound transfer was
proved. This bounded attempt stops at the checked semantic iteration invariant.

**Sources and reuse.** Read the [30 October weekly review](2026-10-30-literature-review.md)
on **1 November 2026 UTC**. Targeted re-access that day covered Ji
[arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2) (1 August 2026),
§§3.2, 5, 6.2 and 7.2, and its
[pinned endpoint](https://github.com/JJYYY-JJY/lean-normal-forms/blob/3f80f9524d88a124a49330eb36a2acb5ed41e179/NormalForms/Research/KannanBachem/Bounds.lean)
at `3f80f9524d88a124a49330eb36a2acb5ed41e179`. Its square/nonsingular
input and prepared nonzero-minor invariant do not cover this arbitrary
rectangular/singular target; its arithmetic trace excludes structural machine
costs. The elementary binary-divisor argument also appears in its §5.
This increment independently proves it for the existing local controller;
no external code, theorem or dependency was imported. This was source
inspection, without external replay or axiom audit. The review's original
Kannan–Bachem full-text access gap remains; no new access to it or broad daily
search is claimed. Read-only inspection of pinned `lean-np-hardness`
`BinaryNatLists`, `FinEncoding` and `BinaryArithmetic` reused the codec bridge,
without finding a ready signed division/gcd or global matrix machine here.

**Validation and attempts.** Read `AGENTS.md` and saved shared
`/workspace/shared/theorem-provers/START.md`; no separate Start skill was exposed
in filesystem or executor/cloud catalogs. Published environment version/readiness
matched. Sourced `env.sh` and passed `check.py` before proofs and after the
builds, using exact prepared Lean 4.35.0, pins and clean dependency artifacts.
Verified clean authorized `solresol/phd-thesis-lean` origin and fetched `main`.
Generated `work` and `origin/main` both equalled
`7bc0d35e4a0b6b4691d895b4508aca1fbbcc5fb3`; preserved `work` before creating
tracking `main`. No unrelated checkout, dependency, configuration or schedule
changes occurred; Raksasa was not accessed.

The general proofs elaborated without mathematical changes. A missing
`Nat.size_mul` API probe led to the existing `Nat.size_bit` bridge. Nonzero
well-founded traces did not kernel-reduce under `decide`; explicitly labeled
guarded evaluations check them instead. Universal proofs are independent of
those computations. Kernel examples cover all-zero, both empty orientations,
`0 × 0` and missing counts. An unreachable tactic warning was removed.

Guarded `lake build PhdThesisLean.SmithIsolationCount` (3,202 jobs) and
`lake build PhdThesisLean DiscreteMetricRegression` (9,302 jobs) passed. The
separate import/`#print axioms` audit covers all 26 new public declarations,
`SmithDiagonalization.decompose_valid`, `rhoMax_rational_smith` and
`rhoMax_of_valid`; only `propext`, `Classical.choice`, `Quot.sound` or subsets
occur. All 1,197 full-build axiom reports satisfy the same check. The
comment/string-aware scan of 172 project/adapter Lean files found no prohibited
tokens; `git diff --check` passed. The new module/audit have no warnings or
errors; the builds replay 22/551 existing warnings. Resource guards and two
threads were retained. Logs, scan and intermediate failures remain in ignored
`.research/smith-isolation-count-2026-11-01/`.

**Next.** Establish a polynomial global width invariant for
`S,U,Uinv,V,Vinv` through every rectangular/singular diagonal stage, with a
controlled reduction algorithm if necessary. Then combine semantic pass
counts with internal Euclidean/arithmetic counts and actual binary machines,
including parsing, traversal, copying and complete serialization. Finish the
optimizer composition with denominator clearing and residual costs. The weak
diagonalizer is correct; the headline `thm:max-polytime` remains Partial.

### Local pivot widths and complete output size (2 November 2026 UTC)

**Question and exact increment.** The first unfinished obligation remains a
controlled-growth algorithm for arbitrary singular rectangles. Can the internal
Euclidean work, including both inverse maps and temporary signed-swap additions,
be bounded before attempting its global invariant? In the new namespace
`PhdThesisLean.SmithPivotBounds`, `gcdTrace_length_le` proves

```lean
(gcdTrace (n := n) r s h a b).length ≤ 8 * b.natAbs.size
```

Two nonterminal divisions at least halve the second magnitude. Every multiplier
is bounded by the incoming pair's common height (`gcdTrace_coefficient_le`).
`gcdTrace_prefix_pow_bound` then bounds all five matrices after **any prefix**
of the actual addition trace by `2^(d+8c(c+1))`, given incoming state height
`2^d` and pair magnitudes strictly below `2^c`. This controls even incomplete
signed swaps and the inverse updates in their opposite composition order.

For complete dense input length `s`, `pivot_prefix_bound` supplies the bound
`2^(8s²+9s)` with no supplied trace or output-width assumption.
`pivotDense_output_length_le` and `reduceDense_output_length_le` consequently
bound the full five-matrix encoding by `64s⁴+72s³+16s²+10s+25` bits. The latter
is the existing total single-entry reduction in either orientation, including
exact division, zero pivots, equal/missing indices and empty shapes. Input is
the unchanged unary-dimension, row-major signed-binary encoding; output charges
every sign, field frame, dimension and inverse entry. Supplied control indices
have no new codec. Existing integer equivalence theorems are unchanged.

**Attempt and unresolved invariant.** To compose the general bound using only
its incoming state height, one can take `c=d+1`; repeatedly applying that
quadratic width update does not produce a polynomial in the original input.
The new local proof therefore does not close even a whole isolation's global
width bound. A sharper invariant must control the selected active entries
independently across reductions and diagonal stages, while retaining bounds on
`U,Uinv,V,Vinv,S`. This is a limitation of the available bound, not a proved
superpolynomial lower bound for the algorithm. The trace length counts row
additions; division, multiplication, parsing, traversal, copying, list
construction and complete serialization have no assigned machine runtime here.

**Sources and reuse.** Read the latest
[30 October weekly review](2026-10-30-literature-review.md) on **2 November**.
Reuse its source/access record without fresh external access: Ji
[arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2), dated 1 August 2026,
and artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179),
accessed 30 October by the review and re-accessed 1 November as recorded above.
Its square/nonsingular hypotheses and arithmetic-trace scope still exclude
this general target. This is reviewed preprint/source evidence, not an external
replay or axiom audit. The original Kannan–Bachem full-text access gap remains.
No external theorem is needed for this elementary local proof; the retired
nonnegative-remainder and unmodified alternating-gcd approaches remain retired.
Read-only inspection of pinned `lean-np-hardness` `BinaryNatLists`,
`FinEncoding` and `BinaryArithmetic` reuses the binary-size bridge and confirms
the existing addition/codec APIs; no generic foundations, dependencies or pins
were duplicated or changed. No broad daily search is claimed.

**Commands, repairs and checked evidence.** Read `AGENTS.md` and shared saved
`START.md`; the executor skill catalog is empty, so no separate Start skill was
available. The published environment version and current readiness matched.
Sourced `env.sh` and passed required `check.py` before proofs and after builds,
without installation. Clean generated `work` and live `origin/main` both equalled
`0f1b6dfc4a8ee80e20dc643a80e790dc25f8fb64`; preserved `work` and created tracking
`main`. No unrelated checkout, configuration or schedule was changed; Raksasa
was not accessed. The initial auxiliary natural lemma needed an explicit positive
divisor: modulo zero does not justify descent. Its callers supply that fact
from the existing nonzero branch. Controlled unfolding repaired recursive
simplification; the prefix-length API was corrected to bound by the full trace.
These repairs added no target assumption.

Using the unchanged guarded runner and two threads,
`lake build PhdThesisLean.SmithPivotBounds` passed (3,203 jobs), followed by
`lake build PhdThesisLean DiscreteMetricRegression` (9,304 jobs). A separate
import/type/`#print axioms` audit of all 21 new public declarations and
`decompose_valid`, `rhoMax_rational_smith`, `rhoMax_of_valid` passed with only
`propext`, `Classical.choice`, `Quot.sound` or subsets. All 1,260 full-build
axiom reports satisfy the same check. Kernel computations cover Fibonacci and
signed/zero division traces, both empty orientations, `0 × 0`, missing indices
and the documented quartic expansion. The new module and final audit have no
warnings/errors; builds replay 22/555 existing warnings. The comment/string-aware
scan of 174 project/adapter Lean files found no prohibited tokens, and
`git diff --check` passed. Logs and intermediate failures are retained under
ignored `.research/smith-pivot-bounds-2026-11-02/`.

**Next.** Establish a global controlled-growth invariant for selected active
entries and all four integral transformations, valid for singular rectangles,
then combine it with the local bounds and semantic counts. Concrete uniform
signed-binary arithmetic and structural machines, their polynomial encoded-bit
costs and final optimizer composition remain absent. `thm:max-polytime` stays
Partial. This run stops at the audited local increment.

### Complete sweep-pair widths (3 November 2026 UTC)

**Question and exact increment.** The first unfinished obligation remains a
controlled-growth algorithm for arbitrary singular rectangles. Can the existing
selected-column invariant avoid compounding the single-pivot width update at
every target in a finite sweep? Yes: `SmithSweepBounds.lean` now proves

```lean
sweepRows_prefix_pow_bound ... (hc : 0 < c)
    (hQ : Bounded Q (2 ^ d))
    (hS : ∀ i, (Q.S i j).natAbs < 2 ^ c) :
  Bounded (run Q ((sweepRowsTrace Q r j rows).take t))
    (2 ^ (d + rows.length * (8 * c * (c + 1))))
```

The column hypothesis concerns only the incoming selected column. The existing
`reduceRows_column_bound` preserves it at pair boundaries, including a zero
pivot, so every pair uses the same `c`. `sweepRowsTrace_run` replays the actual
divisibility-aware controller on all five matrices. Repeated targets and the
pivot itself are permitted. Prefixes include temporary signed-swap additions;
the inverse updates retain their opposite composition order.

For actual complete dense input length `s`, put `W=s+8s²(s+1)` and
`C=W+8s(W+1)(W+2)`. Transposition turns the second sweep into actual column
instructions. `crossTrace_run` proves `run Q (crossTrace Q k) = cross Q k`;
`crossTrace_input_prefix_bound` bounds **every** prefix magnitude of all five
matrices by `2^C`. `crossTrace_length` and
`crossAdditions_le_input_length` bound the semantic addition count by
`8s²+8s(W+1)`. `crossDense_output_length_le` bounds the complete five-matrix
output by `2*(5s+10+2s²*(2(C+1)+2))+5`. Thus one pair has degree-seven widths,
degree-four addition counts and degree-nine output size. This proves the
suggested fixed-column exponent for the current controller rather than assuming
it or iterating the prior coarse bound blindly.

**Encoding and remaining invariant.** Input remains the decoder-checked unary
dimension headers and row-major signed binary integers; output includes five
framed dense matrices, signs, zero fields, dimensions and both integral inverses.
There are no square, rank or nonzero-pivot hypotheses. Missing positions and both
empty orientations have empty traces. The runtime position `k` still has no new
codec. Addition counts assign no cost to division, multiplication, traversal,
trace construction, copying, tests or serialization. A pair need not isolate
the pivot: the rectangular regression still has a nonzero lower arm afterward.
Iterating this degree-seven width update over a bit-bounded number of pairs does
not yield a polynomial global bound. That is a limitation of the available bound,
not a superpolynomial lower bound on the algorithm. Repeated isolation and all
later diagonal stages need a sharper invariant or controlled reduction method,
followed by uniform binary machines and optimizer composition.
`thm:max-polytime` stays Partial.

**Sources and reuse.** Read the latest available
[30 October review](2026-10-30-literature-review.md) on **3 November UTC**;
no newer review was present after fetching current main. Reuse its version and
access record for Ji [arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2),
dated 1 August 2026, artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179),
accessed 30 October by the review and 1 November as recorded above. Its square,
nonsingular arithmetic model is not the rectangular encoded-machine theorem.
This remains source inspection, without external replay or an external axiom
audit. The original Kannan–Bachem full text remains unverified here under the
recorded access limitation; no fresh access or broad literature search is claimed.
This increment needs no new external theorem. Read-only inspection of pinned
`lean-np-hardness` `FinEncoding`, `BinaryNatLists` and `BinaryArithmetic` reuses
the existing size/codec and machine boundary; no generic foundations or signed
division/gcd machine were duplicated, and no dependencies changed.

**Attempts, commands and checked evidence.** Read `AGENTS.md`, saved shared
`START.md`, TODO and status. The independent fresh-task runtime gate passed
before proof work, with source/receipt persistence recorded before sourcing.
Verified the clean authorized origin, fetched `main` at
`b4da47e5dc9c4f0a18cbfe48bb00a1d47ae888ba`, verified ancestry and unchanged pins,
preserved generated `work` at `038f365`, and created tracking `main`.
The initial elaborations needed explicit simplification of an empty-trace branch
and the correct `List.map_take` orientation. These proof-script repairs added
no mathematical assumption. All failures remain in ignored logs.

Using `prepare.py`'s guarded runner, exact absolute Lean/Lake 4.35.0 binaries,
two threads and existing caches, `lake build PhdThesisLean.SmithSweepBounds`
passed (3,204 jobs), then `lake build PhdThesisLean DiscreteMetricRegression`
passed (9,310 jobs). The separate import/type/`#print axioms` audit covers all
34 new public declarations and eight correctness/optimizer endpoints; all use
only `propext`, `Classical.choice`, `Quot.sound` or subsets. All 1,306 full-build
axiom reports satisfy the same check. The new module and separate audit have
no warnings or errors; builds replay 22/551 existing warnings. Six kernel
computations cover exact division, repeated targets, zeros, missing indices and
empty shapes. Two explicitly labeled evaluator regressions check nonzero
Euclidean recursion, a protected prefix, trace counts and a still-unisolated
rectangle; these computations do not prove the universal bounds. The
comment/string-aware scan of 180 project/adapter Lean files found no prohibited
tokens. Final runtime/pin/dependency checks and `git diff --check` passed.
Evidence remains under ignored `.research/smith-sweep-bounds-2026-11-03/`.
No other repository, configuration, schedule or user computer was changed.

**Next.** Control widths across repeated sweep pairs and diagonal stages in the
original input bits, retaining all four transformation matrices and inverse
identities. Then assign actual binary arithmetic and structural machine costs
and compose denominator clearing, optimizer construction and residual evaluation.
This run stops at the audited single-pair increment.

### Forward maps suffice for state widths (4 November 2026 UTC)

**First unfinished obligation and bounded attempt.** The missing ingredient is
still a controlled-growth decomposition for every singular rectangular `Dense`
input: find a fixed polynomial in its original encoded length bounding every
intermediate coefficient through repeated sweep pairs and diagonal stages,
then implement and bound a uniform machine. The existing weak diagonalizer's
correctness is already proved. Iterating `crossWidth` is still inadequate;
this run does not repeat that substitution as a proposed polynomial proof.
Instead, remove the need for independent growth recurrences for three of the
five state matrices.

The exact new implication in `SmithForwardBounds.lean` is

```lean
bounded_of_input_forward (A : Dense) (Q : State A.rows A.cols) (d : ℕ)
    (hQ : Invariant A.toMatrix Q)
    (hU : ∀ i j, (Q.U i j).natAbs ≤ 2 ^ d)
    (hV : ∀ i j, (Q.V i j).natAbs ≤ 2 ^ d) :
  Bounded Q (2 ^ stateWidth (SmithEncoding.encode A).length d)
```

Here `stateWidth s d = (s+2)*(d+s+1)`. For an integral square map `T` with
integral left inverse `B`, `inverse_entry_natAbs_eq_adjugate` proves
`|(B)ij| = |(adjugate T)ij|`, since `det T` is a unit. Reusing
`RationalWitnessBounds.det_natAbs_le_pow` on the cofactor row-replacement
formula gives `inverse_natAbs_le_pow`:

```
|Tij| <= 2^d and B*T=1  ==>  |Bij| <= 2^(m*(d+size(m))).
```

`mul_entry_natAbs_le` charges every summand of a rectangular product.
Consequently `U*A*V=S` gives `|Sij| <= 2^(2d+3s)` using dimensions and input
entries charged to the original encoding. The common exponent above dominates
both inverse bounds and this product bound. `trace_prefix_bound` applies the
implication to any actual addition prefix; the existing `run_invariant` proves
its integral identities, including unfinished signed swaps. No square,
nonsingular, rank, sign or nonempty hypothesis is imposed on the input.

**Encoding, output and exact remaining invariant.** Input is still unary
runtime dimension headers followed by signed/framed row-major binary entries.
For `B=(s+2)*(d+s+1)`, `output_length_le_of_forward` bounds all five stored
matrix encodings by `2*(5s+10+2s²*(2(B+1)+2))+5`, including both inverses,
signs, canonical zero fields, framing and dimensions. Thus a polynomial bound
on the two forward maps would suffice for polynomial state and output widths.
The two forward-map bounds are **hypotheses of this implication**, not completed
evidence for the global target. No uniform polynomial `d=P(s)` through the
computed repeated sweeps and diagonal stages has been proved. This is the next
unresolved invariant; a different controlled reduction may still be necessary.
Arithmetic identities, existing algorithm correctness, this conditional size
reduction, global growth, semantic operation counts and actual uniform-machine
runtime remain separate claims. Division, multiplication, traversal, copying,
trace construction and serialization receive no machine cost here. Final
optimizer composition is unchanged and `thm:max-polytime` remains Partial.

**Literature and reuse.** Before choosing the increment, read the latest
[30 October weekly human-literature review](2026-10-30-literature-review.md);
no newer review exists on the fetched `main`. Its source record is reused:
Ji [arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2), v2 dated
1 August 2026, artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179),
accessed 30 October in the review and 1 November in the recorded source check.
Its Theorem 2.1 and section 6.2 require nonsingular square inputs and exclude
structural machine costs, so they do not discharge our singular rectangular
encoded-machine target. This remains reviewed preprint/artifact inspection,
not an independent external build or axiom audit. No new external theorem is
used or fresh paper access claimed on 4 November; this step uses the existing
kernel-checked determinant bound and inspected pinned mathlib adjugate APIs.
The original Kannan–Bachem full text remains unverified under the recorded
access restriction. No broad daily search or author contact occurred. The
nonnegative-remainder and unmodified alternating-gcd approaches remain retired.
Read-only inspection of pinned `lean-np-hardness` `BinaryNatLists` and
`BinaryArithmetic` reuses the existing codec/size boundary; no signed gcd or
matrix-controller machine was found or duplicated. Dependencies are unchanged.

**Validation and attempts.** The saved Start skill is absent from the executor
and cloud catalogues and checkout `.agents/skills`; read the saved shared
`START.md` and repository `AGENTS.md`. The fresh task passed the complete
published runtime gate before proof work, without installation. Verified the
public authorized repository ID `1307230856`, origin and clean generated `work`
at `b1d0934330b861ceb7ee85d53cae8f11708c2b19`; fetched identical live `main`,
verified ancestry, preserved `work` and created tracking `main`. Exact pins,
dependency sources and prepared artifacts remained unchanged.

The core proof checked after two API corrections (`Nat.size_le` with
`Nat.lt_two_pow_self`, and the finite-sum interface). One empty-case example
needed the existing dense zero matrix rather than an unnecessary definitional
equality to the abstract zero function. These were proof-script repairs,
without changed assumptions. Seven kernel-checked specializations cover a
negative determinant, an unfinished swap in a rectangle, both empty orientations
with nontrivial transformation maps, `0 × 0`, and an empty product dimension.
Using the saved guarded runner, exact Lean/Lake 4.35.0 and two threads,
`lake build PhdThesisLean.SmithForwardBounds` passed (3,212 jobs), then
`lake build PhdThesisLean DiscreteMetricRegression` passed (9,311 jobs).
The separate import/type/axiom audit covers all nine new declarations and six
prior endpoints, including `decompose_valid`, `rhoMax_rational_smith` and
`rhoMax_of_valid`: fourteen reports use only `propext`, `Classical.choice`,
`Quot.sound` or subsets; `stateWidth` is axiom-free. All 1,315 full-build axiom
reports pass the same check. New module and independent audit have no warnings;
builds replay 47/551 existing warnings. All 181 project/adapter Lean sources
pass the comment/string-aware prohibited-token scan; diff checks pass.
The final complete runtime/pin/dependency startup gate also passed unchanged.
Evidence and failed intermediate scripts remain in ignored
`.research/smith-forward-bounds-2026-11-04/`. No other checkout, adapter,
configuration, schedule or user computer was changed. Stop at this one audited
conditional increment; the coordinator handles any later Raksasa synchronization.

### Complete trace and width-dependent addition count (5 November 2026 UTC)

**Question and bounded attempt.** The first unfinished obligation is still a
single fixed polynomial `P`, independent of dimensions and entries, bounding
both forward maps by `2^(P(s))` at every prefix of the computed diagonalizing
trace, for every `Dense A` with original length `s=(SmithEncoding.encode A).length`.
Yesterday's cofactor implication does not establish it. Inspection of pivot
descent and determinant bounds did not produce that invariant; iterating the
inadequate degree-seven `crossWidth` bound was not repeated as a polynomial
proof. A bounded independent integer simulator explored small-entry matrices
and banded families with an explicit width cap. It suggests swelling, but is an
unverified mirror, not a Lean replay, counterexample family or superpolynomial
lower bound. Its tentative measurements are excluded from checked evidence.
The coherent checked increment instead reduces the **global semantic addition
count** to a width invariant, connecting all sweeps and diagonal stages.

**Exact checked increment.** In `PhdThesisLean.SmithTraceCount`, the computed
`crossesTrace`, `isolateTrace`, `finishTrace` and `decomposeTrace` lists replay
the existing controllers. `isolationPasses` supplies the count internally; no
supplied trace, count or decomposition is extra input. The corresponding `_run`
theorems prove equality of complete five-matrix states. In particular:

```lean
decomposeTrace_result (A : Dense) :
  (run (initial A.toMatrix) (decomposeTrace A)).result = decompose A

decomposeTrace_valid (A : Dense) :
  Valid A.toMatrix (run (initial A.toMatrix) (decomposeTrace A)).result
```

These statements have no width, nonzero-pivot, rank, square or runtime premise.
They preserve both integral inverse directions and `U*A*V=S`. The missing-index
and empty-shape theorems return empty traces; dense output still pays for the
identity maps. `PrefixWidth Q ops b` means exactly
`forall t i j, |(run Q (ops.take t)).S i j| < 2^b`. For `b>0`,
`crossTrace_length_le_of_width` gives `8*(m+n)*b` additions per pair;
`isolationPasses_le_of_width` gives `b+1` pairs including zero seeding;
`finishTrace_length_le_of_width` sums over `min(m,n)-k` stages. The final theorem
is `decomposeTrace_length_le_of_width A b hb h`:

```
h : PrefixWidth (initial A.toMatrix) (decomposeTrace A) b,  hb : 0 < b
  ==> (decomposeTrace A).length <= 8*s*s*b*(b+1).
```

The width hypothesis covers **every addition prefix**, including the actual
column/row midpoint and unfinished signed swaps. A final-output-only bound
would not suffice. `PrefixWidth.initial`, `.left` and `.right` transfer it to
the correct starting state of each recursive subtrace.

`decomposeTrace_length_le_of_forward` explicitly assumes that every prefix has
`|Uij| <= 2^d` and `|Vij| <= 2^d`. The preceding forward-map theorem then gives
`b=B+1`, where `B=(s+2)*(d+s+1)`, and count `8*s*s*(B+1)*(B+2)`.
**No polynomial `d=P(s)` is proved.** Input/output retain the decoder-checked
unary dimensions, row-major signed/framed binary entries and five framed dense
matrices. `dimensions_le_length` charges empty dimensions and bounds the stage
count and `m+n` by `s`. The existing conditional output bound remains
`2*(5s+10+2s^2*(2(B+1)+2))+5`; it is not a new unconditional result.
Elementary row/column additions are counted, without charging their scalar
implementation, multiplication, signed division, traversal, copying, tests,
trace construction or serialization. The trace is not claimed to be efficiently
constructed. Arithmetic correctness, global growth, this conditional semantic
count, uniform machine runtime and optimizer composition remain separate.
`thm:max-polytime` stays Partial.

**Literature and reuse.** Read the latest available
[30 October weekly review](2026-10-30-literature-review.md) on **5 November UTC**;
no newer review exists on fetched main `51581cc`. Reuse its source/access record:
Ji [arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2), v2 dated
**1 August 2026**, artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179),
accessed **30 October** by the review (also recorded on 1 November above).
Its Theorem 2.1/section 6.2 require nonsingular square input and exclude
structural machine costs; they do not prove our rectangular/singular invariant.
This is source inspection, not external replay or axiom audit. The review's
descriptive-complexity v1.4.0 and norm-oracle paper likewise supply no such
invariant. The Kannan--Bachem full-text access limitation remains. No fresh
external access, broad daily search, new external theorem or copied code is
claimed. Read-only inspection of pinned `lean-np-hardness` `FinEncoding`,
`BinaryNatLists` and `BinaryArithmetic.binaryAdd_outputsInTime` reuses the codec
and genuine binary-machine boundary. No generic foundation or signed gcd
machine was duplicated. Retired approaches and dependency pins stay unchanged.

**Gates, attempts and validation.** The coordinator resolved the apparent
configuration-ID mismatch as different identifier namespaces and supplied the
catalogue name/repository mapping. Supported status reports running/connected
at the expected published version. Verified clean authorized origin
`solresol/phd-thesis-lean`, fetched `51581cc5ce838c2ac230a3a938770c9e54083b73`,
verified ancestry, preserved generated `work` and created tracking `main`.
No other environment/worker was launched. Saved Start skill locations remain
empty; read repository `AGENTS.md` and shared `START.md`. The full startup and
final `check.py` gates passed: exact tools, prepared artifacts, pins, dependency
HEADs, clean dependency sources and representative imports. No installation,
upgrade, configuration publication or user-machine access occurred.

Proof scripts needed a case split instead of nonexistent `List.take_min`, and
explicit positivity before natural subtraction. Direct finite `decide` attempts
could not unfold well-founded controller recursion and were removed; no failed
script is accepted evidence. The saved resource-guarded runner, absolute pinned
Lean/Lake 4.35.0, two threads and existing caches built
`PhdThesisLean.SmithTraceCount` (3,215 jobs), then
`PhdThesisLean DiscreteMetricRegression` (9,314 jobs). The new module has no
warnings; build logs replay 47/555 existing warnings. All 1,325 library-build
axiom reports use only standard axioms. A **separate Lean process by this same
worker**, not review by another agent/person, checks types and `#print axioms`
for all 23 new declarations and six existing correctness/forward/optimizer
endpoints. All 29 reports use only `propext`, `Classical.choice`, `Quot.sound`
or subsets, with no audit warnings/errors.

Five kernel theorem specializations cover a signed rank-deficient rectangle,
three empty orientations and a missing position. A labeled exact-division
execution gives four additions, `[2,0,0,6]` and checker acceptance. Eight separate
guarded evaluator cases compare all five outputs with the old diagonalizer,
check validity, measured prefix widths and both count formulas: exact division,
a multi-pass rectangle, negative/rank-deficient input, zero seeding, a zero
before a nonzero diagonal, and empty shapes. Counts are `4,15,10,18,2,0,0,0`.
These are regression evidence, not universal or asymptotic proofs. All 184
project/adapter sources pass the comment/string-aware prohibited-token scan;
`git diff --check` passes. Evidence is under ignored
`.research/smith-growth-2026-11-05/`.

**Next.** Prove a fixed input-bit polynomial for both forward maps at every
prefix, or supply and verify a controlled-growth replacement. The new theorem
would then bound semantic additions; actual arithmetic/structural machines,
complete output handling and optimizer composition remain required. Stop at
this audited trace/count reduction. The coordinator handles Raksasa sync and
keeps its old schedule paused.

### Determinantal target numerators and the remaining pivot-row freedom (8 November 2026 UTC)

**First unfinished obligation.** For the existing computed trace, the precise
growth target is one fixed polynomial, uniform in dimensions, entries and trace
prefixes:

```lean
∃ P : Polynomial ℕ, ∀ A : Dense, ∀ t : ℕ,
  let s := (SmithEncoding.encode A).length
  let Q := run (initial A.toMatrix) ((decomposeTrace A).take t)
  (∀ i j, (Q.U i j).natAbs ≤ 2 ^ P.eval s) ∧
  (∀ i j, (Q.V i j).natAbs ≤ 2 ^ P.eval s)
```

This is the **unproved target**, not a new declaration or accepted premise of
the headline theorem. Input is the existing unary dimension headers and
signed/framed row-major binary entries, of exact length
`m+n+2+sum_entries(2*size(abs(z))+2)`. Output remains five framed dense matrices,
including both inverses and dimension costs in empty orientations. The existing
conditional output and semantic addition-count implications do not supply `P`.

**Bounded attempt and checked increment.** Investigated whether determinant
numerators can replace the compounding per-sweep height estimates. The new
`SmithPivotMinors.lean` proves `gcdTrace_prefix_minors`: every actual addition
prefix preserves selected `S,S` minors and mixed `S,U` minors, even inside a
signed swap. With `a=Q.S[r,j]`, `b=Q.S[s,j]`,
`R=reduceRows Q r s h j`, and **signed** output pivot `g=R.S[r,j]`,
`reduceRows_target_numerators` gives the exact integer identities

```
g * R.S[s,l] = a * Q.S[s,l] - b * Q.S[r,l]
g * R.U[s,c] = a * Q.U[s,c] - b * Q.U[r,c].
```

They hold for zero entries and the exact-division shortcut as well as the
Euclidean branch, without nonsingular or square hypotheses. The direct
`pivot_target_numerators` theorem covers the underlying Euclidean operation.
`reduceCols_target_numerators` transposes these into `S,V` identities, using
`R.V[c,s]` and the corresponding two incoming forward columns.

`reduceRows_target_scaled_bounds` retains the gcd divisor: with
`d=gcd(a,b)=abs(g)`, the magnitudes of the two left sides are bounded by the
sums of the two incoming magnitude products. For a nonzero selected pair,
selected-entry height `H`, source-row height `K`, and source-map height `F`,
`reduceRows_target_bounds` gives target heights `2HK` in `S` and `2HF` in `U`.
From identity maps, `initial_target_forward_scaled_bound` sharpens the latter to
`d*abs(R.U[s,c]) <= max(abs(a),abs(b))`. The dense specialization
`dense_target_forward_bound` gives `abs(R.U[s,c]) <= 2^s`, and
`dense_target_forward_bits` gives `size(abs(R.U[s,c])) <= s+1`. The dense
statements are unconditional, including an all-zero selected pair, which leaves
the target identity row unchanged. They bound **only the cleared target row at
the completed pair**, not the pivot row, all intermediate magnitudes, inverse
entries, or complete output. Existing all-five prefix bounds remain necessary.

**Exact obstacle, without a false algorithmic lower bound.** These identities
do not control the pivot row after repeated mixed-orientation sweeps. The
parametric theorem `fixed_column_shear` checks `A=[[1],[0]]` and the trace
`[row 0 1 t]`: the transformed matrix remains `A`, all four integral inverse
identities hold, and `U[0,1]=t` for every integer `t`. Thus transformed-entry
bounds and their minors alone cannot bound forward maps on arbitrary valid
traces. The new mixed minors also leave this pivot-row freedom. This retires
that unrestricted inference, **not** the existing diagonalizer: the shear family
is not claimed to be generated by `decomposeTrace`, and proves no growth lower
bound for that controller. A proof must use its actual quotient choices and
control pivot-row representatives, or verify a controlled-growth replacement.
No new global invariant, polynomial arithmetic count, uniform machine, complete
output cost or optimizer composition follows; `thm:max-polytime` stays Partial.

**Literature and dependency reuse.** Read the latest
[6 November review](2026-11-06-literature-review.md) before choosing this step.
Reuse its actual source record, with external access dated **6 November 2026**:
Ji [arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2), v2 dated
**1 August 2026**, and artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179).
Its Theorem 2.1/section 6.2 require nonsingular square inputs and exclude
structural machine costs; the recorded source inspection is not independent
artifact replay or an axiom audit. The
[Kannan–Bachem publisher abstract](https://epubs.siam.org/doi/10.1137/0208040)
does not establish bounds for our controller, and full-text access remains
unavailable in that review. Senellart–Gnatenko
[2609.18261v1](https://arxiv.org/abs/2609.18261), dated **16 September 2026**,
and descriptive-complexity **v1.4.0** supply no immediate Smith invariant in the
review. Coverage is explicitly partial; no fresh external access, broad daily
search or new external theorem is claimed here. This increment is proved from
existing project arithmetic and trace definitions. Read-only inspection of the
pinned `lean-np-hardness` `FinEncoding`, `BinaryNatLists` and `BinaryArithmetic`
reuses their existing codec and true TM2 cost boundary; no generic foundations,
signed gcd machine or isolated Complexitylib adapter were duplicated or changed.

**Runtime, attempts and validation.** Used only the selected saved runtime,
whose native source config is
`f4c4ae6d-5a2c-43a6-a161-c34781e84e76~cecfg_6ad84ddfad5c81a29ec606357426b447`,
version `f4c4ae6d-5a2c-43a6-a161-c34781e84e76~cecfgver_6aea433dd60c81a2acd44e4790f53979`.
The coordinator verified the theorem-provers catalogue selector/name/repository
mapping and absence of overlapping thesis workers. No additional worker or
environment was launched. Supported startup wait completed; status became
running/connected with current observations and enforced policy. Read AGENTS
and shared `START.md`; no separate Start skill was exposed. The complete startup,
post-fetch and final readiness gates passed unchanged for thesis, Littlewood
and Scholz. No repair, preparation, installation, receipt fabrication, pin change,
environment publication or user-machine access occurred.

Verified clean authorized origin `https://github.com/solresol/phd-thesis-lean.git`
at `355327ef8f45a57c3dc391609ebf6c5240a3fd7e`; fetched identical live main,
verified ancestry, preserved generated `work` and created tracking `main`.
Proof-script failures involved explicit unfolding at a pivot rewrite, multiplying
an exact-division identity before cancellation, natural-number positivity, and
unfolding well-founded recursion for finite examples. They were repaired without
changing mathematical assumptions; failed runs are not accepted evidence.

The saved guarded runner, absolute pinned Lean/Lake 4.35.0, two threads and
existing caches passed `lake build PhdThesisLean.SmithPivotMinors` (3,203 jobs)
and `lake build PhdThesisLean DiscreteMetricRegression` (9,322 jobs). The targeted
build replays 22 existing warnings and the full build 555; the new module has
none. A **separate Lean process by this same worker**, not second-person/agent
review, checks all ten new public declarations and eight existing correctness,
optimizer, prefix-bound and empty-guard endpoints with `#print axioms`: all 18
reports use only `propext`, `Classical.choice`, `Quot.sound` or subsets. All
1,365 full-build axiom reports pass the same audit (38 axiom-free). Eleven kernel
specializations cover negative gcd sign, a temporary swap prefix, exact division,
zero seeding, an all-zero pair, rank deficiency, rectangular transpose/forward-map orientation,
three empty/missing cases and the parametric shear height obstruction. They are
finite/parametric regression proofs, not an asymptotic global bound.
All 192 project/adapter Lean sources pass the comment/string-aware prohibited
token scan; `git diff --check` passes. Evidence, the independent-process audit
and failed attempts remain in ignored `.research/smith-minors-2026-11-08/`.

**Next.** Find a controller-specific invariant that bounds the still-free pivot
rows and remains valid through alternating row/column sweeps and diagonal stages,
or verify a controlled-growth replacement. Do not repeat the unrestricted
minor-to-forward-map inference above. Then reuse the existing conditional inverse,
output and addition-count bounds before addressing actual uniform machines and
optimizer composition. Stop at this audited local increment. The coordinator
handles any Raksasa synchronization and keeps its old thesis schedule paused.

### Quotient-telescoping local prefix widths (9 November 2026 UTC)

**Question and first unfinished obligation.** The target remains one fixed
`P : Polynomial ℕ` such that, for every `A : Dense` and every addition prefix
`Q = run (initial A.toMatrix) ((decomposeTrace A).take t)`, both
`(Q.U i j).natAbs` and `(Q.V i j).natAbs` are at most `2 ^ P.eval s`, where
`s = (SmithEncoding.encode A).length`. This is still unproved. Input uses
unary dimension headers and signed/framed row-major binary entries, with exact
length `m+n+2+sum_entries(2*size(abs(z))+2)`; output remains all five framed
dense matrices. Empty dimensions still pay for their transformation identities.

The 8 November minor identities leave the pivot row uncontrolled globally.
Rather than repeat the invalid inference from small transformed entries or
state validity alone, this increment uses the **actual Euclidean quotients**.
The bounded question is whether a single pivot's previous quadratic bit-width
estimate can be replaced by a linear estimate, including its pivot row and
temporary addition prefixes. No algorithm or dependency is replaced.

**Checked mathematics.** In `SmithPivotLinearBounds.lean`, `pairStep_bound`
proves that a completed quotient subtraction and signed swap multiplies a
common all-five magnitude bound `H` by at most `|q|+1`. On the two selected
rows its forward action is `[[0,1],[-1,q]]`; the inverse update uses
`[[q,-1],[1,0]]`. Both have linear quotient dependence. The separate
`pairStep_prefix_bound` includes the three unfinished swap additions with
factor `8*(|q|+1)`. Neither theorem assumes an invariant or a nonzero pivot.

For `q=a.tdiv b`, `quotient_height_bound` proves

```
(|q|+1)*|b| <= 2*max(1,|a|,|b|).
```

When `b` is nonzero, the next maximum is exactly `|b|`, since the truncating
remainder is smaller. This couples coefficient growth to magnitude descent.
Induction through the actual generated trace proves
`gcdTrace_prefix_height_bound`: for every `t`, all five matrices of
`run Q ((gcdTrace r s h a b).take t)` have magnitude at most

```
H * max(1,|a|,|b|) * 2^L,  L = (gcdTrace r s h a b).length.
```

The first four additions cost at most `16*H*max(1,|a|,|b|)`; the recursive
endpoint estimate costs only twice this incoming magnitude factor. Each is
absorbed by `2^4` for those four additions. The all-zero branch is an empty
trace and uses `max(1,...)`, so there is no lost zero case or illicit division.
The scalar parameters may be arbitrary relative to `Q`: the theorem bounds
the trace they generate. The dense specializations use the actual entries.

The existing semantic count `L<=8c`, for selected magnitudes below `2^c`,
then gives `gcdTrace_prefix_pow_bound` with exponent **`d+9c`** for incoming
height `2^d`, replacing `d+8c(c+1)`. This includes `c=0` and every temporary
swap prefix on both forward maps, both inverses and the transformed matrix.
`pivot_prefix_bound` specializes to **`2^(10s)`** in original dense input bits.
`reduceRows_pow_bound` retains the exact-division shortcut; total column/row
wrappers retain all missing-index guards. The existing encoding theorem now
gives `pivotDense_output_length_le` and `reduceDense_output_length_le`:

```
complete five-matrix output length <= 80s^3 + 16s^2 + 10s + 25.
```

The latter theorem covers both orientations, singular/rectangular inputs and
empty/missing no-ops. The previous quadratic local width and quartic output
estimates remain valid, but are superseded for this single-entry use. These
are arithmetic and full serialization-size proofs, not serializer or arithmetic
machine-time bounds. No new global operation count or uniform machine follows.

**Sources and reuse.** Read the latest available
[6 November weekly human-literature review](2026-11-06-literature-review.md)
before selecting this work; no newer review exists on fetched main `a6aff98`.
Reuse its source versions and access dates, **6 November 2026 UTC**:
Ji [arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2), v2 dated
**1 August 2026**, artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179),
has nonsingular-square hypotheses and an arithmetic cost model excluding
structural operations. It does not supply our rectangular/singular global
prefix bound. The
[Kannan–Bachem publisher abstract](https://epubs.siam.org/doi/10.1137/0208040)
does not establish a bound for our controller, and the review's full-text
access limitation remains. Its Senellart–Gnatenko
[2609.18261v1](https://arxiv.org/abs/2609.18261), **16 September 2026**, and
descriptive-complexity **v1.4.0** findings do not close this invariant either.
Coverage remains partial. This run makes no fresh external-access claim,
daily broad search, external artifact replay or axiom audit. The proof above
uses project definitions and pinned Lean integer division identities alone;
no proposed step depends on a newly imported external theorem.
Read-only inspection of pinned `lean-np-hardness` `FinEncoding`,
`BinaryNatLists` and `BinaryArithmetic.binaryAdd_outputsInTime` confirms reuse
of the existing codec and the separate true TM2 cost boundary. No generic
foundation, arithmetic machine or Complexitylib adapter was duplicated.

**Environment, attempts and checks.** The coordinator verified the named
theorem-provers selector and no overlapping research task before launching this
worker. Runtime status reports the same native source configuration/version as
the 8 November record above, running/connected with current observations.
The full shared startup gate passed thesis, Littlewood and Scholz without repair.
Read repository `AGENTS.md` and shared `START.md`; no separate filesystem Start
skill was exposed. Verified the authorized origin, clean generated `work` at
`a6aff9872cb73df07a76fed2a7194bb2d9200d6f`, fetched identical live main, checked
ancestry, preserved `work` and created tracking `main`. No additional cloud
worker, installation, pin change, configuration publication, schedule change
or user-machine access occurred. A delegated **read-only** mathematical review
checked the quotient argument and final code/documentation; the reviewer made
no edits and ran no builds. This worker performed all Lean executions.

Initial failed scripts used a missing Python import path, insufficiently
general matrix dimensions, and nonlinear arithmetic tactics that did not
normalize nested products. Explicit matrix cases, exact inverse formulas and
monotonicity of multiplication resolved these failures without new assumptions.
Failed logs are not accepted proof evidence. The saved resource-guarded runner,
absolute pinned Lean/Lake 4.35.0, `env_for('thesis')`, two threads and existing
caches passed the changed module build (3,204 jobs), then
`lake build PhdThesisLean DiscreteMetricRegression` (9,325 jobs).
The new module has zero warnings; the builds replay 22/551 existing warnings.
All 1,384 full-build axiom reports use only `propext`, `Classical.choice`,
`Quot.sound` or subsets (38 are axiom-free).
A separate Lean process checks the types and `#print axioms` of all 12 new
public declarations and eight existing decomposition, empty-guard, trace/count,
forward-bound, shear-obstruction and optimizer endpoints: all 20 reports use
only standard axioms, with no warnings/errors. Five kernel specializations
cover zero scalar width, signed rank-deficient rectangular input at every
prefix, both empty orientations and a missing position. They exercise scope;
the universal theorems above establish the asymptotic claims. All 195 project
and adapter Lean sources pass the comment/string-aware prohibited-token scan;
`git diff --check` and the final full three-project readiness gate pass.
Evidence and failed attempts are in ignored `.research/smith-linear-2026-11-09/`.

**Next exact obstacle.** Control both forward maps at every addition prefix
through **alternating sweeps and diagonal stages** by one polynomial in the
original input length, or prove such a bound for a controlled-growth
replacement. The new local estimate charges current selected widths; it does
not prove those widths remain polynomial in the original input. Naively
iterating it can still compound the incoming width. The arbitrary-trace shear
obstruction is not a counterexample to the computed diagonalizer and remains
retired as a route to a global bound. Then reuse conditional inverse/output
and semantic addition-count theorems before proving actual binary arithmetic,
structural machines, total encoded runtime and optimizer composition.
`thm:max-polytime` remains Partial. Stop at this coherent local increment;
the coordinator handles Raksasa synchronization and keeps its old schedule paused.

### Computed-trace growth reduction (12 November 2026 UTC)

**Question and first unfinished obligation.** The existing target remains

```lean
∃ P : Polynomial ℕ, ∀ (A : Dense) (t : ℕ),
  let Q := run (initial A.toMatrix) ((decomposeTrace A).take t)
  (∀ i j, (Q.U i j).natAbs ≤ 2 ^ P.eval (SmithEncoding.encode A).length) ∧
  (∀ i j, (Q.V i j).natAbs ≤ 2 ^ P.eval (SmithEncoding.encode A).length)
```

It is still unproved. Input is the existing canonical row-major signed/framed
binary codec with unary dimension headers, of exact length
`s=m+n+2+sum_entries(2*size(abs(z))+2)`. Output remains five framed dense
matrices `U,Uinv,V,Vinv,S`; empty dimensions still pay for identity maps.
The bounded attempt asks whether this **computed** controller permits a
reduction to the widths of `S` alone. The arbitrary-trace shear obstruction
from 8 November prevents an unrestricted inference from `S` or its minors.
The new argument uses actual quotient selection and the checked semantic
addition count; it does not repeat that retired inference or iterate the
compounding local width recurrence as a polynomial proof.

**Checked increment.** `SmithComputedBounds.lean` proves
`decomposeTrace_coefficient_le`: if `b>0` and
`PrefixWidth (initial A.toMatrix) (decomposeTrace A) b`, every actual trace
multiplier has magnitude at most `2^b`. `PrefixWidth` bounds `S` at **every
addition prefix**, including unfinished swaps. The selected-column invariant
bounds one sweep's Euclidean quotients; the second sweep uses the actual
column/row midpoint. Concatenation transfers this argument through every
computed isolation and diagonal stage, with missing/empty guards unchanged.

The previous semantic count `N≤8s²b(b+1)` and the existing per-addition growth
theorem then give `decomposeTrace_prefix_bound`: all entries of all five
matrices at every prefix have magnitude at most `2^W`, where

```
W = computedWidth s b = s + 8s²b(b+1)².
```

`decompose_output_length_le` bounds the complete original output encoding by
`2*(5s+10+2s²*(2*(W+1)+2))+5`. Both integral inverse maps are explicitly
included; no rational inversion, rank or square premise is introduced.
`polynomial_growth_iff` proves that the target above is equivalent to
`∃ P : Polynomial ℕ, ∀ A, PrefixWidth ... (P.eval s+1)`. In the forward
direction its polynomial is `X+8X²(P+1)(P+2)²`; the reverse direction reuses
the cofactor/state bound `(X+2)(P+X+1)` and one extra bit. This is an
equivalence between two **unresolved existence claims**, not a witness for
either. It is specific to `decomposeTrace`; arbitrary valid traces still
admit the unbounded shear. This reduction is polynomial growth conditional
on `b`, with separate arithmetic correctness and semantic counts. It supplies
no arithmetic/structural machine, encoded runtime or optimizer composition.
`thm:max-polytime` remains Partial.

**Literature and reuse.** Read the latest saved
[6 November weekly review](2026-11-06-literature-review.md) before choosing work;
no newer review is present on fetched main `37756af`. Reused its primary-source
checks, with external access date **6 November 2026 UTC**: Ji
[arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2), v2 dated
**1 August 2026**, and author artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179).
Theorem 2.1/section 6.2 retain nonsingular-square hypotheses and exclude
structural costs; they do not establish this project's singular/rectangular
uniform-machine theorem. The review's
[Kannan–Bachem abstract](https://epubs.siam.org/doi/10.1137/0208040) is not a
bound for our controller; its full-text access limitation remains. These are
recorded human-source results/source inspection, without independent external
artifact replay. No fresh external access, new paper theorem, broad daily
search, or copied code is claimed. This step depends only on checked project
lemmas. Read-only inspection of pinned `lean-np-hardness` at
`21e6eb462b14c0b612895b4ff03add15eea54e70` confirmed `FinEncoding`,
`BinaryNatLists` framing and `BinaryArithmetic.binaryAdd_outputsInTime`:
the codec and true TM2 cost boundary are reused, with no duplicated generic
foundation, arithmetic machine or Complexitylib adapter.

**Environment and validation.** Used only the explicitly selected published
theorem-provers instance. Current runtime status was running/connected with
current observations and enforced policy; full shared startup and final gates
passed thesis, Littlewood and Scholz, including the repaired Scholz receipt.
Read `AGENTS.md` and shared saved `START.md`; sourced its environment. Verified
clean authorized origin, fetched live main `37756afa180b3d44fc799cdeca930ef17ac0e312`,
verified ancestry, preserved generated `work` and created tracking `main`.
No other production research process was present at startup. No other worker,
installation, pin change, preparation, receipt generation, environment
publication, schedule edit or user-machine access occurred.

Using `prepare.py`'s guarded runner, `env_for('thesis')`, absolute installed
Lean/Lake **4.35.0**, two threads and existing caches, these commands passed:
`lake build PhdThesisLean.SmithComputedBounds` (3,216 jobs), then
`lake build PhdThesisLean DiscreteMetricRegression` (9,333 jobs).
The new module has no warnings; builds replay 47/555 warnings in existing
sources. Its two kernel specializations cover both empty orientations with
nonempty identity maps. A separate Lean process checked types and `#print
axioms` for all ten new public declarations and nine prior correctness,
empty-case, count, shear and optimizer endpoints: 18 standard-only reports
and one axiom-free definition, no warnings/errors. All 1,423 full-build axiom
reports use only `propext`, `Classical.choice`, `Quot.sound` or subsets
(39 axiom-free). All 203 tracked/new project and adapter Lean sources pass
the nested-comment/string-aware prohibited-token scan; diff checks pass.
The optional eight-case evaluator was stopped after about two minutes without
returning a result. Its script/log is retained and no finite-output evidence
is accepted from it; the universal proofs and separate audits above passed.
Proof builds themselves needed no failed-script repair. Evidence is in ignored
`.research/smith-computed-2026-11-12/`.

**Next exact obstacle.** Prove a single polynomial transformed-prefix width
`b=P(s)+1` throughout alternating sweeps and all diagonal stages, or verify a
controlled-growth replacement. A final-state bound or arbitrary-trace validity
is insufficient. The new reduction then bounds all five matrices and complete
output; existing counts give semantic additions. Concrete uniform arithmetic,
control/traversal/serialization machines, total correctness on the codec and
final optimizer composition remain separate requirements. Stop at this audited
reduction. The parent coordinates any later Raksasa fast-forward.


### Exact-division phases (13 November 2026 UTC)

**First unfinished obligation and bounded question.** On fetched live main
`de8175cbf50ec2833f83fcf96e22b384d4476b74`, yesterday's five-matrix reduction
is already complete. The remaining exact growth target is still

```lean
∃ P : Polynomial ℕ, ∀ A : Dense,
  PrefixWidth (initial A.toMatrix) (decomposeTrace A)
    (P.eval (SmithEncoding.encode A).length + 1)
```

Input remains canonical signed/framed binary row-major entries with unary
dimension headers, of length `s=m+n+2+sum(2*size(abs(z))+2)`. Output remains
five framed dense matrices `U,Uinv,V,Vinv,S`, including the identity maps in
empty orientations. No representation or dependency pin changed. The bounded
attempt asks whether exact-division stretches can avoid paying a fresh width
factor for every cleared target. It does not assume the target prefix bound.

**Checked increment.** `SmithExactDivision.lean` uses the existing controller.
When its pivot `p=S[r,j]` divides the incoming selected column,
`sweepRows_entry_of_dvd` identifies every visited nonpivot row entry as
`S[i,l] - (S[i,j].tdiv p)*S[r,l]`; unvisited rows and the pivot row stay fixed.
Repeated targets contribute zero after their first visit. Multiplication by
`p` gives the exact incoming 2-by-2 minor (`sweepRows_target_numerator`),
without rational inversion or cancellation at zero. Prefix replay identifies
all five matrices with the same sweep on the visited targets, including zero
quotients. Thus transformed magnitude is at most `H+H²` for the entire sweep
and every prefix, independently of its number of targets.

`ExactArms Q k` adds divisibility of the incoming pivot row and zero entries
above the pivot column. After the column pass that column has no nonpivot
entries. The row pass therefore retains or zeros entries of `S`, and leaves
all nonpivot rows unchanged. `cross_target_numerator` gives the full pair's
same incoming-minor formula. `crossTrace_prefix_width_of_dvd` proves width
`2c+2` for every actual addition prefix from transformed width `c`.
`crossTrace_length_of_dvd` gives at most `m+n` semantic additions. Reusing
actual quotient bounds and the existing five-matrix step invariant gives
`crossTrace_input_prefix_bound`: all five magnitudes at every prefix are at
most `2^(2s²+4s)`. `crossDense_output_length_of_dvd` charges all signs,
dimensions, inverse maps and output frames, yielding
`16s⁴+32s³+16s²+10s+25` bits. Total runtime-indexed wrappers retain missing
positions and both empty orientations. Kernel specializations exercise a
negative nonunit pivot, repeated targets, zero and singular rectangles, empty
orientations and a missing position; these examples are scope checks, while
the universal proofs establish the bounds.

**Exact remaining obstacle.** This is a local invariant with finite incoming
divisibility premises, not an unconditional global bound. `ExactArms` is not
proved for every stage: nondivisible arms trigger Euclidean reductions that
change the pivot. Their interaction with the incoming-minor formula remains
uncontrolled, as do the inputs to later diagonal stages. Even repeated exact
local estimates `c ↦ 2c+2` alone can compound; no polynomial original-input
bound follows without an additional cross-stage invariant. The inference from arbitrary-trace
validity and the naive compounding-width route remain retired. Next, control
the pivot-changing phases and relate the minors across stages, or verify a
controlled-growth replacement. Uniform arithmetic/control/traversal and
serialization machines, total encoded runtime and optimizer composition remain
separate. `thm:max-polytime` stays Partial; no other research queue is reopened.

**Literature and reuse.** Consulted the latest saved
[6 November weekly human-literature review](2026-11-06-literature-review.md)
before choosing work; no newer review exists on the fetched main. Its source
access date is **6 November 2026 UTC**. Ji
[arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2), v2 dated
**1 August 2026**, and artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179)
retain nonsingular-square hypotheses and an arithmetic-leaf model excluding
structural costs. They do not supply this project's singular/rectangular
uniform-machine theorem. The review's
[Kannan–Bachem publisher abstract](https://epubs.siam.org/doi/10.1137/0208040)
is not a bound for this controller; full-text access remained unavailable in
that review. These are recorded human-source results and source inspection,
without independent external artifact replay. No fresh external-access claim,
broad daily search or newly imported paper theorem is made here. The new
proof depends only on project lemmas and pinned integer identities. Read-only
inspection of pinned `lean-np-hardness` `FinEncoding`, `BinaryNatLists` and
`BinaryArithmetic.binaryAdd_outputsInTime` confirmed reuse of the codec and
the separate true TM2 cost boundary. No generic foundations or adapter were
duplicated.

**Execution and verification.** Read `AGENTS.md` and saved shared `START.md`;
the full startup gate passed all three projects using the published runtime.
Origin was the authorized `solresol/phd-thesis-lean`; the generated `work`
branch was clean at `de8175c`, identical to fetched main. Preserved it, verified
ancestry and created tracking `main`. No overlapping research process was
present. Used only this selected cloud checkout and its pinned Lean/Lake
4.35.0, two threads, existing caches, `prepare.py`'s `env_for('thesis')` and
resource-guarded runner. No installation, preparation, pin/receipt change,
publication, schedule change, sibling edit or user-machine access occurred.
Initial scripts failed on conditional normalization, proof-binder reduction
and a missing list-length simplification; explicit rewrites repaired them.
Failed elaborations and their temporary error-recovery axiom reports are not
proof evidence. Final build/audit results are recorded in `AUTOMATION_LOG.md`;
command transcripts and independent audit sources are retained in ignored
`.research/smith-exact-2026-11-13/`. Stop after this audited increment; the
parent coordinates any Raksasa fast-forward and preserves its paused schedule.

### Minors across two exact positions (14 November 2026 UTC)

**Question, exact target and encoding.** On fetched main `45bed5d1b77deb292840d303fbe10bdd98a3be4c`,
the first unfinished growth obligation is still

```lean
∃ P : Polynomial ℕ, ∀ A : Dense,
  PrefixWidth (initial A.toMatrix) (decomposeTrace A)
    (P.eval (SmithEncoding.encode A).length + 1)
```

It is unproved. Input remains canonical signed/framed binary row-major entries
with unary dimension headers, of actual length
`s=m+n+2+sum_entries(2*size(abs(z))+2)`. Output remains five framed dense integer
matrices `U,Uinv,V,Vinv,S`, paying for identities even in empty orientations.
Neither representation, dependencies nor target changed. The bounded question
was whether consecutive exact pairs can use a common original minor instead of
composing the local width estimate `c ↦ 2c+2` twice. Two independent read-only
agent reviews identified the same determinant identity and premise obstruction.

**Checked increment.** `SmithExactMinors.lean` defines `twoCrossTrace Q k` as
`crossTrace Q k ++ crossTrace (cross Q k) (k+1)` and proves exact all-five replay.
Write `R=cross Q k`, `T=cross R (k+1)`, `p=Q.S[k,k]`, `q=R.S[k+1,k+1]`.
`two_cross_target_numerator` assumes `ExactArms Q k` and `ExactArms R (k+1)`.
For present first two positions, any `i>k+1` and any column `l`, it proves

```
p*q*T.S[i,l] = det Q.S[{k,k+1,i}, {k,k+1,l}].
```

With a repeated column this means the displayed 3-by-3 determinant, also zero
where appropriate. Four first-pair 2-by-2 identities and the second-pair
identity give the result by integer polynomial arithmetic. The zero-first-pivot
case uses its zero row; cancellation is used only after proving that pivot
nonzero. No nonzero determinant, square/rank premise, unit pivot, rational
inverse or assumed growth witness is required. `cross_eq_of_zero` proves that
an exact zero-pivot pair fixes **all five matrices**, handling both zero-pivot
branches of the size proof.

`crossTrace_prefix_height_of_endpoints` bounds every actual addition prefix
of an exact pair by a common bound for its endpoints. Column-prefix entries
are unchanged or equal to their complete-pair counterparts; after the column
is cleared, row-prefix entries are retained or zeroed. The determinant's six
cubic terms then give `two_cross_height` and `twoCrossTrace_prefix_height`:
for incoming height `H≥1`, all transformed-entry prefixes of both pairs have
magnitude at most `6H³`. With incoming width `c`,
`twoCrossTrace_prefix_width` yields **`3c+3`**, compared with `4c+6` from two
applications of the previous local bound. This is a common-input estimate
across two positions, rather than a global bound across arbitrarily many stages.

`twoCrossTrace_length` counts at most `2(m+n)` additions. Actual quotient
selection and the existing five-matrix step bounds imply
`twoCrossTrace_input_prefix_bound`: every entry of every matrix at every
prefix has magnitude at most **`2^(6s²+9s)`**. `two_cross_output_length`
charges all signs, dimensions, inverse maps and framing, bounding complete
output by **`48s⁴+72s³+16s²+10s+25`** bits. Runtime-indexed traces include
missing positions and both empty orientations. Kernel specializations include
a negative nonunit pivot in a rectangular matrix and singular zero-arm cases;
the universal proofs, not finite examples, establish these bounds.

**Substantive boundary and retired induction.** `exactArms_not_preserved`
proves a concrete obstruction: `A=[[2,2,2],[2,4,5],[2,5,2]]` has exact arms at
zero, but after that pair its trailing block is `[[2,3],[3,0]]`. The next
pivot `2` does not divide `3`. Thus exactness at one position cannot be used
as an induction premise for all later positions. The two-pair trace is not
the full `finishTrace`, and its premises are not proved for every diagonalizer
stage. Repeating even the new cubic bound alone still compounds. The next
step needs a minor invariant through pivot-changing Euclidean phases and an
arbitrary number of stages, or a checked controlled-growth replacement.
Uniform signed division/gcd, control/traversal/serialization machines, total
encoded runtime and final optimizer composition remain separate obligations.
`thm:max-polytime` stays **Partial**. Stop after this coherent increment.

**Human literature and reuse.** Before selecting work, read the latest weekly
[13 November checkpoint](2026-11-06-literature-review.md#13-november-2026-checkpoint),
appended to the 6 November file, with cutoff **13 November 23:43 UTC** and
source access date **13 November 2026 UTC**. Its recheck of Ji
[arXiv:2607.22524v2](https://arxiv.org/abs/2607.22524v2), v2 dated
**1 August 2026**, and author artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179)
retains nonsingular-square hypotheses and arithmetic-leaf costs excluding
structural work. Those hypotheses do not establish our singular/rectangular
uniform-machine target or this controller's global prefix invariant. The
[Kannan–Bachem publisher source](https://doi.org/10.1137/0208040) still had
only abstract/subscription access in that review; full text was not audited.

The review supersedes the older class-bridge assessment with Senellart's
[v1.4.1 release](https://github.com/PierreSenellart/descriptive-complexity/releases/tag/v1.4.1),
**12 November**, commit `18e9b92a2f4782ff5d2051935ca3adfb619030b8`; its paper
[2609.18261](https://arxiv.org/abs/2609.18261) remains v1, **16 September**.
The inspected source concerns invariant finite-relational problems with
capture hypotheses and a different binary codec, so it provides no Smith
construction or dense-codec simulation. These are the review's human-source
and formal-source records, without independent external artifact replay.
No fresh external access, broad daily search or new external theorem is claimed
here; this increment uses only checked local lemmas and pinned mathlib integer
and determinant APIs. Read-only inspection of pinned `lean-np-hardness`
`21e6eb462b14c0b612895b4ff03add15eea54e70` confirmed existing framing,
`FinEncoding`, binary arithmetic and actual TM2 composition APIs, with no
Smith implementation or signed binary division/gcd machine to reuse. No generic
foundation or Complexitylib adapter was duplicated.

**Execution and validation.** Read `AGENTS.md` and saved shared `START.md`.
The complete shared startup gate passed thesis, Littlewood and Scholz, using
the existing pinned runtime and artifacts. Verified clean generated `work`,
authorized origin and ancestry; preserved `work`, fetched and created tracking
`main` at `45bed5d`. The parent cleared task overlap; no other Lean research
process was present locally. Used only this explicitly selected theorem-provers
checkout, absolute Lean/Lake 4.35.0 from `installed_tools`, `env_for('thesis')`,
two threads and the resource-guarded runner. No installation, pin/receipt change,
configuration publication, schedule edit, sibling write or user-machine access.
Failed intermediate elaborations involved vector-notation normalization,
dimension guards in empty-case examples and integer-order coercions; explicit
rewrites repaired them. Failed-script axiom reports are excluded from evidence.
Commands, independent audit source and failed/successful build logs are retained
in ignored `.research/smith-exact-minors-2026-11-14/`. Final validation counts
are recorded in `AUTOMATION_LOG.md`. The parent coordinates Raksasa separately
following verified push, preserving unrelated work and its paused schedule.

### Selected minors through arbitrary exact stages (15 November 2026 UTC)

**First unfinished obligation, encoding and question.** Fetched live main
`95b95ad159c31d7b94882a9f15dbbb3dd250a914` was clean. The missing target is still

```lean
∃ P : Polynomial ℕ, ∀ A : Dense,
  PrefixWidth (initial A.toMatrix) (decomposeTrace A)
    (P.eval (SmithEncoding.encode A).length + 1)
```

No witness is supplied for this target. Input remains canonical signed/framed
binary row-major integers with unary dimension headers, of actual bit length
`s=m+n+2+sum_entries(2*size(abs(z))+2)`. Output remains the five framed dense
integer matrices `U,Uinv,V,Vinv,S`, including identities in empty orientations.
The bounded question was whether one original minor can control arbitrarily
many exact stages, rather than repeatedly applying the previous quadratic or
cubic bound. The unresolved invariant is the same bound through pivot-changing,
nondivisible Euclidean phases. No pins, target or representation changed.

**Checked mathematical increment.** `SmithExactStages.lean` introduces
`stages Q 0=Q`, `stages Q (k+1)=cross (stages Q k) k`, and `stagesTrace` using
those actual computed sweep pairs. `stagesTrace_run` replays all five matrices;
`stages_invariant` retains both integer inverse directions and `U*A*V=S`.
The explicit hypothesis is `∀ a<k, ExactArms (stages Q a) a`, separately at
every visited position. `cross_minor` preserves any selected square submatrix's
determinant when its rows and columns contain the pivot. The proof uses
mathlib's determinant row-addition identity and the existing exact reducer;
it introduces no rational inversion, new arithmetic primitive or external axiom.

The first design used all completed indices and would need nonzero completed
pivots to cancel their product. The zero-safe replacement instead uses
`stages_minor_of_nonzero`: a zero exact stage fixes **all five matrices**, so
its index need not appear in the selected minor. Select precisely the nonzero
completed pivots together with a trailing row and column. The restricted output
is diagonal; its determinant is the trailing entry times a product of nonzero
integers, and it is equal to the selected original minor. No nonzero determinant,
rank or square hypothesis is imposed. The usual determinant bound gives
`stages_trailing_height`, then `stages_height` also retains earlier diagonals.
Exact-pair endpoint interpolation yields

```
Every addition-prefix transformed height ≤ (k+1)! H^(k+1), for H≥1.
Every addition-prefix transformed width  ≤ (k+1)(c+k+1)+1.
```

These are common-original-input bounds over **any finite exact run**, not a
recurrence that compounds the local estimate. Zero stages, singular rectangles,
missing positions and both empty orientations are retained.
`stagesTrace_length` counts at most `k(m+n)` semantic additions. For actual
input length `s` and `k≤min m n`, the dimension headers give `k(m+n)≤s²`.
With `b=(s+1)(2s+1)+1`, actual quotient selection and the existing all-five
step invariant give `stagesTrace_input_prefix_bound` with exponent

```
D(s)=s+s²(b+1)=2s⁴+3s³+3s²+s.
```

`stages_output_length` pays for all five dense matrices, every sign, dimension
and frame: `16s⁶+24s⁵+24s⁴+8s³+16s²+10s+25` bits. `stages_valid` supplies the
weak integer decomposition contract when all `min m n` stages are exact.
Kernel specializations cover a singular 3-by-4 matrix with a zero first pivot,
a negative nonunit second pivot, both empty orientations, and a missing position.
These are scope checks; the universal proofs establish the bounds.

**Exact obstacle and superseded route.** The earlier two-stage counterexample
still has next pivot `2` not dividing `3`. The new proof does not infer exactness
from an earlier exact stage and does not identify `stagesTrace` with
`finishTrace`. Iterating local quadratic/cubic estimates is now superseded for
arbitrary exact runs. What fails outside this case is specific: a Euclidean
pivot update can add a target row into the pivot row when that target is outside
the selected minor, so the determinant-preservation step no longer applies.
Next, control these gcd mixtures and the dynamically selected minors, or verify
a controlled-growth replacement. The unconditional polynomial witness for
`decomposeTrace` remains open. Uniform signed division/gcd, control/traversal,
serialization machines, total correctness on the codec, encoded runtime and
final optimizer composition remain separate. `thm:max-polytime` stays **Partial**.
Stop after this audited mathematical increment; no other research queue is opened.

**Literature and dependency reuse.** Before choosing work, read the latest saved
[13 November weekly checkpoint](2026-11-06-literature-review.md#13-november-2026-checkpoint),
cutoff **13 November 2026 23:43 UTC**, source access date **13 November 2026 UTC**.
Ji [arXiv:2607.22524v2](https://arxiv.org/abs/2607.22524v2), v2 dated
**1 August 2026**, and the author artifact at
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179)
retain nonsingular-square input and arithmetic-leaf costs excluding structural
work in the review's Theorem 2.1/section 6.2 inspection. They do not establish
our singular/rectangular uniform-machine target or this controller's invariant.
The [Kannan–Bachem publisher source](https://doi.org/10.1137/0208040) remained
abstract/subscription access in that review; full text was not audited.
The newer Senellart [v1.4.1 release](https://github.com/PierreSenellart/descriptive-complexity/releases/tag/v1.4.1),
**12 November**, commit `18e9b92a2f4782ff5d2051935ca3adfb619030b8`, concerns
invariant finite-relational problems with capture hypotheses and another codec;
its [paper 2609.18261](https://arxiv.org/abs/2609.18261) remained v1,
**16 September**. It supplies no Smith construction or dense-codec simulation.
These are the saved review's human-source and inspected formal-source records,
not independent external replay or new results from computations. No fresh
external-access claim or broad daily search is made; this increment uses only
checked local lemmas and pinned mathlib determinant APIs. The saved review's
coverage and access limitations remain. No copied external code or theorem.

Read-only inspection of pinned `lean-np-hardness`
`21e6eb462b14c0b612895b4ff03add15eea54e70` confirmed existing `FinEncoding`,
`BinaryNatLists.frame`, `BinaryArithmetic.binaryAdd_outputsInTime`, and
`MachineComposition.compositionMachine_outputsInTime`. Reuse their codecs and
actual TM2 cost boundary. No signed binary division/gcd machine, generic
foundation or Complexitylib adapter is duplicated here.

**Execution and proof validation.** Read `AGENTS.md` and saved shared `START.md`.
Used only the explicitly selected published theorem-provers environment and
this authorized checkout. The startup and final gates passed thesis, Littlewood and Scholz
with exact pins, artifacts and dependency sources. Origin was verified as
`solresol/phd-thesis-lean`; fetched main agreed with clean generated `work`,
which was preserved while creating tracking `main`. No other research process
was present locally. Used `env_for('thesis')`, absolute installed Lean/Lake
**4.35.0**, two threads, existing caches and `prepare.py`'s resource-guarded runner.
No installation, receipt/pin change, publication, schedule edit, sibling write,
user-machine access or subagent delegation occurred.

Commands passed: targeted `lake build PhdThesisLean.SmithExactStages` (**3,219**
jobs), then `lake build PhdThesisLean DiscreteMetricRegression` (**9,344** jobs).
The new module has no warnings; the full build replays **555** existing warnings.
Independent Lean `#check`/`#print axioms` checked all **20** new public declarations
and ten previous correctness/empty/count/growth/optimizer endpoints: **30**
standard-only reports, including one axiom-free definition, no warnings/errors.
All **1,498** full-build axiom reports are standard-only, including **41**
axiom-free. All **214** tracked/new project and adapter Lean sources pass the
nested-comment/string-aware prohibited-token scan. All ten dependency HEADs
match the manifest with clean tracked sources; diff checks pass. Intermediate
failed elaborations concerned update/transpose normalization, dependent finite
indices and determinant bound coercions; explicit rewrites and the zero-safe
selected-minor design repaired them. Failed scripts are not proof evidence.
Commands, intermediate logs, independent audit source and verification script
are retained in ignored `.research/smith-exact-stages-2026-11-15/`.
The parent coordinates any Raksasa fast-forward separately, preserving unrelated
work and its paused old thesis schedule.

### Selected-minor transport through one Euclidean reducer (16 November 2026 UTC)

**Question and exact open theorem.** Started from fetched clean main
`e0479d3d8335b7b23094abecf86d2cc7869784dc`. The first unfinished global
obligation remains the left side of `SmithComputedBounds.polynomial_growth_iff`:

```lean
∃ P : Polynomial ℕ, ∀ A : Dense,
  PrefixWidth (initial A.toMatrix) (decomposeTrace A)
    (P.eval (SmithEncoding.encode A).length + 1)
```

No witness is constructed here. Input is still signed/framed binary row-major
integers with unary dimension headers, of actual length
`s=m+n+2+sum_entries(2*size(abs(z))+2)`. Output is the existing five framed dense
matrices `U,Uinv,V,Vinv,S`, paying for identity maps even in empty orientations.
The new result bounds local determinants, not a newly serialized output or a
machine's running time. The bounded question was how a selected minor changes
when a Euclidean pivot mixes in a row outside its selected rows.

**Checked increment.** `SmithPivotMinorTransport.rowMinor` replaces one selected
row in its original slot. If the remaining fixed rows avoid the mixed pair,
`rowMinor_rowAdd` proves that these determinants follow exactly the same
addition as the original entries. `gcdTrace_prefix_rowMinor` replays them as
virtual entries under the same computed trace, at every actual addition
prefix. `reduceRowsTrace_prefix_rowMinor` covers the divisibility-aware
controller, including its exact-division shortcut. The existing pair-support
predicate and theorem in `SmithPivotMinors` are exposed and reused; no duplicate
trace selector is introduced.

The quotient-height theorem from `SmithPivotLinearBounds` then applies to the
virtual entries. Incoming determinant magnitudes at most `2^d` and selected
entry magnitudes less than `2^c` give determinant magnitudes at most
**`2^(d+9c)`**, including temporary signed swaps. The extra width charge does
not depend on the minor's order. `reduceColsTrace_prefix_minor_pow_bound`
provides the rectangular column-operation statement by transpose. An all-zero
pair is covered; the scalar Euclidean theorem even permits `c=0`. The actual
reducer theorem uses `c>0` to charge its one-addition shortcut.

`rowMinor_entry_pow_bound` reindexes to and reuses the existing
`RationalWitnessBounds.det_natAbs_le_pow` rather than adding a determinant or
binary-arithmetic foundation. For minor order `q`, incoming entry exponent
`w` gives minor exponent at most `q(w+q)`. From original dense input length
`s`, `dense_selected_minor_prefix_bits` supplies **`2s²+9s+1` magnitude bits**
for every selected row minor containing the pivot row and omitting the other
mixed row, through every prefix of one actual reducer. Injectivity and the
paid dimension header supply `q≤rows≤s` internally. The variable-row version
also permits repeated indices. A universal-prefix specialization checks negative,
nonunit rectangular data; these scope checks supplement the universal proofs.

**Retired extension and remaining invariant.** `outside_mix_changes_minor`
proves an explicit obstruction on `[[2,1],[3,0],[0,1]]`. The selected minor on
rows 0 and 2 starts at `2`; the actual nondivisible reduction of entries `2,3`
changes it to `−1`. Thus the previous exact-stage equality cannot simply be
extended to a minor omitting the mixed-in row. Transport controls this case
locally, but its incoming minor bound is still local. A family of original-input
minor bounds must survive successive changes of the fixed rows and alternating
column mixtures, or a controlled-growth replacement must be proved. Repeatedly
charging `d+9c` while `c` is uncontrolled gives no fixed polynomial witness.
The earlier exact-stage theorem and its separate divisibility premises remain
valid. No premise propagation, unconditional `decomposeTrace` width, global
operation/output bound, uniform arithmetic/control/traversal/serialization
machine, total encoded runtime or optimizer composition follows.
`thm:max-polytime` stays **Partial**; the complete CSP queue remains closed.

**Human literature and reuse.** Before choosing work, read the latest
[13 November weekly checkpoint](2026-11-06-literature-review.md#13-november-2026-checkpoint)
on **16 November 2026 UTC**. The review's source access date is **13 November**,
cutoff **23:43 UTC**. Ji [arXiv:2607.22524v2](https://arxiv.org/abs/2607.22524v2),
v2 **1 August 2026**, and author artifact
[`3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179)
retain nonsingular-square hypotheses and arithmetic-leaf costs excluding
structural work. They do not prove our singular/rectangular encoded-machine
target or this controller's global invariant. The
[Kannan–Bachem publisher source](https://doi.org/10.1137/0208040) still had
only abstract/subscription access in that review; full text was not audited.

The review supersedes the older class-bridge assessment with Senellart's
[v1.4.1 release](https://github.com/PierreSenellart/descriptive-complexity/releases/tag/v1.4.1),
**12 November**, commit `18e9b92a2f4782ff5d2051935ca3adfb619030b8`; its paper
[2609.18261](https://arxiv.org/abs/2609.18261) remains v1, **16 September**.
The inspected interface concerns invariant finite-relational problems with
capture hypotheses and a different codec. It supplies no Smith constructor,
dense-codec simulation or minor invariant. These are recorded human-source
results and inspected formal source, without independent external replay.
No fresh external access, broad daily search, copied code or external theorem
is claimed in this run; the new step depends only on local checked lemmas and
pinned mathlib determinant identities. The saved review's access/coverage
limitations remain. Read-only inspection of pinned `lean-np-hardness`
`21e6eb462b14c0b612895b4ff03add15eea54e70` confirmed `FinEncoding`,
`BinaryNatLists.frame`, `BinaryArithmetic.binaryAdd_outputsInTime` and
`MachineComposition.compositionMachine_outputsInTime`. Their binary codecs and
actual TM2 runtime boundary remain separate from local determinant arithmetic.
No generic foundation, signed division/gcd machine or Complexitylib adapter
was duplicated or changed.

**Verification and stopping point.** Read AGENTS and saved shared START; the
full startup and final gates passed using the existing published runtime. Verified the
authorized origin, clean generated `work` and fetched ancestry, preserved
`work`, and created tracking `main` at the same commit. Used absolute installed
Lean/Lake **4.35.0**, `env_for('thesis')`, two threads, existing caches and the
resource-guarded runner. No installation, pin/receipt change, configuration
publication, sibling edit, schedule change, user-machine access or subagent.
Targeted module build passed (**3,215** jobs); both complete libraries passed
(**9,347** jobs). The new module is imported by the default library.
An independent `#check`/`#print axioms` audit checked all **17** new public
declarations, **two** reused declarations made public, and **ten** existing
correctness/empty/growth/optimizer endpoints: **29** standard-only reports,
including one axiom-free, no warnings. Full build: **1,523** standard-only
reports, including **42** axiom-free, and **551** existing warnings; none in
either changed module. All **217** project/adapter Lean sources pass the
nested-comment/string-aware prohibited-token scan. Reviewed pins and all ten
dependency HEADs/tracked sources remain clean and unchanged; diff checks pass.

Initial scripts needed explicit matrix-update normalization, a correct pinned
import, and typed power comparisons. A dense example's overly implicit proof
term exceeded the default heartbeat limit; applying the theorem structurally
and charging dimensions repaired it without changing limits. Failed scripts
and error-recovery reports are excluded from proof evidence. Successful build,
audit and validation logs, independent audit source and runner/verification
scripts are retained in ignored `.research/smith-pivot-minor-transport-2026-11-16/`.
Stop after this coherent audited local increment. The parent coordinates any
Raksasa fast-forward in a separate connected-computer task, preserving unrelated
work and its paused old thesis schedule.

### All-minor families through a complete sweep (17 November 2026 UTC)

**Question and exact open theorem.** Began from fetched clean main
`710341eaa6713c9ba444d18377443a50fede4c02`, preserving the completed Smith and
later regression work. The first unfinished global obligation is still

```lean
∃ P : Polynomial ℕ, ∀ A : Dense,
  PrefixWidth (initial A.toMatrix) (decomposeTrace A)
    (P.eval (SmithEncoding.encode A).length + 1)
```

No such witness is constructed. Input remains unary dimension headers and
signed/framed binary row-major integers, of actual length
`s=m+n+2+sum_entries(2*size(abs(z))+2)`. Output remains the five framed dense
matrices `U,Uinv,V,Vinv,S`, including all identity entries for empty shapes.
The unresolved invariant must bound growth from this original input through
alternating pivot-changing sweeps and all diagonal stages. The bounded question
here was whether changing the fixed rows between reducers could be handled
by closing a family of minors through one entire sweep.

**Checked increment.** `SmithMinorFamily.MinorBound A q H` bounds every
order-`q` determinant selected from `A`. Repeated selections are included (zero
determinant), as is order zero (determinant one). `MinorBound.rowMinor` shows
that replacing one selected row stays in this family. A pair reduction has
three cases: neither mixed row is selected, both are selected, or exactly one
is selected. The first two preserve the determinant; the last uses the checked
variable-row transport. The existing `SmithExactStages.rowAdd_minor` is exposed
and reused instead of duplicating its determinant argument. The common family
therefore survives every actual reducer prefix with exponent `d+9c`, including
the exact-division shortcut and unfinished signed swaps.

`sweepRowsTrace_prefix_minorBound` follows successive **updated** controller
states and proves exponent `d+9*length(rows)*c`. The selected-column invariant
keeps the same `c` through all targets; the charge is independent of minor
order. Repeated targets and occurrences of the pivot itself are permitted.
`columnTrace_prefix_minorBound` supplies the total wrapper; transposition and
exact trace replay give `rowTrace_prefix_minorBound` for the mapped column
operations actually used by a row sweep. No nonzero, rank, square or exact-arm
premise is imposed.

The original determinant estimate is charged once. For genuine minors,
`q≤m≤s` (or `q≤n≤s` by transpose) comes from injectivity and the paid dimension
header. Consequently `dense_columnTrace_prefix_minor_bits` and
`dense_rowTrace_prefix_minor_bits` bound **every minor at every addition prefix
of either sweep started from the original input by `11s²+1` magnitude bits**.
Missing positions and both empty orientations are included. The family is a
proof predicate, not a proposed algorithm that enumerates or serializes minors.
These are integer determinant size bounds, not machine costs or a new bound
on the complete decomposition output.

**Obstacle and retired extension.** This closes reselection across successive
pivot mixtures **within one sweep**, extending the prior one-reducer result.
It does not control the selected row/column width entering the next alternating
sweep, or its accumulation through isolation and later stages. Reapplying
`d+9*length(rows)*c` with a growing `c` gives no fixed polynomial in original
`s`; no claim that the actual execution attains that pessimistic recurrence
is made. A further amortized invariant or a controlled-growth algorithm is
still needed. Unchanged-minor propagation remains retired by the prior checked
counterexample. Local family closure alone cannot replace that global argument.
All five unimodularity/correctness statements, the weak rectangular contract
and its empty cases remain unchanged. Global coefficients, operation count,
complete output bounds, uniform arithmetic/control/serialization machines,
actual binary runtime and final optimizer composition remain separate open
claims. `thm:max-polytime` remains **Partial**; the completed CSP queue is closed.

**Human sources and dependency reuse.** Before selecting work, read the latest
[13 November weekly checkpoint](2026-11-06-literature-review.md#13-november-2026-checkpoint)
on **17 November 2026 UTC**. Its primary-source access date is **13 November**,
cutoff **23:43 UTC**; no fresh source access or broad daily search is claimed.
Its actual-hypothesis comparison for Ji,
[arXiv:2607.22524v2](https://arxiv.org/abs/2607.22524v2), **1 August 2026**, and
[artifact `3f80f9524d88a124a49330eb36a2acb5ed41e179`](https://github.com/JJYYY-JJY/lean-normal-forms/tree/3f80f9524d88a124a49330eb36a2acb5ed41e179),
is retained: nonsingular square input and arithmetic-leaf cost excluding
structural operations do not establish this singular/rectangular encoded-machine
target. The [Kannan–Bachem source](https://doi.org/10.1137/0208040) was still
abstract/subscription-only in that review; no full-text audit is asserted.
These are recorded human-source results and inspected formal source, without
independent external replay. The review's newer
[Senellart v1.4.1](https://github.com/PierreSenellart/descriptive-complexity/releases/tag/v1.4.1),
**12 November**, commit `18e9b92a2f4782ff5d2051935ca3adfb619030b8`, supersedes
the older class-interface assessment but requires finite relational problems,
capture hypotheses and a different codec. It supplies no Smith growth invariant.
The paper [2609.18261](https://arxiv.org/abs/2609.18261) remains v1,
**16 September**, in that review. Its access/coverage limitations remain.

The new proof uses local checked lemmas and the pinned mathlib determinant
API, without a new external mathematical dependency. Read-only inspection of
`lean-np-hardness` at `21e6eb462b14c0b612895b4ff03add15eea54e70` reconfirmed
`FinEncoding`, `BinaryNatLists.frame`, `BinaryArithmetic.binaryAdd_outputsInTime`
and `MachineComposition.compositionMachine_outputsInTime`. Their exact binary
codecs and actual TM2 runtime theorems remain separate from minor arithmetic.
No generic foundation, signed division/gcd machine or isolated adapter is
reimplemented. No dependencies, setup sources, pins, receipts, schedules,
sibling repositories or user machines are changed.

**Validation and stopping point.** Shared startup passed on the selected
published theorem-provers environment. Verified the authorized origin and clean
ancestry, preserved generated `work`, and created tracking `main` at the same
commit. Used absolute installed Lean/Lake **4.35.0**, `env_for('thesis')`, two
threads, existing caches and the guarded runner. Targeted build passed
(**3,223** jobs); both complete libraries passed (**9,351** jobs). The new module
is included in the default library. Independent `#check`/`#print axioms` audit
covers all **11** new public declarations, **one** existing lemma made public,
and **ten** previous correctness/empty/count/growth/optimizer endpoints:
**22** standard-only reports, no warnings. Full build: **1,508** standard-only
axiom sets, **42** axiom-free reports and **555** existing warnings; neither
changed proof module has warnings. All **221** project/adapter Lean sources
pass the nested-comment/string-aware prohibited-token scan. All ten dependency
HEADs/tracked sources and reviewed pins remain unchanged and clean.

Six independent scope specializations check signed/nonunit rectangular data,
repeated targets, both empty orientations, order-zero determinant one and
repeated-row determinant zero. These are checked consequences of universal
proofs, not executions of a uniform Smith machine. Initial elaboration failures
involved explicit update unfolding, multiplication normalization, mapped-trace
rewriting/formatting and dependent empty dimensions; explicit local rewrites
and supplied dimensions repaired them without changed proof limits. Failed
scripts and error-recovery axiom output are excluded from evidence.

Successful build, audit, source/dependency verification and scope logs, along
with their independent Lean sources and guarded runner, are retained in ignored
`.research/smith-minor-family-2026-11-17/`. Stop after this coherent audited
increment. Next: an original-input amortized bound across alternating sweeps
and diagonal stages, or a verified controlled-growth replacement. The parent
coordinates any Raksasa fast-forward separately.
The final shared gate again passed all three exact-pin/artifact/import checks.

### All-minor families across a complete pair (18 November 2026 UTC)

**First unfinished obligation and bounded question.** Started from clean live
main `25f48d548c3e7e290f41f03947e735e781c31a8d`, which contains Smith increment
`3d2a2f3e66ac07151775b3e65bf18100ae7c8378` and the later regression parsers.
The unresolved target remains a single fixed polynomial `P : Polynomial ℕ`
with `PrefixWidth (initial A.toMatrix) (decomposeTrace A)
(P.eval (SmithEncoding.encode A).length + 1)` for every dense input. No such
witness is constructed here. This run asks whether the incoming width of the
second direction can be established from the first direction's minor family,
closing one actual column/row pair without assuming a common prefix width.

The original input remains unary dimension headers and canonical signed/framed
binary entries, of actual length
`s=m+n+2+sum_entries(2*size(abs(z))+2)`. Output remains all five framed dense
matrices `U,Uinv,V,Vinv,S`. Dimension and empty-identity costs are unchanged.

**Checked invariant.** `SmithCrossMinorFamily.lean` imports the existing
minor-family development without changing the controller or its foundations.
`minorBound_one_iff` identifies order-one minors with entries, even for an
empty dimension. Given a strict incoming entry width `c>0`, the first sweep's
order-one family proves strict midpoint width `c+9mc+1`. The extra bit converts
`≤2^(c+9mc)` to a strict power-of-two bound; the second sweep uses this actual
updated midpoint, rather than incorrectly reusing `c`.

For incoming order-`q` family exponent `d`, the universal theorem is

```lean
crossTrace_prefix_minorBound (Q : State m n) (k d c t : ℕ) (hc : 0 < c)
  (hS : ∀ i j, (Q.S i j).natAbs < 2 ^ c)
  (hM : MinorBound Q.S q (2 ^ d)) :
  MinorBound (run Q ((crossTrace Q k).take t)).S q
    (2 ^ (d + m * (9 * c) + n * (9 * (c + m * (9 * c) + 1))))
```

It splits prefixes at the actual first-trace length, then reuses the existing
mapped row trace and exact five-matrix replay. The exponent charge is
independent of minor order. There is no nonzero-pivot, exact-arm, square,
nonsingularity or rank premise. Missing positions, unfinished signed swaps,
repeated selections and order zero retain their existing meanings.

`dense_crossTrace_prefix_minor_bits` pays for the incoming determinant once,
using exponent `q(s+q)`. Injectivity gives `q≤m≤s`; repeated rows instead give
zero determinant. The two paid dimensions give the checked common budget

```
q(s+q)+9ms+9n(s+9ms+1) ≤ 81s³+20s²+9s.
```

Thus every minor at every actual addition prefix has at most
**`81s³+20s²+9s+1` magnitude bits**. The order-one specialization
`dense_crossTrace_prefixWidth` supplies a common transformed-entry prefix
width of that value for **one pair**. All integral equivalence/inverse theorems
are unchanged; no algorithm enumerating all minors is claimed.

**Rejected extension and exact remaining obstacle.** A kernel-checked example,
`cross_entries_can_grow`, starts from `[[2,1],[1,7]]`; all incoming entries have
magnitude at most 7. Its computed pair has pivot 1 and trailing entry 13
(the independent packed-output check gives `diag(1,13)`). The pivot shrinks
`2→1` while the entry budget grows. Reusing an unchanged incoming entry width
because of pivot descent is therefore invalid.

With order-one incoming exponent `c`, direct iteration of the new estimate
only gives the majorant recurrence
`c'=(1+9m)(1+9n)c+9n+1`. Iterating this estimate over a variable number of pairs
compounds the width exponentially in that number. This is a limitation of the
bound, **not** a demonstrated superpolynomial lower bound on the algorithm.
No original-input amortization across pivot-changing pairs or diagonal stages
has been proved. The earlier exact-stage bounds retain their separate exactness
premises. Uniform binary gcd/division, control/copying/serialization costs,
complete output bounds for the full algorithm and optimizer composition remain
open; `thm:max-polytime` is **Partial**.

**Literature and reuse.** Read the latest
[13 November human-literature checkpoint](2026-11-06-literature-review.md#13-november-2026-checkpoint),
with its source versions/access dates and bounded search coverage. Ji's
[2607.22524v2](https://arxiv.org/abs/2607.22524v2) remains limited in that review
to nonsingular square inputs and arithmetic-leaf costs; it supplies no verified
rectangular prefix invariant here. The Senellart v1.4.1 binary-language bridge
is also not a Smith function or a conversion from this codec. No fresh search,
external access, artifact replay or absence-of-other-progress claim is made.
Read-only inspection of pinned `lean-np-hardness`
`21e6eb462b14c0b612895b4ff03add15eea54e70` reconfirmed `FinEncoding`,
`BinaryNatLists.frame`, `BinaryArithmetic.binaryAdd_outputsInTime` and
`MachineComposition.compositionMachine_outputsInTime`. Their actual machine
costs do not supply a matrix-controller or signed binary gcd machine. No generic
foundation, adapter, dependency, pin or user-machine change was made.

**Validation.** Read `AGENTS.md` and the published `START.md`; shared startup
passed all three projects' exact-pin/dependency/readiness/import checks before
Lean work. Used absolute installed Lean/Lake **4.35.0**, `env_for('thesis')`,
`LEAN_NUM_THREADS=2`, existing caches and the unchanged guarded runner (2 GiB
reserve, 12 GiB process-group RSS, 30-minute command timeout). No installation
or environment repair was needed. Target module build passed (**3,224** jobs);
both complete libraries passed (**9,354** jobs). Independent `#check`/`#print
axioms` audit of all **six** new public declarations and **nine** existing
correctness/empty/growth/optimizer endpoints gives **15** standard-only reports,
with no warnings. Full build reports **1,518** standard-only axiom sets,
**42** axiom-free reports and **551** existing warnings; the new module has none.
All **224** project/adapter Lean sources pass the nested-comment/string-aware
prohibited-token scan. All ten dependency HEADs/tracked sources and all reviewed
configuration hashes remain clean and unchanged.

Eight independent scope specializations pass: the actual growing pair,
nonunit signed rectangular minors at every prefix, all-five integral identities,
order-zero determinant one, repeated-row determinant zero, both empty
orientations and a missing diagonal position. Initial scope elaboration needed
explicit finite-list/recursive-controller unfolding and a correctly typed
column selection; these diagnostics are excluded from the successful evidence.
No proof/resource limit was raised.

Successful sources, commands and logs are retained in ignored
`.research/smith-cross-minors-2026-11-18/`: `guarded.py`, `target-build.log`,
`full-build.log`, `Audit.lean`, `axiom-audit.log`, `Scope.lean`, `scope.log`,
`validate_sources.py` and `source-dependency-audit.log`. The final shared gate
is rerun in `final-preflight.log`. Stop at this coherent local increment.
Next: obtain an amortized original-input invariant across repeated pairs/stages,
or verify a controlled-growth replacement, before claiming a polynomial Smith
algorithm. The parent coordinates Raksasa synchronization separately.

### Fixed pivot loss on a reachable second pair (19 November 2026 UTC)

Starting from live main `23a9952e3d8ede8f515bd47c28afa4b846ca9c48`,
the first open growth obligation is still to exhibit one fixed
`P : Polynomial ℕ` such that every dense input A satisfies
`PrefixWidth (initial A.toMatrix) (decomposeTrace A)
(P.eval (SmithEncoding.encode A).length + 1)`. The codec charges unary row and
column dimensions and framed signed binary magnitudes. Its input length is
`s=m+n+2+Σ(2*size(abs(z))+2)`; the decomposition output contains all five
framed dense matrices. We tested whether, within a stage, an additive width
allowance depending only on dimensions and the change in pivot could pay for
the next pair. A bounded ratio of magnitudes would be necessary.

For integer z≥1 start from rows (4,2,0), (0,1,z), (0,2z,0). The first
pair produces rows (2,0,0), (1,2,z), (2z,4z,0). Its largest entry is 4z
and the 1 below its pivot requires another pair. In the next column clearing,
the reducer promotes the row starting with 1, then subtracts 2z copies of
that row from the last row. The bottom-right entry becomes −2z². It survives
the following row clearing, and the pivot finishes at 1. Take z=2K+1 for any
natural K to exceed K times every incoming magnitude. In particular K=2^b
defeats every constant b-bit allowance for this fixed dimension and pivot
drop (allowing one extra bit for rounding gives the same conclusion).

The Lean theorem `SmithRepeatedPairGrowth.second_pair_unbounded_amplification`
quantifies over K and evaluates the existing integral controller symbolically,
carrying the first pair's actual state into the second. It neither changes the
algorithm nor narrows its rectangular and empty-input correctness statements.
This obstruction is compatible with polynomial bit complexity: doubling the
bit width once is affordable. Next investigate paying for the large entry from
the incoming higher-order minors: −2z² is already the determinant of the
original submatrix with rows 1,2 and columns 1,2 (zero-based). An invariant
must still account for mixtures of minors at later stages and trace prefixes.

Consulted the latest weekly review in this checkout, the
[13 November checkpoint](2026-11-06-literature-review.md#13-november-2026-checkpoint),
on 19 November. Its 13 November source checks classify
[Ji v2](https://arxiv.org/abs/2607.22524v2) as a nonsingular square result
charging arithmetic leaves, and the
[Senellart v1.4.1 bridge](https://github.com/PierreSenellart/descriptive-complexity/releases/tag/v1.4.1)
as class-level machinery. Neither supplies the rectangular encoded function
or the prefix invariant. The counterexample uses only the checked project
controller. No external computation or fresh literature search is required.
Read-only inspection of the pinned dependency's
`MachineComposition.compositionMachine_outputsInTime` confirms that
composition requires time-bounded component machines. The Smith machine,
full output/runtime bounds and optimizer composition remain open.

### Original minor heights at a pair boundary (20 November 2026 UTC)

The first open bound asks for one fixed polynomial `P : Polynomial ℕ` such
that every dense A satisfies `PrefixWidth (initial A.toMatrix) (decomposeTrace A)
(P.eval (SmithEncoding.encode A).length + 1)`. The input length is
`m+n+2+Σ(2*size(abs(z))+2)` with unary dimensions and framed signed binary
entries. Serialization must pay for U, Uinv, V, Vinv and S, including identity
outputs in empty dimensions.

Can the largest absolute original minor bound each transformed entry at each
completed pair? A small exhaustive search suggested testing the first pair on
rows (2,5,5), (0,5,5). The input entries are at most 5. In increasing column
order the two-row determinants are 10, 10 and 0. Order zero gives 1, and
every order above two repeats a row. Lean quantifies over all orders and all
row and column selectors, including repetitions. Running the existing integer
controller on this matrix gives magnitude 20 at row 1, column 2 (zero-based)
after the first complete pair. The Euclidean exchange produces pivot column
(−1,−5); clearing the last top entry adds five copies of this column, taking
the bottom entry from 5 to −20. The theorem
`SmithOriginalMinorObstruction.pair_boundary_exceeds_all_original_minors`
checks the all-orders bound and the boundary computation together.

Retire the proposed maximum-minor bound with coefficient one. This example
has fixed dimensions and fixed entries. A larger factor, a polynomial width
bound or a bound that accounts for coefficients in combinations of minors all
remain possible. Next seek an original-input budget for these coefficients
through successive pairs, later diagonal stages and injections. Correctness
of the integer decomposition, local arithmetic bounds, the global bit bound
and the polynomial uniform-machine implementation are distinct obligations.

Consulted the checkout's [13 November review](2026-11-06-literature-review.md#13-november-2026-checkpoint)
on 20 November. Its source check on 13 November records Ji's nonsingular square
hypothesis and arithmetic-leaf cost model. The theorem does not yield this
rectangular controller's coefficient or binary-machine bound. The source of the
counterexample here is the checked controller. [Ji, arXiv:2607.22524v2](https://arxiv.org/abs/2607.22524v2).
The pinned dependency already implements binary framing in
`LeanNPHardness/FramingMachine.lean`. This increment uses existing matrix
and trace definitions.

### An additive target across all sweep pairs and stages (22 November 2026 UTC)

The first open growth theorem asks for a single natural-coefficient polynomial
`P` bounding `PrefixWidth (initial A.toMatrix) (decomposeTrace A) (P.eval s + 1)`
for every dense integer matrix. Here `s = (SmithEncoding.encode A).length`
is the two unary dimensions with terminators plus the framed signed binary
entries, or `m+n+2+Σ(2*size(abs(z))+2)`. The previous pair-boundary examples
motivate charging the multipliers used to combine entries.

For a trace segment define its budget as the sum of `1 + size(abs(c))` over
its actual row and column additions. The unit charge includes zero multipliers.
`SmithMultiplierBudget.budget_append` lets consecutive phases add their
budgets. `run_budget_bound` gives magnitude at most `2^(a+budget ops)` in all
five matrices if they start bounded by `2^a`. Induction uses the actual
multiplier of each step, including the opposite-signed inverse update.

`polynomial_budget_iff` shows that polynomially bounding this *total* budget
in `s` is equivalent to the first open theorem. In one direction, each prefix
costs at most the full trace and the initial state costs at most `s` bits in
the exponent. Conversely, a common positive transformed width `b` bounds the
operation count by `8*s²*b*(b+1)` and each charge by `b+2` for this controller.
The two estimates include both empty orientations. No summation charges
index access, scanning, arithmetic evaluation, or serialization. Total
correctness of the existing integral diagonalizer is separate from this growth
equivalence and from a uniform machine implementing it.

Next seek a potential on the active block whose decrease pays the sum of
actual quotient widths through isolation, with a bounded transfer to the next
diagonal stage. A fixed polynomial bounding those payments is still required.

Used the supplied 21 November Sydney review findings alongside the checkout's
13 November checkpoint. On 22 November verified Ji v2's Theorem 2.1 and
execution-aligned trace formulation. In §7.4 the recursive call on the lower
block retains the same work width because the current determinant bounds
both the stabilized entries and the lower-block determinant. This is the
transfer lemma that an additive recurrence needs there. Its nonsingular square algorithm and
arithmetic cost model do not supply the required budget or machine for this
controller. [Ji, arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2).
Read-only inspection of the pinned `MachineCompositionRuntime.lean` confirms
that composition takes time-bounded component runs as premises.

### Charging a sweep to its incoming column (24 November 2026 Sydney)

The open theorem is `∃ P : Polynomial ℕ, ∀ A : Dense, budget (decomposeTrace A) ≤ P.eval (SmithEncoding.encode A).length`.
The encoded input length is the two terminated unary dimensions plus the framed
signed binary entries. The earlier equivalence transfers a polynomial budget
to prefix growth and then to the encoded output bound for all five matrices.

Write w(x) for the binary length of |x|. When b is nonzero,
w(trunc(a/b)) + w(b) ≤ max(w(a), w(b)) + 1. Multiplying the
lower powers of two for a nonzero quotient and divisor proves this inequality.
The next Euclidean pair has maximum width w(b). Telescoping pays the quotient
widths, retaining w(gcd(a,b)) at the end. The three unit additions in each
signed swap and the quotient addition's unit charge cost seven more per round.
The existing operation-count theorem then gives a bound in the two incoming
widths alone. The divisible branch uses its actual one-addition trace.

Across a sweep the output pivot of one reduction is the next reduction's input
pivot. Every other listed target retains its incoming entry or was cleared
on a previous visit. Thus the multiplier budget plus final pivot width is at
most the initial pivot width plus the sum of 17w(target)+1 over listed
nonpivot rows. This applies also to zero entries, repeated visits and the empty
list. Indexing needs an existing pivot row and column. The unmodified total
controller handles missing dimensions. No hypothesis on determinants or
ranks enters the proof. The integer operations and inverse maps are unchanged.

The proof controls one selected column. Its perpendicular arm can change during
this sweep. To extend the bound, control the total incoming widths of those
successive arms and the transfer to the next active block in original bits.
Scanning, integer arithmetic, serialization and a uniform machine for the
whole algorithm remain separate obligations.

Consulted the 22 November plan record of the 21 November Sydney human review
on 24 November Sydney. The standalone checkpoint in this checkout ends on
13 November. The recorded 22 November verification of Ji v2 concerns
nonsingular square input and arithmetic costs. This proof uses the local
controller only. [Ji, arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2).

### Total width at the first turn (25 November 2026 Sydney)

For the open existential polynomial in `polynomial_budget_iff`, the argument is
the length L of the original two dimension headers and signed, framed binary
fields. At a fixed input column j, row i selects position i·cols+j. This is
injective even when several entries have equal values. The filtered active-row
list visits each position at most once. Its total target charge is at most
17 times the length of the entire encoding. The pivot adds at most L. Thus
`initial_column_budget` bounds the first column trace budget by 18L for any
stage index applied to the initial state, including an absent pivot.

Applying the existing bound on all five state matrices puts the transformed
entries below or equal to 2^(19L). The endpoint can need 19L+1 magnitude bits.
For any existing row, `initial_turn_width` sums that bound over exactly the
targets the transposed column controller will visit. There are at most cols ≤ L
targets, so their total width is at most L(19L+1). Zero-column inputs have an
empty sum. A zero-row input has no row to query and its column trace is empty.

At a later turn the row-major positions being charged contain transformed
integers. Injectivity still holds, but the sum of their field lengths no longer
comes from disjoint fields of the original encoding. Applying the first-turn
estimate repeatedly would charge the increased widths again. Seek an amortized
bound on the successive exposed arms within one isolation before attempting
transfer to the next diagonal stage. Machine scanning, arithmetic and output
serialization have separate costs.

Consulted the supplied 21 November Sydney human review and its 22 November
source check in this plan on 25 November Sydney. The review reported no new
result for the exact target. Ji v2 uses nonsingular square inputs and a
different controller and cost model. This increment uses the existing
rectangular integer controller and the pinned binary-length bridge. The source
access date for Ji remains 22 November Sydney. [Ji v2](https://arxiv.org/html/2607.22524v2).

### Pivot credit over one isolation (25 November 2026 UTC)

Let w be binary magnitude length. For each column sweep, charge 17w(x)+1
for each nonpivot target x in its incoming state. For its perpendicular sweep,
use the row of the actual midpoint. Sum these charges over the computed
number of passes to obtain E. For every existing pivot, including an initially
zero pivot, `isolate_budget_credit` proves

    budget(isolateTrace) + w(final pivot) ≤ w(initial pivot) + E.

Transposition preserves each multiplier. Adding the two sweep inequalities
cancels the midpoint width, and induction cancels every intermediate pivot
between passes. The existing missing-dimension theorem gives an empty trace.
This is a sufficient reduction to a sum over transformed targets. It supplies
no independent upper bound on E. Seek an original-input potential that pays
for target exposure after pivot-changing transformations. Stage transfer and
a uniform machine for the five encoded output matrices remain open.

Consulted the 21 November Sydney human review recorded above. Its 22 November
source check of Ji v2 concerns a nonsingular square algorithm and arithmetic
costs. This argument uses the rectangular controller's checked sweep theorem.
[Ji v2](https://arxiv.org/html/2607.22524v2)

### A quadratic lower bound at the first turn (27 November 2026 Sydney)

Question: can a linear allowance in the original encoded bits pay for all
transformed target widths in one isolation? The local target is a fixed
polynomial P such that, for every dense A and valid k, the quantity
`exposedCharge (initial A.toMatrix) k hr hc (isolationPasses (initial A.toMatrix) k)`
is at most P evaluated at the length of `SmithEncoding.encode A`. Later
stages also need a transfer invariant. The global target is a fixed polynomial
bounding the multiplier budget of `decomposeTrace A` in that same length.

Take two rows and n+1 columns. The first column is (2K+1,2) and each
remaining column is (0,1). For positive K the pivot cannot divide 2.
The first signed Euclidean step uses quotient K and maps each (0,1)
to (1,K). The next step promotes K to the pivot row. With K=2^n,
the perpendicular sweep thus reads n copies of an (n+1)-bit target.
The input costs exactly 9n+17 bits: n+5 dimension/header bits,
2n+6 for the leading odd entry, 6 for the entry 2, and 6n for the
n pairs of zero and one. These counts include signed field framing.

`SmithExposureLower.no_linear_turn_bound` proves that the exposed magnitude
width exceeds any fixed multiple of input length. This makes the existing
quadratic first-turn upper bound sharp in order. It also rules out paying
for every transformed exposure with a bounded number of copies of each
original bit. A polynomial allowance for repeated uses of a quotient is
still possible. Next seek a bound on the number and widths of such repeated
uses across successive pivot changes. This example has only two rows and
does not establish any superpolynomial growth, later-stage bound or machine
time. The controller and its inverse matrices are unchanged.

Literature consulted: the repository's record above of the 21 November
Sydney human review and its targeted 22 November source verification.
Ji v2 proves results for a nonsingular square controller in an arithmetic
model. Those hypotheses omit this rectangular family and its binary wire
cost. The lower bound is derived from the project's own controller.
[Ji, arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2).

### Exact multiplier cost of the first turn (27 November 2026 UTC)

The first open obligation is a fixed polynomial P bounding
`exposedCharge (initial A.toMatrix) k hr hc (isolationPasses (initial A.toMatrix) k)`
by `P.eval (SmithEncoding.encode A).length` for every dense A and valid k.
The encoding counts both dimension headers and all framed signed binary
entries. A bound transferable to subsequent diagonal stages is also needed.

For the two-row family above, the signed quotients K and -2 generate two
four-addition Euclidean steps. Each step with quotient q costs
size(|q|)+7. With K=2^n the column therefore costs n+17. Its final pivot
is -1. Induction on the remaining distinct targets shows that an exact
division touches only the current target row (column after transposition).
Consequently all n divisions use the incoming K and each emits one addition
with multiplier +K. The perpendicular budget is n(n+2), and the first cross
costs n²+3n+17 on 9n+17 input bits, including n=0. This proves a quadratic
charge for the actual emitted multipliers. The formula does not charge
machine steps or the full encoded output.

For subsequent work, use the exact quotient sum on divisible arms; the
unresolved case is the total cost of copies across successive pivot changes
and the transfer to later stages. The 21 November Sydney review recorded
above and its source check on 22 November concern a nonsingular square
algorithm with arithmetic costs. This rectangular trace calculation uses
the project's own definitions. [Ji v2](https://arxiv.org/html/2607.22524v2)

### Two-row transfer at the first pivot (29 November 2026 UTC)

The open isolation estimate asks for a fixed P in ℕ[X] bounding
`exposedCharge (initial A.toMatrix) k hr hc (isolationPasses (initial A.toMatrix) k)`
by `P.eval (SmithEncoding.encode A).length` for every dense A and valid k.
L counts the dimension headers and all framed signed binary entries. The
missing invariant must pay for repeated transformed targets in those original
bits and carry across successive pivots.

For any two-row state Q with at least one column let B be the first column
midpoint and p = B[0,0]. For every column j, Lean proves
p B[1,j] = Q.S[0,0] Q.S[1,j] − Q.S[0,j] Q.S[1,0].
The full row selection contains both rows of every emitted addition, so
`run_minor_closed` applies even in the Euclidean branch. Expanding the
determinant uses B[1,0] = 0. When p divides every B[0,j], the existing
exact sweep entry formula leaves B[1,j] unchanged because B[1,0] = 0.
The second identity therefore holds at the cross endpoint. The zero-pivot
identity uses no cancellation. A zero-column matrix has no pivot to query.
The earlier nondivisible counterexample still excludes unrestricted transfer.

Commands: runtime check.py, guarded lake build PhdThesisLean.SmithMinorFamily,
guarded lake build, git diff --check, and a prohibited-token scan. The module
audits twoRow_column_numerator and twoRow_cross_numerator with #print axioms.
The next restricted estimate would sum original determinant widths for the
one-row trailing block using the sweep credit. Neither the general multiplier
budget, binary lengths of all five output matrices nor a uniform machine
runtime follows from the identities. The pinned MachineCompositionRuntime
API still requires bounded component runs.

No 28 November weekly report was located in the checkout or its linked review
notes. Consulted the recorded 21 November human review and 22 November Sydney
source check. Ji v2 treats a nonsingular square algorithm with arithmetic
costs. This proof uses only the existing rectangular controller's row and
column operations. [Ji, arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2).

### Two-row transfer through the second isolator (30 November 2026 UTC)

The first open growth obligation is a fixed `P : Polynomial ℕ` such that for
every dense input A, `budget (decomposeTrace A) ≤ P.eval (encode A).length`.
The wire contains terminated unary dimensions and framed signed binary entries.
The full algorithm must also pay to emit all five matrices. The trace budget
counts one plus the multiplier magnitude width per operation.

Suppose the first column sweep of a two-row, N-column state leaves a nonzero
pivot dividing every entry in its midpoint row. Let h₀ be the sum of the
two original first-column widths, H the sum of all original magnitude widths,
and B = (N−1)(1+h₀) + H−h₀. The checked
`SmithMinorFamily.twoRow_cross_trailing_width` bounds the sum of bottom widths
strictly past column zero by B, including N = 1. Each determinant is the
difference of two products, each strictly below the same power of two in
magnitude. Subtraction costs at most one more bit, and division by an exact
nonzero integer cannot increase the magnitude.

For N ≥ 2, `twoRow_second_isolate_budget` bounds
`budget (isolateTrace (isolate Q 0) 1)` by 18B + 2N. The first cross isolates
the first pivot. Further zero additions preserve all five integer matrices.
In the last row the downward sweep has no targets. Its perpendicular sweep
clears the row, and a nonzero seed triggers one more pass even when all
targets are zero. `twoRow_last_isolate_budget` retains one unit per possible
target of this final pass. The initial pivot width and all visited target widths
fit the bottom-tail sum. Both N and H are bounded by the original wire length,
so this expression grows at most quadratically for the restricted stage.
The global witness, five-output machine and optimizer composition remain open.
Next control the transfer when the perpendicular sweep mixes columns because
the midpoint row contains an entry indivisible by its pivot.

Literature context comes from the 21 November Sydney review recorded above
and its 22 November targeted reading of theorem 2.1 and section 7.4. Ji's
nonsingular square input and arithmetic cost model do not establish this
rectangular bit-charge claim. No newer weekly review was located in the checkout.
The proof uses the project's determinant and sweep lemmas. The pinned
`MachineCompositionRuntime` API still takes time-bounded executions as inputs.
[Ji, arXiv:2607.22524v2, source checked 22 November](https://arxiv.org/html/2607.22524v2).

### Determinant transfer across nondividing passes (2 December 2026 Sydney)

The next open theorem still asks for one polynomial P over the naturals such
that every dense A satisfies
`budget (decomposeTrace A) ≤ P.eval (encode A).length`. The input carries
terminated unary dimensions and framed signed binary entries. Each trace
operation costs one plus the magnitude width of its multiplier. The uniform
algorithm also has to compute and emit all five encoded matrices.

For a square Q, every computed row or column addition is multiplication by an
integer transvection of determinant one. This preserves the signed full
determinant along any trace. Expanding along row zero after the full first
isolation gives the original determinant as the isolated pivot times the
trailing determinant. This includes singular and one-row squares (the empty
trailing determinant is one). For a 2×2 input and a nonzero final pivot,
the remaining entry has width at most one plus the larger of the two sums of
factor widths in the original determinant products. All passes of the actual
isolator are covered, irrespective of midpoint divisibility.

For a rectangle, a particular pair of columns can exchange determinant
contributions with other columns. The witness with rows (2,1,1,1,1,1) and
(0,1024,0,0,0,0) has a midpoint pivot of 2. The actual cross leaves bottom
row (1024,2048,−1024,−1024,−1024,−1024), and full first isolation clears
its first entry. The kernel checks a tail of 56 bits at both endpoints,
versus 31 in the exact-row allowance. This rules out extending that formula
by simply dropping divisibility. It gives no lower bound on the order of a
general polynomial, or on machine time. Next bound the contribution of a
previously mixed pivot column to each later target, allowing repeated use
of one original wide entry.

The latest persisted review findings located here are from 21 November Sydney,
with a 22 November check of Ji v2, Theorem 2.1 and §7.4. Its nonsingular
square hypothesis and arithmetic cost do not establish a rectangular binary
machine bound. No 27 November review result was found in this checkout.
The present proof uses the existing controller and mathlib determinant
identities. The pinned machine composition API requires component runtime
proofs. [Ji v2, checked 22 November](https://arxiv.org/html/2607.22524v2).

### Mixed pivot widths at individual target visits (3 December 2026 Sydney)

The open growth theorem asks for a fixed natural-coefficient polynomial P
with `budget (decomposeTrace A) ≤ P.eval (SmithEncoding.encode A).length`
for every dense integer matrix A. The two terminated unary dimensions and
all framed signed binary entries count towards this length. The existing
exact-midpoint second-stage estimate does not cover the 2×6 counterexample.

Split an actual sweep into a prefix, one visit to a target, and a suffix.
At the start of a perpendicular sweep write the target column as (b,d).
Write the pivot column immediately before that visit as (a,c), and let g
be the signed pivot immediately afterwards. The checked identity for the
final bottom target z is g z = a d − b c. Earlier visits leave the target
untouched and later visits leave its output untouched. The pivot can change
on either side. With w the magnitude bit count, the final width is at most
1 + max(w(a)+w(d), w(b)+w(c)). If g is zero, both selected entries were
zero and the target stayed unchanged. This case requires no division.

`mixed_sweep_target_numerator` and `mixed_sweep_target_width` apply to any
rectangular row sweep in which the given target is visited once. Transpose
and sum over the actual active list to obtain
`twoRow_mixed_cross_trailing_width`. Each pivot is evaluated after the
list prefix ending just before that visit. The empty tail is included.
These are statements about the existing integer controller. The mixed pivot
widths in the sum are measured during execution. Next bound their cumulative
contribution through repeated passes and diagonal stages in original input
bits. The global polynomial, the five-output uniform machine with binary
running-time analysis, and final optimizer composition remain open.

Consulted the persisted 21 November Sydney literature review and 22 November
source check. No later weekly review was located in the checkout. Ji v2,
Theorem 2.1 and §7.4, treat a nonsingular square algorithm and arithmetic
costs. The present result follows directly from the project's signed
two-row reducer identities. Read-only inspection of the pinned
`MachineCompositionRuntime` confirmed the separate component-time premises.
[Ji v2, source checked 22 November 2026](https://arxiv.org/html/2607.22524v2).

Verification used the shared runtime's `check.py`, followed by guarded
`lake build PhdThesisLean.SmithMinorFamily` and `lake build PhdThesisLean`.
The three declarations above have in-module `#print axioms` checks.
The final combined module/library build passed all 9,388 jobs. All three
audits reported only propext, Classical.choice and Quot.sound. The source
scan found no prohibited tokens in the changed module.

### Quadratic charge at the second pivot (4 December 2026 Sydney)

On live main `a1fa22e`, the proposed exact-first-pivot upper bound was
already proved at `e95af3b`. The first open obligation remains
`∃ P : Polynomial ℕ, ∀ A : Dense, budget (decomposeTrace A) ≤ P.eval (encode A).length`.
The unresolved invariant must pay for all transformed target widths through
changes of pivot and repeated sweeps. The encoding counts unary dimension
headers and framed signed binary entries, including zero fields. The output
contract counts five dense matrices with both inverse maps.

Can quadratic charge occur at the second pivot itself? For a two-row matrix
with at least two columns, write D(j) for the signed determinant of columns
0 and j. When the first column sweep ends with pivot +1 and D(1)=+1,
`twoRow_unit_second_cross_budget` identifies the second pivot's first
sweep-pair charge with the sum of 1+size(abs(D(j))) over j>1. The proof
uses the actual first isolator, retains the sign in the transfer identity,
and applies the exact divisible sweep formula. The last row has no row
targets. The remaining column list may be empty.

For columns (1,2^b), (0,1) and n copies of (1,0), each charged minor is
−2^b. The Lean declarations `secondPivotFamily_budget` and
`secondPivotFamily_input_length` give n(b+2) and 7n+2b+20 respectively,
including n=0 and b=0. Setting b=n gives quadratic charge on 9n+20 bits.
The equality concerns the seeding sweep pair. A subsequent visit to a zero
still costs one in the budget. This retires the second-stage test-family
candidate; repeated nondividing passes remain the next case.

Consulted the 21 November weekly human-research findings recorded in this
plan and the 22 November source verification. No newer review was located
in the checkout or fetched history. Ji v2, Theorem 2.1 and §7.4, concerns
a nonsingular square algorithm with arithmetic costs. The rectangular
trace calculation above uses the project's existing controller. The pinned
`MachineCompositionRuntime` still takes bounded component runs as premises.
[Ji v2, last source check 22 November 2026](https://arxiv.org/html/2607.22524v2).

Verification used shared `check.py`, guarded `lake build
PhdThesisLean.SmithMinorFamily PhdThesisLean`, a prohibited-token scan and
in-module `#print axioms` for the three declarations. The next proof needs
an original-input bound on mixed pivot exposures across passes. Local
multiplier charges leave scanning, binary arithmetic, five-output emission
and optimizer composition open.

The final combined build passed all 9,390 jobs. The three audits each report
only propext, Classical.choice and Quot.sound. The changed module has no
prohibited tokens. A wider raw-text scan also matched the words “axiom audits”
in existing documentation inside an unrelated module.

### Nondividing visits across repeated passes (5 December 2026 Sydney)

The first open obligation remains
`∃ P : Polynomial ℕ, ∀ A : Dense, budget (decomposeTrace A) ≤ P.eval (encode A).length`.
The wire uses unary dimensions and framed signed binary entries. The five
output matrices include both inverse maps. The outstanding invariant must
pay for transformed target widths through repeated turns and changes of stage.

Can many targets force nondividing reductions even in a successful pass?
At each actual visit the new pivot magnitude is the gcd of the old pivot
and target magnitudes. For a nonzero old pivot, nondivisibility makes this
a proper divisor, at most half as large. Its binary width drops by at least
one. Exact visits preserve the magnitude. Summing with the remaining pivot
width as credit telescopes through both sweep directions and any number of
passes. The count is semantic and does not charge for reading a target,
performing divisions, or updating the transformation matrices.

Checked declarations in `SmithMinorFamily` are `mixedVisits_credit`,
`mixedCrossVisits_credit`, and `dense_mixed_isolate_visits`. The last runs
to the actual stopping time on an initially nonzero dense pivot. Its count
plus the final pivot width is at most the original encoded length. The
hypothesis excludes zero seeding. The count takes arbitrary rectangular
dimensions and an existing pivot position. Empty matrices have no position.

Used the recorded 21 November weekly human review and its 22 November
source check. No newer review was located. Ji v2, Theorem 2.1 and §7.4,
bounds a nonsingular square algorithm in an arithmetic model. This
visit count uses the project's rectangular controller. The pinned
`MachineComposition.compositionMachine_outputsInTime` still
requires component run bounds. [Ji v2, source checked 22 November 2026](https://arxiv.org/html/2607.22524v2).

Commands used the shared `check.py`, guarded `lake build
PhdThesisLean.SmithMinorFamily PhdThesisLean`, a prohibited-token scan,
and in-module `#print axioms`. Next bound the *cost* of the nondividing
visits by tracking how the other pivot coordinates grow between strict
gcd drops. Their number alone gives no bound on their operand widths.

The final combined build passed all 9,393 jobs. All three new theorem audits
reported only propext, Classical.choice and Quot.sound. The changed module
passed the prohibited-token scan.

### Multiplier bits at nondividing visits within one sweep (5 December 2026 UTC)

On live main `c2431cc` the first open obligation is still
`∃ P : Polynomial ℕ, ∀ A : Dense, budget (decomposeTrace A) ≤ P.eval (encode A).length`.
The input has two unary dimension headers and framed signed binary entries.
The output contract charges five dense matrices including both inverse maps.
Both restricted second-pivot proposals are already proved at `e95af3b` and
`f846849`.

Can the count in `03a4fc3` pay for the actual multipliers of nondividing
visits? In one sweep, let c bound the incoming selected-column magnitude
widths, w be the starting pivot width, v the number of nondividing visits
and B their multiplier budget. At an exact visit the pivot stays fixed and
B incurs no charge. At every other visit the existing reducer budget pays
for the actual Euclidean trace, with the outgoing pivot width carried as
credit. The selected-column bound survives each visit. This gives
B + final pivot width ≤ w + v(17c+1). When the incoming pivot is nonzero
the checked count theorem yields B ≤ w(17c+2). An arbitrary target list
covers prefixes ending at visit boundaries, repeated targets and the empty
list. No rank or squareness premise is needed. A selected pivot position
requires both dimensions to be positive.

The latest located Smith-specific weekly review was the 21 November Sydney
record above. Its source check on 22 November found that Ji's nonsingular
square algorithm bounds arithmetic cost and uses a determinant to transfer
width control between recursive stages. Those hypotheses do not supply an
original-input bound on the widths c of successive arms here.
[Ji, arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2).
Read-only inspection of the pinned `MachineComposition.compositionMachine_outputsInTime`
confirmed that its premises include both component run bounds.

Verification used the shared readiness checker and guarded pinned
`lake build PhdThesisLean.SmithMinorFamily PhdThesisLean`, a prohibited-token
scan of both changed modules, and in-module `#print axioms` for
`mixedBudget_credit`, `mixedBudget_le` and the reused `reduceRows_budget`.
Next bound the incoming widths of the arms at strict gcd drops in terms of
the original encoding. Exact visits still emit operations, and multiplying
the visit count by a transformed width leaves that width to be bounded.

The final combined build passed all 9,394 jobs. All three audits reported only
propext, Classical.choice and Quot.sound. Both modules passed the token scan.

### Cost of a single strict halving visit (7 December 2026 Sydney)

The first unfinished theorem remains one fixed polynomial in the original
input length bounding the total multiplier budget of the computed decomposition.
The dense wire length is m+n+2 plus the sum of 2 size(|z|)+2 over all
entries. Output accounting includes S, both change-of-basis matrices and
their integer inverses. The restricted two-row transfer and the exact
second-pivot example are already checked.

For any distinct selected rows and any selected column, suppose the two
magnitudes are 2d and (2k+1)d, with d,k positive. This is a nondividing
visit. The successive pairs of magnitudes, in units of d, are (2,2k+1),
(2k+1,2), (2,1), (1,0). Each quotient uses four actual additions, costing
its magnitude width plus seven. Thus the visit costs size(k)+23 even
though the pivot loses exactly one bit. The signs and ambient dimensions
are arbitrary. An empty dimension admits no such visit.

A candidate obstruction to a *linear* total charge for mixed visits uses
two rows and n+1 columns. Put k=2^b, K=2k+1, and use first column
((2K+1)2^n,2·2^n), followed by (0,2^i) for i=n−1 down to 0. The first
column reduction has quotients K and −2. Its pivot row becomes
(−2^n,K·2^(n−1),…,K). Subsequent target columns are untouched until
visited, suggesting n halving visits in the perpendicular sweep, costing
n(b+24) in total on n²+10n+2b+19 input bits. For b=n² this would exclude
a linear allowance for mixed visits alone. A signed integer replay with
truncating quotients and the canonical field costs gave (input, charge)
of (32,25), (51,56), (107,160), (291,704), (947,4480), (3411,33536)
for n=1,2,4,8,16,32. Direct Lean evaluation of the actual encoder and
`mixedBudget` reproduced the first two pairs. Evaluation at n=4 was stopped
without a result. Only the individual visit formula is proved in Lean.
Next connect the new formula to this sweep by induction on the descending
powers, and check its encoded length. A general polynomial original-input
invariant across passes and stages and the uniform machine remain open.

Consulted the repository's 21 November Sydney human-review record and its
22 November source check. Ji v2, Theorem 2.1 and §7.4, handles a nonsingular
square controller and an arithmetic cost model. The local result here
follows from the project's signed Euclidean trace. A newer Smith-specific
weekly review was unavailable in the checkout. [Ji v2](https://arxiv.org/html/2607.22524v2).

### Successive strict halvings in one computed sweep (8 December 2026 Sydney)

The first open obligation is
`∃ P : Polynomial ℕ, ∀ A : Dense, budget (decomposeTrace A) ≤ P.eval (encode A).length`.
The input charges unary dimensions and framed signed binary entries. The
output includes S, U, V and both integer inverses. A uniform upper bound
must account for transformed targets through successive passes and stages.

Can one large input coefficient pay for strict reductions only once?
In the 7 December candidate take k=2^b, K=2k+1 and D=2^n. The columns are
((2K+1)D,2D) followed by (0,2^i) for i=n−1 down to 0. The first column
reducer uses quotients K and −2. Its pivot row at the turn has first entry
−D and remaining entries K·2^i. In the perpendicular sweep, the pivot
magnitude goes from 2·2^i to 2^i at the corresponding target. The gcd identity
gives the next pivot magnitude. Preservation of every unvisited column
supplies the induction hypothesis for the next actual reducer state.

`SmithMixedLower.halving_sweep_budget` proves the charge for any list
indexed by distinct nonpivot targets with this pattern of magnitudes.
`perpendicular_mixed_budget` proves that the mixed-visit charge and the
budget of the entire computed perpendicular trace both equal n(b+24), using
the single-visit theorem from c216297. `input_length`
counts both dimension headers and every field, giving n²+10n+2b+19.
With b=n² the input uses 3n²+10n+19 bits while the mixed visits cost
n³+24n. Thus `no_linear_mixed_budget` rules out every constant multiple
of input length for the nondividing visits alone. The six earlier replays
can now be retired as evidence for this formula. The empty list of targets
is included at n=0. The decomposition and its integral transformations are
the existing ones. The result measures emitted multipliers in a single turn.

The latest separate Smith review located was the 21 November Sydney review
recorded above. A newer weekly report was unavailable in the checkout, fetched main history,
visible room messages and targeted searches of Library and Drive. On 7 December UTC, a targeted
recheck of Ji v2, Theorem 2.1 and §§6.2, 7.4, confirmed that it bounds an
arithmetic trace and output size for a nonsingular square Kannan–Bachem
implementation. Structural operations lie outside that trace. Its
determinant argument transfers a width bound to its recursive call. The
current proof uses this project's rectangular reducer directly. The pinned
`MachineComposition.compositionMachine_outputsInTime` takes
time-bounded runs of both components as premises.
[Ji, arXiv:2607.22524v2, accessed 7 December 2026 UTC](https://arxiv.org/html/2607.22524v2).

The next upper-bound attempt should allow a large incoming target coefficient
to be charged once per strict drop. The pivot-width credit controls the
number of drops. An original-input bound on the maximum transformed target
width across later turns and a transfer bound between stages remain open.
Scanning, binary arithmetic, full output emission and optimizer composition
still require a uniform machine proof.

### A full multiplier and output bound in dimension two (9 December 2026 Sydney)

The first open obligation on main `f94d3ca` is
`∃ P : Polynomial ℕ, ∀ A : Dense, budget (decomposeTrace A) ≤ P.eval (encode A).length`.
Here s counts both terminated unary dimensions and every signed, framed
binary entry. The missing invariant must pay for target widths after pivot
changes and transfer to every later diagonal stage. Both suggested results
for an exact first turn and the quadratic second-pivot family were already
checked at `e95af3b` and `f846849`.

For a 2×2 input with rows (a,x) and (b,y), use one allowance H bounding all
four magnitudes and |a||y|+|b||x|. In a Euclidean step with a,b nonzero, let
q and r be the truncating quotient and remainder. The columns of the selected
pair evolve as (a,b) ↦ (b,−r) and (x,y) ↦ (y,qy−x). Since
|r|+|b||q|=|a|, the triangle inequality shows that the unsigned sum of cross
products cannot increase through these signed exchanges. At termination this
bounds the magnitude of the new pivot-row coordinate times gcd(a,b). The
last exchange is handled directly. The lemma `gcdTrace_pivot_scaled` holds
for any chosen row pair in an ambient rectangle. Exact division keeps the
pivot row fixed. A zero incoming pivot with nonzero target swaps the rows
with a sign, and a zero target leaves the entries fixed.

After a 2×2 sweep, the cleared entry makes the new sum of absolute determinant
products equal to the magnitude of the original signed determinant. This
bounds the remaining diagonal entry when the new pivot is nonzero. Transpose
and repeat with the same H. Each row or column sweep now costs at most
18w+1 multiplier bits if the initial magnitudes and cross-product sum are
below 2^w. At w=2s+1 this holds for every original input. The first isolator
uses at most s+1 actual pairs, including seeding and its terminating pass.
The final position has no targets in either direction. Thus all additions
together cost at most B=(s+1)(36(2s+1)+2).

`SmithTwoByTwoBudget.decompose_prefix_bound` gives magnitude at most 2^(s+B)
for every entry of S, U, V and both inverses at every addition prefix.
Their 20 signed fields and all headers and frames occupy at most
80(s+B+1)+145 bits by `decompose_output_length`. These results include
singular and all-zero 2×2 matrices. The dimension-independent missing-stage
and empty-matrix theorems continue to apply as before. The next open case
is a third column: a column exchange can then change minors involving a
column outside the pair. The signed pivot-coordinate bound and the existing
target-numerator identity give two estimates to test together there. A
general growth invariant, a bit-costed machine and the optimizer composition
are still required.

The newest weekly Smith findings located in the checkout were the 21 November
Sydney review summarized in the 22 November entry above. The latest standalone
checkpoint was 13 November. On 8 December UTC, a targeted reading of Ji v2,
Theorem 2.1 and §§6.2 and 7.4, confirmed that its work and output bounds are
for a nonsingular square Kannan–Bachem algorithm. Its arithmetic trace omits
structural costs. The 2×2 bound here follows from this project's signed
reducer and includes zero determinants. The pinned dependency's
`MachineComposition.compositionMachine_outputsInTime` takes time bounds for
both component machines as hypotheses. [Ji, arXiv:2607.22524v2, 1 August 2026](https://arxiv.org/html/2607.22524v2).

### Transfer through a third column across repeated passes (10 December 2026 Sydney)

The first open growth theorem on live main `fe125c9` asks for
`∃ P : Polynomial ℕ, ∀ A : Dense, budget (decomposeTrace A) ≤ P.eval (encode A).length`.
The input length s counts two terminated unary dimensions and every signed
binary field in row-major order. A matrix of dimensions m × n costs
m+n+2+Σ(2·size(|z|)+2) bits. Each computed addition contributes
1+size(|multiplier|) to the budget. The outstanding invariant must bound
the total charge across changes of sweep direction and diagonal stage.

After one sweep pair the top row of a two-row state has a pivot p followed
by zeros. Let yᵢ be a trailing bottom entry and Dᵢ = |p|·|yᵢ|. This is the
absolute determinant of the pivot column and column i. The next row operation
preserves every such determinant. It also preserves the zero determinant of
any two trailing columns. During the perpendicular sweep, follow the minor
of the changing pivot column and a target still to come. At a nondividing
visit to an earlier column, the scaled Euclidean coordinate inequality applies
to these minors. Its term involving the two trailing columns vanishes.
An exact visit leaves the pivot minor fixed. At the target itself, the
signed numerator identity turns the tracked minor into the new pivot times
the bottom target. The remaining visits leave that target fixed and can
only decrease the pivot magnitude.

Thus `SmithOutsideMinor.cross_scaledTail` gives
Dᵢ′ ≤ Dᵢ · ∏_{j visited before i} max(1,Dⱼ) for a complete pair beginning
with a nonzero pivot and cleared top row. Every term on the right is measured
before either sweep. The first trailing minor cannot grow. If it has at most
w bits and the second begins with at most d bits, the second has at most
d+tw bits after t more pairs. This holds for any number of columns to their
right.

The seed is a separate case. Its entries and minors have the existing
W = 81s³+20s²+9s+1 bit bound. A zero seed already finishes isolation.
A nonzero seed allows at most s further pairs. Consequently the two
bottom entries in columns 1 and 2 (counting from 0) after full isolation
have widths at most W and (s+1)W, for every signed 2×N input with N ≥ 3.
On a 2×3 input these are the entire remaining row. The last-stage sweep
bound gives at most (17s+18)W+2 multiplier bits, including the extra
zero-clearing pass when a nonzero second pivot is seeded. Both singular
and full-row-rank inputs are covered.

Next bound the lower entry of the pivot column after each mixed pass of
a 2×3 input. It is an operand of the next row reduction and the two trailing
minor estimates do not bound it. Together with bounds on the top targets at
the midpoint this would enable an estimate of the first isolator's actual
charges. In the perpendicular sweep, that lower pivot coordinate starts at
zero. Apply the scaled Euclidean estimate to it at each of the two visits,
using the new trailing bounds and the midpoint numerator identity. The
general-dimensional budget, full encoded machine and optimizer composition
remain open. The earlier suggestions with a divisible midpoint
and with the second-pivot lower-bound family were already proved on main.

The latest weekly Smith findings located in the checkout are the 21 November
Sydney review recorded above and the 13 November standalone checkpoint. A
targeted reading on 9 December UTC confirmed that Ji's Theorem 2.1 concerns
a nonsingular square Kannan–Bachem computation. Section 6.2 excludes
structural costs from its arithmetic bound. This run uses the project's
own signed reducer and minor replay. The dependency's
`compositionMachine_outputsInTime` still requires time-bounded runs for
each component. [Ji, arXiv:2607.22524v2, 1 August 2026](https://arxiv.org/html/2607.22524v2)

### The lower pivot coordinate on a 2×3 pass (10 December 2026 UTC)

Suppose a pass starts with top row (p,0,0), p nonzero. Write Dᵢ for
|p| times the magnitude of bottom entry i, for i = 1,2. After the row
reduction the lower pivot entry is zero. The midpoint pivot times each
trailing bottom entry still has magnitude Dᵢ by the signed minor identity.
The first column visit therefore leaves the lower pivot magnitude at most D₁.
At the second visit the incoming pivot magnitude has only decreased, and the
untouched top target has magnitude at most D₂. The scaled Euclidean estimate
gives max(1,D₂)D₁+D₂ for the final lower pivot magnitude. The maximum
accounts for an exact visit preserving the pivot, even for a zero target.
Lean checks this statement for the actual cross in
`SmithOutsideMinor.twoByThree_cross_lower`.

Next combine this operand estimate with the two trailing-minor estimates at
each pass and sum the actual first-isolator charges, treating the initial
uncleared pass separately. A single polynomial for all dimensions, a uniform
machine runtime including the five-matrix output, and optimizer composition
remain open. The 21 November Sydney review is the latest Smith review
located here. Ji's Theorem 2.1 covers nonsingular square input, with §6.2
excluding structural work. [Ji, arXiv:2607.22524v2, accessed 10 December
2026](https://arxiv.org/html/2607.22524v2).

### Total charge for signed 2×3 input (12 December 2026 Sydney)

For input length s = m+n+2+Σ(2 size(|z|)+2), put W = 81s³+20s²+9s+1
and K = (s+2)W+1. The first isolator pays at most 664s+37+s(51K+3)
multiplier bits. Adding W+17(s+1)W+2 for the final isolator gives an
explicit degree-five bound on the whole computed 2×3 trace at every rank.

The incoming top row can be arbitrary. On that first pair, the initial
lower target uses at most s bits and the two midpoint targets together
use at most 2(19s+1). Sweep credit pays for the pair and reserves the
outgoing pivot width. A zero seed ends isolation here. Otherwise the
controller executes at most s further pairs, starting with a cleared top
row. If the two incoming minors have widths at most w and d, the next
pair retains w for the first and allows d+w for the second. The lower
pivot bound from 10 December gives at most d+w+1 bits after the pair.
Thus K covers all three targets across the remaining passes. Summing the
actual trace charges the pivot once, even across exact and zero visits.
The proof uses the existing integer controller and its signed binary cost.

The latest Smith-specific human findings located were the 21 November
Sydney review recorded above. Its 22 November source check records the
nonsingular-square hypothesis of Ji's Theorem 2.1 and an arithmetic cost
model. The present proof uses internal trace identities for rectangular,
possibly singular input. [Ji v2, source checked 22 November 2026](https://arxiv.org/html/2607.22524v2).
The pinned dependency's `MachineComposition.compositionMachine_outputsInTime`
requires time-bounded component runs. The present charge counts row and
column multipliers. Constructing those runs, accounting for five-matrix
output, and composing the optimizer remain open. For 2×N, next seek a
bound on later trailing minors whose polynomial degree is independent of
N. Iterating the current two-minor width recurrence separately for each
extra column does not supply such a bound.

### Pivot-weighted trailing widths for two rows (16 December 2026 Sydney)

The first open growth theorem is
`∃ P : Polynomial ℕ, ∀ A : Dense, budget (decomposeTrace A) ≤ P.eval (encode A).length`.
The budget adds one plus the binary magnitude width of every multiplier in
the actual trace. The wire length s counts both terminated unary dimensions
and a sign, magnitude frame and binary magnitude payload for each row-major
entry. Global control must pay for operands exposed after pivot changes and
at subsequent diagonal positions. The exact-turn upper bound and its
quadratic second-stage witness were already proved in `e95af3b` and `f846849`.

For a two-row matrix with a cleared top row and nonzero pivot p, let Dᵢ be
the absolute determinant of columns 0 and i, equal to |p| times the magnitude
of the bottom entry at i. Suppose |p| size(Dᵢ) ≤ K for every trailing i.
The same K works after each complete pair, at every column and for any
number of pairs. To see the source of the bound, fix an unvisited column.
At the midpoint the other unvisited columns are parallel to it. An exact
visit leaves the pivot minor unchanged. On a nondividing visit the new
minor's magnitude is at most the old minor's magnitude times the selected
target magnitude. Its width is therefore at most twice the larger incoming
width. The new pivot is a proper divisor of the old pivot and has at most
half its magnitude. Multiplying the width by the current pivot magnitude
pays for this possible doubling. At the selected column the numerator
identity transfers the allowance to the bottom field. The subsequent pivot
can only decrease. Lean checks the iteration in
`SmithTailCredit.crosses_tail_credit`.

Let p₁ be the pivot after the initial sweep pair on the original input and
W = 81s³+20s²+9s+1. The checked seeding bound and the controller's exact
stopping rule give width at most K = max(1,|p₁|)W for **every** trailing
bottom field after first isolation. If p₁ = 0 the controller stops at the
seeding pair, whose fields already satisfy W. For any N ≥ 2 columns,
`dense_second_isolate_budget` gives K + N(17K+2) bits for the second
isolator, including its zero-clearing pass when taken. For a nonzero first
column with gcd g, the midpoint pivot has magnitude g and |p₁| ≤ g.
With 1 ≤ g ≤ s, `second_isolate_budget_of_small_gcd` gives the degree-five
bound sW + s(17sW+2), including mixed visits and arbitrary rank.
The numerical factor |p₁| can be exponential in s. The cost of the first
isolator and the uniform machine running time remain open for general 2×N.
The integer controller and all four transformation and inverse identities
are inherited from the existing correctness proof.

The next question is whether the Euclidean coefficient multiplying an outside
minor can be charged across successive mixed visits by a polynomial in the
**binary width** of the seed pivot. The current argument spends a factor of
two of numerical pivot magnitude for each possible width doubling. The lower
pivot coordinate at the start of subsequent 2×N passes also needs an
original-input allowance to bound the full trace. The pinned dependency's
`MachineComposition.compositionMachine_outputsInTime` takes both component
runs as premises and charges intermediate transfer. The full decomposition
machine, its five-matrix output costs and the optimizer composition remain open.

The 12 December Sydney weekly review summary reported no change to the Smith
plan. A targeted reading on 16 December Sydney (15 December UTC) confirmed
that Theorem 2.1 in Ji v2, dated 1 August 2026, assumes a nonsingular square
matrix. Section 6.2 assigns zero arithmetic cost to structural operations
including indexing and transposition. The proof above concerns the project's
own signed rectangular trace. [Ji, arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2).

## Testing pivot width as a weight (16 December 2026 UTC)

For a cleared top row with pivot p and bottom entries yᵢ, 9c22e853 bounds
|p| times the binary width of |p yᵢ| through a computed pass. Can the
weight |p| be replaced directly by its binary width? For the initial rows
(16,0,0) and (8,v,v), where v = 2³⁵+4, both trailing columns start at
5·40 = 200. After the actual column and row sweeps the last column costs
3·72 = 216 by that measure. The witness is kernel-checked in
`SmithPivotWidthObstruction.cleared_pass_increases_credit`. A falling pivot
can leave a larger trailing determinant than this weight can pay for.

This retires the direct substitution with the same cleared-row hypotheses.
It leaves open a bound that charges growth to earlier column visits or uses
stronger hypotheses on states reached after the initial pass. The global
obligation remains a polynomial in the original dense binary encoding bounding
the sum of signed multiplier widths in `decomposeTrace`, as characterized by
`SmithMultiplierBudget.polynomial_budget_iff`. The example measures one pass.

## A third trailing column across passes (18 December 2026 Sydney)

The first unfinished obligation asks for one natural polynomial bounding
`budget (decomposeTrace A)` at `(SmithEncoding.encode A).length` for every
dense signed rectangular input. The 2×N exact-midpoint bound and matching
second-pivot family were already checked. The next fixed-width case allows
arbitrary mixed visits and an unrestricted first-column gcd.

Start a two-row pass with nonzero pivot and cleared top row. For the first
three trailing columns let the magnitudes of their determinants against the
pivot column be strictly below 2ʷ, 2ᵈ and 2ᵉ. The existing ordered product
estimate gives exponent allowances w, d+w and e+w+d after one pass. Iterating
gives the third column allowance e+t(w+d)+t²w after t passes
(`crosses_three_tail`). Later columns do not enter this estimate.

For an original 2×4 wire of length s, the first pair seeds all three exponents
with W = 81s³+20s²+9s+1. A zero seed pivot stops immediately. Otherwise the
controller takes at most s further passes, so the third outgoing bottom
entry has width at most (s+1)²W. The one-row trace at the second pivot then
costs at most W+17(s+1)W+17(s+1)²W+4, including visits to cleared zeros.
This is a local multiplier bound. The total first-stage charge still requires
a bound on the lower pivot field at the start of each pass. For variable
column count this induction also needs a degree independent of column position.

The 12 December weekly summary and 16 December source check remain the
available literature record. Ji v2 assumes a nonsingular square matrix and
counts arithmetic leaves (Theorem 2.1 and §6.2, accessed 16 December Sydney).
Its hypotheses do not cover these signed rectangular traces. [Ji, v2](https://arxiv.org/html/2607.22524v2).

## Lower pivot entry after a cleared 2×4 pass (18 December 2026 UTC)

Write the top row as (p,0,0,0) with p ≠ 0, and put Dᵢ = |p Q₁ᵢ|.
These are the absolute determinants of column zero paired with columns
1, 2 and 3. The lower entry in column zero after the controller's full
pass has magnitude at most max(1,D₃)(max(1,D₂)D₁+D₂)+D₃.
The column sweep initially clears that entry. On each of the following
three visits the pivot magnitude can only decrease, and the unvisited
columns still have their midpoint values. The midpoint determinant identity
therefore pays for the additive term Dᵢ at each visit. Exact division
and visits to zero targets are included in the existing visit estimate.

The open goal still quantifies a single polynomial P over all dense signed
rectangular inputs A, with budget(decomposeTrace A) ≤ P(length(encode A)).
The wire counts both unary dimension headers and all row-major sign and
framed binary magnitude fields. For 2×4 the next step is to convert this
one-pass recurrence to a width bound over the actual pass horizon, then
charge the unrestricted seed and remaining visits.

## Summing cleared 2×4 passes (20 December 2026 Sydney)

Let w, d, e bound the binary magnitude widths of the three pivot-column
minors at the start of a cleared pass with nonzero pivot. Let K bound the
lower pivot entry's width and be at least e+(t+1)(w+d)+(t+1)²w+2.
For t actual pass pairs, the signed multiplier budget plus the final pivot
width is at most the initial pivot width plus t(68K+4).
`twoByFour_cleared_passes_budget` proves this by induction. The lower pivot
after one pass fits in e+d+w+2 bits. The next three minor widths fit in w,
d+w and e+w+d bits. Together these estimates pay for each of the four
visits, including visits to zero targets.

Next substitute the dense seed-width and pass-count bounds and charge the
unrestricted first pair, including the zero seed exit. The all-shapes
target remains a single polynomial in the dense signed binary wire length
bounding the entire decomposition trace. A concrete machine and its time
bound are separate obligations.

The supplied 19 December weekly digest summary reported no change to this
plan. Its full text and primary-source checks were unavailable here. The
plan's last directly documented source check is Ji v2 (16 December Sydney),
which assumes square nonsingular input and counts arithmetic leaves.
[Ji v2](https://arxiv.org/html/2607.22524v2).

## Unrestricted opening pair (21 December 2026 Sydney)

For a dense signed integer matrix with wire length s, let a be the number of
columns strictly after an in-bounds pivot index k. Starting from the original
matrix, the opening pair's actual trace budget plus its final pivot magnitude
width is at most 18s + a(17(19s+1)+1). The original pivot width and the first
sweep's active target charges together fit in 18s. At the turn the sum of the
a target widths is at most a(19s+1). Expanding their actual charges gives
17 times that sum plus a, including zero targets. The argument requires no
nonzero entry or divisibility hypothesis. Empty matrices have no active pivot.

At k=0 on 2×4 inputs a=3, giving 987s+54. Next instantiate the cleared-pass
bound with the seed widths and the actual pass horizon, including the zero
seed branch. A single polynomial for the complete trace at arbitrary
dimensions, the binary cost of producing all five output matrices, and the
uniform machine and optimizer composition remain open.

The project record consulted on 21 December contains the 19 December summary
reporting no change, but no full review for that week. The project's 16 December
scope check records a square nonsingular hypothesis and an arithmetic-leaf
bound for [Ji v2](https://arxiv.org/html/2607.22524v2). The opening-pair proof
uses only the existing Lean sweep and encoding results.

## Complete first isolator on 2×4 inputs (22 December 2026 Sydney)

For any dense signed 2×4 matrix, let s count its encoded bits, including
dimension headers and all eight framed signed entries. Write W = seedWidth(s)
and K = (s+2)²W+2. The first isolator's actual signed multiplier budget is
at most 987s+54+s(68K+4). After the opening pair all three pivot minors and
the lower pivot entry have width at most W. If the new pivot is zero, the
controller returns immediately. Otherwise the actual remaining pass count
t is at most s. The cleared-pass allowance W+(t+1)(W+W)+(t+1)²W+2 fits
in K. Adding the two trace budgets cancels the seed pivot width already
paid for by the opening pair. This proves a degree-six bound for this stage.

Next combine both stage charges on the actual 2×4 decomposition and apply
the trace-to-output bounds. Arbitrary dimensions, a uniform machine runtime
and composition with the optimizer remain open.

The latest weekly summary available in this checkout is dated 19 December.
Its full source record was unavailable. The project's 16 December Sydney
check of [Ji v2](https://arxiv.org/html/2607.22524v2) records nonsingular
square input and arithmetic-leaf costs. The proof above depends only on
the project's checked dense-encoding and trace lemmas.

## Five-matrix output length on 2×4 inputs (23 December 2026 Sydney)

Let s be the dense input length, including the two unary dimensions and eight
framed signed integers. Put W = 81s³+20s²+9s+1, K = (s+2)²W+2, and
B = 987s+54+s(68K+4) + W+17(s+1)W+17(s+1)²W+4.
The actual first and second isolator traces concatenate, and the controller
stops at index 2. Thus their summed multiplier charge is at most B, including
singular inputs. The existing trace bound gives magnitude at most 2^(s+B)
for every entry of U, its inverse, V, its inverse and S. Applying the output
framing theorem to their 4+4+16+16+8 entries gives at most 192(s+B+1)+277
bits. Both bounds are degree six in s. These are theorems about the existing
decomposition with integral inverses and UAV=S.

The 19 December weekly summary reported no change. The full weekly-review
output was unavailable. This step uses existing project lemmas. The next
growth problem is to bound the sum of exposed target widths across the actual
passes for variable dimensions by a single polynomial in the input length.
Uniform arithmetic, controller and serialization time, followed by composition
with the optimizer, remain separate obligations.

## Final pivot credit for variable-width two-row inputs (24 December 2026 Sydney)

Let s be the actual dense wire length, counting unary dimensions and all
framed signed entries. For the first stage write P for the absolute pivot
after the opening sweep pair and F for the absolute pivot at the controller's
stopping time, flooring both magnitudes at one. For every trailing bottom
entry x, `dense_isolate_tail_credit` proves F · bitLength(|x|) ≤ P · seedWidth(s).
For a zero opening pivot the controller stops immediately. For a live pivot
the existing repeated-pass minor credit bounds the width of the scaled entry;
its magnitude dominates |x| since the final pivot is nonzero.

For any two-row input with at least two columns, if P ≤ F · s, cancellation
bounds each trailing width by K = s · seedWidth(s). The actual second isolator
then pays at most K + s(17K+2), including the sweep over cleared zeros.
This degree-five bound allows large absolute pivots. Its hypothesis is on
the computed first stage. The next obstacle is the large-drop case P > F · s:
the retained credit alone can permit exponentially large widths there.
The general first-stage and total machine costs remain open.

Both optional exact-midpoint results were already checked by 4 December.
The 19 December weekly summary reported no change, and its full source
record was unavailable. The project's last recorded scope check (16 December
Sydney) found that [Ji v2](https://arxiv.org/html/2607.22524v2) requires
nonsingular square input and counts arithmetic leaves. The new proof uses
only existing Lean results.

## Repeated charges at one target (26 December 2026 Sydney)

The first open step is to bound the sum of `exposedCharge` at the actual
stopping time of each isolation, in the original wire length, and carry the
bound between stages. The corresponding multiplier theorem asks for a single
polynomial P such that
`budget (decomposeTrace A) ≤ P.eval (encode A).length` for every dense input A.
The input pays for two unary dimensions and every signed, framed binary entry.
The output contract includes both integral maps, both inverses and the
rectangular diagonal matrix. The following bound concerns one summand of the
perpendicular arm of the first isolation on a signed two-row matrix.

Fix a trailing column with d earlier targets in sweep order. Let s be the
complete input length, W = 81s³+20s²+9s+1, and t the number of pairs the
controller executes **after** the opening pair. The opening midpoint exposes
at most 19s+1 magnitude bits at this target. At subsequent midpoint j, with
j starting at zero, the target width is at most W·choose(j+d,d). In a cleared
pass, its scaled minor inherits at most its own incoming width and the widths
of the earlier targets. Summing the earlier allowances gives Pascal's
recurrence. This argument works for any number of later columns and any
pivot loss.

At each visit the sweep's charge allowance is 17 times the target width plus
one. Summing to the actual stopping time gives

    17 (19s+1 + W·choose(t+d,d+1)) + (t+1).

For the first target the coefficient of W is t. For the second it is
t(t+1)/2. When the opening pivot is zero the controller stops with t=0,
and the later term vanishes. Since t ≤ s, the checked original-wire bound is
17(19s+1 + W·(s+d)^(d+1)) + s+1. For fixed d its degree is d+4.
Allowing d and t to grow together can give a binomial coefficient exponential
in their sum. This bounds the exposed-width allowance from above and gives
no lower bound on the controller's actual work.

The checked declarations are `SmithTargetExposure.midpoint_target_width`,
`dense_isolate_target_charge` and `dense_isolate_target_charge_wire`.
The next question is which earlier nondividing visits can actually transmit
a width repeatedly to later targets across passes. Exact visits preserve the
pivot minor against an untouched target. Tracking the visits that can change
that minor could sharpen the binomial allowance. Global width bounds,
encoded-machine time and optimizer composition remain open.

The 19 December weekly summary was accessible through the project record.
The full weekly source record was unavailable. On 26 December Sydney we
rechecked Theorem 2.1 and §6.2 of Ji v2, dated 1 August 2026. The theorem
assumes square integer input with nonzero determinant. It bounds the five
encoded outputs and its algorithm's charged arithmetic primitives. Indexing,
decoding and serialization lie outside that cost. The paper therefore supplies
neither a bound for this controller on rectangular inputs nor a timed machine
for the thesis. [Ji, arXiv:2607.22524v2](https://arxiv.org/html/2607.22524v2)

This was a source check only. The Lean proof above uses the project's checked
transfer lemmas and mathlib's binomial identities.

## Divisibility at the midpoint (27 December 2026 Sydney)

Consider a two-row state with a nonzero top-left pivot and zeros to its
right. Let M be the actual midpoint after clearing the first column. Write
D(i) for the absolute value of the product of the top-left pivot and bottom
entry in column i, evaluated at the indicated state. For any trailing i,
`SmithOutsideMinor.cross_scaledTail_midpoint` bounds D(i) after the complete
pair by its incoming value times a product over columns before i in sweep
order. Each factor is one if M[0,0] divides M[0,t], and |M[0,t]| otherwise.
Every intermediate pivot divides the opening pivot. Thus an opening-divisible
entry is still divisible when visited, and the exact reducer fixes the
pivot's minor with the untouched column. An initially nondivisible entry
can become divisible later. The new product can still overcharge such a visit.

The original input is the existing dimensioned dense binary matrix encoding.
This theorem measures one pass on the transformed matrix. To bound cumulative
charge in original bits, the widths of the surviving factors must be controlled
across passes, uniformly in the target position. Neither that invariant nor
the cost of computing divisibility tests on a machine is supplied here.

The handoff dates the latest weekly literature review to 26 December. Its full
text was unavailable in the checkout. The repository records a 26 December
source check of Ji v2 (1 August 2026), Theorem 2.1 and §6.2. Its nonsingular
square hypothesis and arithmetic cost model leave the rectangular encoded
machine target open. The proof above uses existing Lean reducer identities.
[Ji v2](https://arxiv.org/html/2607.22524v2)

## Counting actual nondivisible factors (28 December 2026 Sydney)

For a two-row state with nonzero top-left pivot and cleared top row to its
right, split the controller's active columns as `xs ++ i :: ys`. Let M
be the midpoint after the column sweep, and let c bound |M[0,t]| for t in
xs with M[0,0] not dividing M[0,t]. If v counts nondivisibility at the
actual visits of xs in the transposed midpoint, Lean proves

    scaledTail (cross Q 0) i ≤ scaledTail Q i * c ^ v.

The sweep induction fixes rows outside the current pair. Exact visits
preserve the pivot minor. A mixed visit multiplies its magnitude by at most
c because the earlier target has zero minor against the untouched target.
Every later pivot divides the opening pivot, so any actual failure was also
an opening failure. This explains both the hypothesis on c and the use of
the actual count in the exponent. The count already has a telescoping
pivot-width credit. For the first unfinished obligation, the remaining
quantity is the sum across passes of v times the binary width of the cap
(or a sharper sum using individual mixed-visit widths). A fixed-degree
original-input bound for this quantity would control this source of minor
growth. The target includes all signed rectangular and empty inputs and
all five encoded output matrices. This proof concerns one restricted pass.

The latest thesis-specific weekly summary identified in TODO.md is
19 December. The 26 December weekly update supplied to this run concerned
other projects. Its full thesis review was unavailable. The existing thesis
source check accessed Ji v2 (1 August 2026) on 26 December. Theorem 2.1
assumes a nonsingular square input, and §6.2 counts arithmetic leaves. Its
proof concerns a different algorithm and does not supply this pass invariant.
No external theorem or numerical replay is used in the new proof.
[Ji v2](https://arxiv.org/html/2607.22524v2)

## Quotients at actual mixed visits (29 December 2026 Sydney)

The first unfinished obligation is a single polynomial P over the naturals
such that every dense integer input A satisfies
`budget (decomposeTrace A) ≤ P.eval (encode A).length`.
The encoding charges unary dimensions and framed signed binary entries.
The global contract includes rectangular and empty inputs and five dense
outputs, including both inverse maps.

For a parallel prefix and an untouched target, write D for its minor with
the current pivot row. An exact visit preserves D. At a mixed visit with
target entry b and new pivot magnitude g, the checked coordinate estimate
gives g |D'| ≤ |b| |D|. Since g is the gcd of the two incoming magnitudes,
g divides |b|. Thus |D'| ≤ (|b|/g) |D|, with exact natural division.
`mixedGain` multiplies these quotients along the controller's actual prefix.
`sweep_parallel_minor_gain` bounds the minor by its opening magnitude times
this product. `cross_scaledTail_gain` transfers the bound to a full two-row
pass starting with a cleared top row and nonzero pivot. The empty prefix has
product one. The open invariant is a polynomial bound in original input
bits for the accumulated binary widths of these products through repeated
passes and pivot changes. Uniform arithmetic, scanning, output and optimizer
composition still require separate arguments.

Both optional second-pivot candidates were retired by 4 December. The
19 December weekly summary and the 26 December source check remain the
latest thesis-specific handoff located. The full December review was
unavailable. Ji v2 (1 August 2026), Theorem 2.1 and §6.2, assumes a
nonsingular square input and counts arithmetic leaves. This increment uses
the project's reducer identities. [Ji v2, accessed in the 26 December
source check](https://arxiv.org/html/2607.22524v2).

## Certifying the max objective directly (30 December 2026 Sydney)

The tracked statement in thesis-statements/complexity-regimes.tex at thesis
2c6418b asks for the optimum and a rational optimizer for rational rectangular
data, with fixed or input prime. No separate polynomial Smith assertion was
found in the tracked extracts. Later thesis wording remains unverified.
MaxObjective proves rational attainment. MaxObjectiveSmith gives a formula
conditional on a weak decomposition. The missing result is a total uniform
polynomial-time construction of both encoded outputs.

The latest local weekly checkpoint is 13 November and the latest summary
located is 19 December. The full December review was unavailable. Targeted
primary-source abstract checks on 30 December inform this route comparison.

* The integer trace preserves unimodularity and handles empty shapes. Its
  global prefix growth and the machine producing five matrices remain open.
  Preserve that stronger task separately. Both second-pivot candidates were
  already retired.
* [Ji v2, 1 August 2026](https://arxiv.org/abs/2607.22524v2) reports a Lean
  proof for nonsingular square integer matrices. The earlier §6.2 review
  identifies arithmetic bit charges. Neither arbitrary rank nor uniform
  encoded runtime follows. Canonical divisibility is unnecessary here.
* [Bodirsky–Fehm, MFCS 2025](https://doi.org/10.4230/LIPIcs.MFCS.2025.25)
  prove polynomial feasibility for linear equations with lower valuation
  bounds. A fixed threshold fits by introducing residual variables. This
  alone supplies neither the optimal threshold nor a checked optimizer.

Prefer testing direct rational elimination next. MaxObjective.checkDual_sound
proves that acceptance of β,w implies global optimality over Q_p and value
|w·b|_p. The checker tests wA = 0, each |w_i|_p ≤ 1 and each residual norm
≤ |w·b|_p. The ultrametric triangle inequality supplies the reverse bound for
every competitor. Zero w suffices for exact fit, including empty row sets.
No rank condition enters. This proves soundness only.

Candidate construction: choose a nonzero pivot of minimum valuation in an
active column. Each elimination multiplier then has norm at most one, so the
row shear and its inverse should preserve the sup norm. Recurse on remaining
rows and columns, skipping zero columns. Lift a trailing witness by choosing
its pivot coordinate to cancel that column, and back-substitute to fit the
pivot row. Prove this lift first, including boundedness and unchanged pairing.
At zero rank choose a coordinate of maximal right-hand-side norm or zero for
empty data. This avoids constructing full transformation matrices.

Proposed wire contract charges both unary dimensions, framed binary p when
supplied, row-major A then b, and output value then β. Use Fraction.ofRat
and Fraction.encode (2 times numerator magnitude width plus 2 times denominator
width plus 3 bits per field), also charging w if emitted. The checker operates
on typed values. Still prove normalized intermediate and output bit bounds
(e.g. via ratios of minors for the augmented system and lifted witnesses),
valuation and rational operation costs, pivot scans, termination, serialization
and composition in the dependency's uniform machine model. No machine or
polynomial bound is inferred from Lean evaluation.

## One rational pivot (31 December 2026 Sydney)

The tracked thm:max-polytime (complexity-regimes.tex, thesis 2c6418b)
requires a rational optimizer and the optimum in polynomial time for fixed
or supplied prime. No later wording or independent polynomial Smith claim
was available in the extracts. MaxObjective.max_objective_rational_optimum_rhoMax
gives existence, MaxObjectiveSmith.rhoMax_rational_smith a conditional formula, and
checkDual_sound verifies both outputs given an accepted pair.

The full 26 December weekly review is absent here. Retain the 30 December
comparison and its dated source links above. The weak integer trace still
needs global growth control. Ji v2's square nonsingular arithmetic result
does not cover rectangular singular data or machine time. Bodirsky–Fehm's
feasibility result motivates the direct route but is no premise of this
proof. Continue direct elimination for the tracked objective and preserve
the independent integer unimodularity target.

MaxObjective.Pivot.checkDual_lift assumes a nonzero top-left entry a of
maximal p-adic norm in column zero (minimum valuation among nonzeros).
Subtract r_i = A[i,0]/a times row zero from each remaining augmented row,
then delete row and column zero. Given any accepted trailing pair x,w,
back solves row zero for the first coefficient and liftW prepends −w·r.
Each ratio has norm at most one, so the new witness coordinate does too.
The pairing identity applied to each column proves annihilation and applied
to b preserves the certified value. The residual identity preserves every
remaining error. This includes exact fits and arbitrary trailing dimensions
and ranks. No general row-isometry theorem is required.

Next implement the column scan and verified row permutation, with a zero
column branch. Still need the zero-rank base case, total recursion and
output composition. Keep the 30 December unary dimensions, framed binary
prime and normalized Fraction encoding for input, value and coefficients.
The typed functions give no encoded cost. In particular prove polynomial
widths for augmented entries, back substitution and lifted weights across
all pivots, then bound actual binary operations and uniform machine time.

## Selecting the pivot (1 January 2027 Sydney)

The tracked thm:max-polytime at 2c6418b still maps to rational attainment
and checkDual_sound, with construction and encoded time open. No independent
Smith runtime statement found in the extracts. Later wording unverified.
Used the 19 December summary and 13 November checkpoint. Full 26 December
review unavailable. Retain the [Ji v2](https://arxiv.org/abs/2607.22524v2)
and [Bodirsky–Fehm](https://doi.org/10.4230/LIPIcs.MFCS.2025.25)
abstract checks of 30 December above. Square nonsingular arithmetic and
threshold feasibility respectively leave gaps. The rectangular integer
trace still needs global growth bounds. Preserve its unimodularity goal
separately and continue the direct construction.

For positive dimensions exchange scans column zero by rational p-adic
norm, keeping the incumbent on ties. exchange_max bounds every entry by
the chosen norm. If the selected entry vanishes, exchange_zero proves the
whole column zero and checkDual_skip extends the reduced solution by zero.
Otherwise checkDual_selected applies the pivot lift after swapping rows
and pulls the witness back by the inverse permutation. No rank or nonzero
residual assumption is needed. Both branches decrease column count.

Next construct base pairs for empty rows and empty columns, recurse, and
compose with soundness. Retain unary dimensions, framed binary prime and
normalized Fraction inputs and outputs. A typed scan gives no TM2 cost.
Still bound intermediate bit lengths across elimination and both witness
lifts, then charge comparisons, arithmetic, traversal and serialization
on a uniform machine. The dependency's BinaryEquality kernel alone starts
with words already loaded and does not implement norm comparison.

## Total rational solver (2 January 2027 Sydney)

At thesis snapshot 2c6418b, complexity-regimes.tex asks for the value
and a rational optimizer for fixed or supplied prime. No separate Smith
runtime claim was found in the extracts. Later wording is unverified.
Use the 19 December summary and 13 November checkpoint. The full 26 December
review was unavailable. The 30 December source checks linked above still
apply. Ji v2 covers nonsingular square arithmetic, Bodirsky–Fehm (MFCS 2025)
threshold feasibility. Neither supplies this general optimizer with checked
machine costs. Keep the rectangular unimodular trace separate since its
global growth remains open. This proof uses only local checked results.

Pivot.certified returns coefficients and weights passing checkDual. With no
rows both are zero. With no columns a unit vector selects a largest observation
by p-adic norm. Otherwise both reduction branches remove one column.
Pivot.solve_spec proves the coefficients minimize supResidual over all p-adic
competitors and the rational norm of the weighted response equals rhoMax,
including exact fits.

Next express each surviving augmented entry as a bordered minor divided by
the selected minor after clearing denominators. Track row swaps and skipped
columns. Also bound back substitution and witness lifting. Unary dimensions,
framed binary prime and normalized Fraction data and outputs still require a
uniform implementation charging traversal, arithmetic and serialization.
Function-valued matrices can recompute entries. Use stored tables with a
proved correspondence before counting operations. The dependency's
BinaryEqualityMachine compares loaded words only.
