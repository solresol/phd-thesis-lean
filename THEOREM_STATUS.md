# Thesis theorem formalisation status

Audited against the active thesis checkout and the copied statements at thesis
commit `2c6418bcf9643fc6e039237f0f59ace14b2557fc` on 24 July 2026.

“Complete” means that the mathematical content has a checked Lean declaration,
the project contains no `sorry` or `admit`, and the correspondence has been
reviewed. “Partial” means that the semantic reduction is checked but a
complexity or encoding claim in the LaTeX statement is not. “Pending” means
that no statement-faithful Lean theorem is currently present.

## Next algorithmic ingredient

**2 January 2027 Sydney.** `thm:max-polytime` remains Partial.
`MaxObjective.Pivot.certified` constructs an accepted pair for every shape.
`solve_spec` proves optimality over the completion and the returned value.
Global rational width bounds and a uniform polynomial-time implementation
on encoded inputs and outputs remain open.

**1 January 2027 Sydney.** `thm:max-polytime` remains Partial.
`MaxObjective.Pivot.exchange_max` verifies the scan. `checkDual_selected`
transports the certificate through row exchange and elimination, while
`exchange_zero` and `checkDual_skip` handle a vanishing column. Base cases,
recursion, output composition and polynomial encoded runtime remain open.

**31 December 2026 Sydney.** `thm:max-polytime` remains Partial.
`MaxObjective.Pivot.checkDual_lift` constructs an accepted pair from a
trailing pair when the top-left pivot is nonzero and has maximal norm in
its column. Pivot selection, zero columns, base cases, recursion, global
bit bounds and uniform machine runtime remain open.

**30 December 2026 Sydney.** `thm:max-polytime` remains Partial.
`MaxObjective.checkDual_sound` certifies both the rational value and global
optimality of an accepted rational candidate against all p-adic competitors,
including rectangular and empty cases. Constructing certificates and proving
uniform polynomial encoded cost remain open. The tracked statement requires
the optimizer and value. Smith decomposition is one sufficient route.


On 28 December (Sydney), `SmithOutsideMinor.cross_scaledTail_mixedVisits`
bounded one cleared two-row pass by the incoming scaled minor times
`c ^ v`. Here `c` bounds the magnitudes of opening-nondivisible earlier
midpoint entries, and `v` counts the earlier targets still nondivisible at
their actual visit. The existing pivot-width credit bounds this count. A
fixed-degree bound on the cumulative bit widths and a uniform machine for
`thm:max-polytime` remain open.

On 27 December, `SmithOutsideMinor.cross_scaledTail_midpoint` sharpened the one-pass bound on a trailing two-row minor. A midpoint entry divisible by the midpoint pivot contributes a factor of one. The cumulative width of the remaining entries over repeated passes remains open, and `thm:max-polytime` stays Partial.

The checked rectangular counterexample in `SmithOriginalMinorObstruction` has every original minor bounded in magnitude by 10 and a completed-pair entry of magnitude 20. A polynomial bound on the binary widths of all trace prefixes remains open.

`SmithMultiplierBudget.polynomial_budget_iff` proves that the open prefix bound is equivalent to a polynomial bound on the sum of one plus the binary magnitude length of each multiplier in the computed trace. A witness polynomial for either side is still missing.

For one sweep down a column, `SmithMultiplierBudget.sweepRows_budget` bounds the actual multiplier charges plus the final pivot width by the starting pivot width plus the sum of 17 times each listed incoming target width plus one per visit. For a column sweep from the original dense matrix, `initial_column_budget` charges at most 18L for L input bits. At the turn, `initial_turn_width` bounds the sum of the active target widths in any row by the number of targets times (19L+1). Across all passes of one isolation, `isolate_budget_credit` charges the starting pivot once and retains the final pivot credit. The cumulative widths of the transformed nonpivot targets and transfers between diagonal stages still need original-input bounds. On a two-row family of wire length 9n+17 the first turn exposes exactly n(n+1) magnitude bits. `SmithExposureLower.no_linear_turn_bound` rules out a linear allowance for these exposures. On the same family, `SmithExposureLower.first_cross_budget` gives the exact multiplier charge n²+3n+17. The perpendicular sweep contributes n(n+2), so a linear allowance also fails for the actual emitted multiplier bits.

For any signed two-row input and a trailing column with d earlier targets,
`SmithTargetExposure.dense_isolate_target_charge_wire` bounds the sum of that
target's perpendicular charges over the entire first isolation. For s original
bits the degree is d+4, independent of all later columns. A single polynomial
for variable target position remains open.

At any initially nonzero pivot, `SmithMinorFamily.mixedCrossVisits_credit`
charges all nondividing target visits, across both sweep directions and any
number of passes, to the starting pivot width minus its ending width.
`dense_mixed_isolate_visits` specializes this to the controller's actual
stopping time on dense input. Each visit counts once regardless of target
size. For pivot magnitude 2d and target magnitude (2k+1)d with d,k positive,
`SmithMultiplierBudget.halving_visit_budget` gives an exact cost of size(k)+23
for one visit.
For one sweep with nonzero pivot of width w and incoming column widths at most c,
`SmithMinorFamily.mixedBudget_le` bounds the multiplier bits spent on those
visits by w(17c+2), independently of the number of exact visits. Across turns,
c measures the transformed column or row. The global multiplier budget and machine runtime remain open.

On a two-row family, the first column sweep copies one odd factor into all
n targets of the perpendicular sweep. Each target halves the pivot and costs
b+24 multiplier bits. `SmithMixedLower.perpendicular_mixed_budget` gives
n(b+24) for both these visits and the complete perpendicular trace.
`SmithMixedLower.input_length` gives the exact original
wire length n²+10n+2b+19. Setting b=n² proves in `no_linear_mixed_budget`
that the nondividing visits alone exceed any fixed multiple of the input
length. The theorem concerns the multiplier charges of one computed sweep.

For two rows and at least one column, `SmithMinorFamily.twoRow_column_numerator`
identifies pivot times bottom entry with the original two-column determinant
even when the first reducer uses Euclidean steps. If the midpoint pivot divides
its whole row, `twoRow_cross_numerator` preserves the same identity through
the perpendicular sweep. These signed identities include zero pivots without
division. With a nonzero midpoint pivot, `twoRow_cross_trailing_width` bounds the total
bottom-tail width by B = (N−1)(1+h₀) + H−h₀, where N is the column count,
H is the sum of all original magnitude widths, and h₀ is the first-column
contribution. Under the same row divisibility assumption and N ≥ 2,
`twoRow_second_isolate_budget` bounds the second isolator's computed multiplier
charge by 18B + 2N. The global encoded-bit bound for `thm:max-polytime` remains open.

For two rows with first midpoint pivot 1 and leading two-column determinant 1,
`SmithMinorFamily.twoRow_unit_second_cross_budget` computes the charge of the
second pivot's first sweep pair directly from the original two-column minors.
For `secondPivotFamily`, `secondPivotFamily_budget` gives n(b+2) and
`secondPivotFamily_input_length` gives 7n+2b+20. Taking b=n forces quadratic
charge at this later pivot. This equality covers the seeding pair of the
second isolator. Its subsequent zero-clearing pass has its own charge.

For an arbitrary square input, `SmithMinorFamily.square_isolate_det_transfer`
proves that the first isolated pivot times the remaining block's determinant
equals the original signed determinant. The controller may descend through
several passes. In dimension two, `twoByTwo_isolate_trailing_width` bounds the
remaining entry by one bit plus the larger sum of widths in the two determinant
products, provided the final pivot is nonzero. For a 2×6 input with a
nondividing midpoint pivot, `mixed_tail_exceeds_exact_allowance` gives 56
trailing bits against the earlier allowance of 31. Paying for growth across
columns in the general rectangular case remains open.

For a 2×2 integer input of encoded length s, set B = (s+1)(36(2s+1)+2).
`SmithTwoByTwoBudget.decompose_budget` bounds the complete computed multiplier
charge by B, with zero pivots, arbitrary signs and all ranks allowed. At each
sweep boundary the four entries and the sum of the two absolute determinant
products share one original-input bound. `decompose_prefix_bound` bounds the
magnitude of every entry of all five matrices at every addition prefix by
2^(s+B). `decompose_output_length` bounds the complete framed output by
80(s+B+1)+145 bits. The proof of this bound uses both dimensions being two.

For any two-row input with at least three columns, let s be its full encoded
length and W = 81s³ + 20s² + 9s + 1. At the end of the first isolator,
the first two trailing bottom entries use at most W and (s+1)W magnitude
bits. This covers arbitrary signs, rank and seeding pivots.
On signed 2×4 inputs, including singular inputs and zero seeds,
`SmithOutsideMinor.twoByFour_second_isolate_budget` bounds the complete second
isolator by W + 17(s+1)W + 17(s+1)²W + 4, independently of the first-column gcd.
For a later first-stage pass with a cleared top row and a nonzero pivot,
`SmithOutsideMinor.twoByFour_cross_lower` bounds the outgoing lower pivot
entry by the three incoming pivot minors. `twoByFour_cleared_passes_budget`
sums the multiplier charge over every subsequent cleared pass, with an explicit
polynomial allowance in the seed widths and pass count. For any valid pivot on an original dense input,
`SmithMultiplierBudget.initial_cross_budget_credit` charges the unrestricted opening
pair and its outgoing pivot width. At the first pivot of a 2×4 matrix this
is at most 987s+54. For K = (s+2)²W+2, the complete first-stage charge is at most
987s+54+s(68K+4) (`SmithOutsideMinor.twoByFour_first_isolate_budget`).
A zero seed ends the first isolator after the opening pair. Adding the two stage
charges gives B = `twoByFourBudgetBound s`. The complete five-matrix output
uses at most 192(s+B+1)+277 bits (`twoByFour_decompose_output_length`).

On 2×3 inputs the second isolator therefore costs at most (17s+18)W+2
multiplier bits, including the controller's zero-clearing pass when executed
(`SmithOutsideMinor.twoByThree_second_isolate_budget`). With K = (s+2)W+1, the first isolator costs at most
664s+37+s(51K+3). Adding both gives the complete 2×3 trace bound
(`SmithOutsideMinor.twoByThree_decompose_budget`).
For each subsequent sweep pair starting with a cleared top row and a nonzero
pivot, `SmithOutsideMinor.twoByThree_cross_lower` bounds the lower pivot
entry by max(1,D₂)D₁+D₂, where D₁ and D₂ are the incoming absolute pivot
minors. This also covers divisible and zero targets.

For two rows and any N ≥ 2 columns, set p to the signed pivot after the first
sweep pair and K = max(1,|p|)W. Every trailing bottom field after the first
isolation has magnitude width at most K. The complete second isolator costs
at most K + N(17K+2) multiplier bits. If the positive gcd of the two original
first-column entries is at most s, then K ≤ sW and N ≤ s. This gives a
degree-five second-stage bound even when a perpendicular visit changes the
pivot (`SmithTailCredit.second_isolate_budget_of_small_gcd`). The unrestricted
allowance depends on the numerical value of the seed pivot, which can be
exponential in its encoded width. A checked 2×3 example rules out directly
substituting pivot width in this one-pass nonincrease argument
(`SmithPivotWidthObstruction.cleared_pass_increases_credit`).

For the first cross of any two-row matrix with at least one column,
`SmithMinorFamily.twoRow_mixed_cross_trailing_width` bounds the bottom-tail
width by a sum over visits. Each term uses the incoming target column and
the pivot column immediately before that target is reduced. It covers every
midpoint, including zero and nondividing pivots. The sum can charge the same
wide pivot at several visits. Bounding cumulative exposure across passes and
diagonal stages by a polynomial in the original wire length remains open.

`thm:max-polytime` remains **Partial**: the optimizer formula still receives an
integer decomposition and inverse identities as hypotheses. The active plan is
[polynomial-bit-complexity Smith decomposition](docs/smith-complexity-plan.md).
`SmithRowOperations.lean` now checks one local primitive: row addition equals
mathlib transvection multiplication, is reversible for distinct rows, and has
uniform-height and power-of-two coefficient bounds. Its four declarations audit
with only `propext`, `Classical.choice` and `Quot.sound` (some use a subset).
`SmithEncoding.lean` also supplies a finite executable dense integer-matrix
record and checked canonical Boolean encoding: unary dimensions, row-major
signed binary entries, exact entry count and complete-input checking. Its
`decode_encode` and `encode_of_decode` establish round-trip and accepted-input
canonicality. `encode_length` charges both dimension headers and every sign,
separator and magnitude bit; `accepted_dimensions_le_length` covers empty and
rectangular inputs. `encode_length_le_of_entry_bits` bounds serialization only
**given** a binary-magnitude bound, without asserting that an algorithm maintains
one. The twelve audited declarations use only `propext`, `Classical.choice` and
`Quot.sound` (some use a subset).

`SmithDecomposition.lean` now adds a finite output record with all four integral
transformations/inverses and the rectangular diagonal matrix, an executable
supplied-output checker, and separate canonical Smith conditions.
`Valid.maxHypotheses` and `rhoMax_of_valid` project the weak contract into the
existing rational max formula. The five framed matrix serializations include
all inverse entries and dimension headers; `encode_length_le_of_input_bits`
bounds their total by `2*(5s+10+2s²*(2b+2))+5`, conditional on every stored
coefficient having binary magnitude length at most `b`. This is not an
algorithmic output-growth bound. Its nine audited declarations use only
`propext`, `Classical.choice` and `Quot.sound` (or subsets). The combined output
decoder, global growth bound and uniform machine remain absent. A terminating
construction of the weak contract is now supplied by `SmithDiagonalization.lean`
below.
`SmithTrace.lean` constructs all five stored matrices by interpreting finite
row/column addition traces. `step_invariant`, `run_invariant` and
`execute_equivalence` prove both integral inverse directions and `U*A*V=S`;
`pack_matrix` checks that materializing entries preserves their matrix values.
`execute_valid_of_diagonal` supplies `Valid` only when the computed output is
diagonal. `executeDense` accepts the existing runtime-dimension dense input;
the additional trace is not computed from that input alone. The nine audited
declarations use only `propext`, `Classical.choice`, `Quot.sound` (or subsets).
This is an execution invariant, not diagonalizing trace selection, a bound on
intermediate or output coefficients, or a uniform machine implementation.
`SmithPivot.lean` now selects a terminating addition trace for a pair of rows
at a supplied column. `gcdTrace_correct` proves the second entry becomes zero,
the first has magnitude equal to the original gcd, and outside rows are fixed.
`gcdTrace_preserves_zero` also preserves common zero columns of the selected
rows. The recursion uses truncating division and strict natural remainder
descent, rather than the potentially slow signed-swap/Euclidean-division
variant. `pivotDense_correct`, `pivotDense_equivalence` and
`pivotDense_preserves_zero` connect this computation to the existing dense
storage and all five integral identities. The eleven audited declarations use
only `propext`, `Classical.choice`, `Quot.sound` or subsets. No pivot sign
normalization, full diagonalizing controller, logarithmic step bound, global
coefficient bound or uniform machine cost is claimed.
`SmithColumn.lean` computes a complete active-column sweep from the updated
matrix, selecting every row below a runtime diagonal position. `sweep_clears`
preserves previously cleared entries as well as clearing every visited nonpivot
row. `clearColumn_prefix` fixes earlier rows and columns **provided all active
rows were zero in the earlier columns**. `clearColumn_next_zero` advances the
zero lower-left block boundary. `clearColumn_of_missing` supplies the
total rectangular/empty base cases. `clearColumnDense_equivalence`,
`clearColumnDense_clears` and `clearColumnDense_prefix` connect the controller to
all five stored matrices and their integral identities.
`clearColumnDense_valid_of_cols_le_one` meets the weak `Valid` contract for
inputs with at most one column; it makes no canonical sign claim. The sixteen
audited declarations use only `propext`, `Classical.choice`, `Quot.sound` or
subsets. This is one executable controller pass, without a general alternating
row/column diagonalizer, coefficient bound, operation count or machine witness.
`SmithReduction.lean` adds a divisibility-aware pair reduction: exact division
clears the target while fixing the entire pivot row; otherwise a nonzero pivot
strictly decreases in magnitude (`reduceRows_strict`, `reduceRows_progress`).
Transposition retains all five integral identities, and
`reduceCols_clear_or_descend` proves that disturbing a cleared pivot column
requires strict pivot descent. Common zeros and outside rows/columns are
preserved. Total runtime-indexed row/column wrappers are no-ops at missing or
equal indices, including empty shapes; `reduceDense_equivalence` connects them
to the existing dense output. A kernel-checked two-pass matrix cycle exhibits
the failure of unmodified alternating gcd sweeps. The twenty audited declarations
use only `propext`, `Classical.choice`, `Quot.sound` or subsets. This is a local
progress alternative, without a full active-block controller, a polynomial
descent-count bound, global coefficient bounds or a machine implementation.
`SmithSweep.lean` lifts that alternative across complete finite sweeps.
`sweepRows_progress` proves that the entire pivot row is fixed or a nonzero
pivot strictly decreases; `sweepRows_nonzero_le` prevents subsequent pair
reductions from undoing that decrease. `cross_isolated_or_descend` proves that
an active-column pass followed by an active-row pass either clears both active
arms of the pivot or strictly decreases its original nonzero magnitude.
`cross_prefix` protects earlier rows and columns under the two zero-block
hypotheses, without a nonzero-pivot assumption. The runtime-indexed passes are
no-ops at missing positions, and `crossDense_equivalence` proves all five
integral identities for the computed stored result, including empty shapes.
`crossDense_isolated_or_descend` and `crossDense_prefix` transfer the two
controller claims to that same result. The thirty audited declarations use
only `propext`, `Classical.choice`, `Quot.sound` or subsets. A zero pivot is
processed by the total functions but is outside the nonzero descent claim.
The sweep increment supplies no recursive pivot-isolation/diagonalization
controller, polynomial descent count, global width bound or uniform machine.
`SmithIsolation.lean` now supplies the recursive **single-position** controller.
`sweepRows_eq_of_zero` proves that a sweep ending with a zero pivot was idle
on all five matrices; `cross_isolated_of_zero` therefore covers the zero outcome
of a seeding pass. `isolateNonzero` then repeats complete passes by strict
numeric-magnitude descent until both arms are clear. `isolate_isolated` has no
nonzero, rank or square hypothesis; `isolate_of_missing` handles missing/empty
positions. `isolate_invariant` preserves all integral inverse identities and
`U*A*V=S`, while `isolate_prefix` protects completed rows/columns under the two
zero-block hypotheses. `isolate_next_zero` advances both block boundaries,
even for an isolated zero with a nonzero trailing block. `isolateDense` stores
all five matrices in the existing encoding, and its equivalence, isolation and
prefix theorems refer to that computed result. The eighteen recorded axiom
audits use only `propext`, `Classical.choice`, `Quot.sound` or subsets. The
unmeasured seeding pass may increase a zero pivot, so descent is claimed only
after it; no bit-polynomial iteration or width bound follows. The recursion over
all diagonal positions is now completed by `SmithDiagonalization.lean`.

`SmithDiagonalization.decompose` computes all five dense output matrices from
the input alone. `isolate_prefix_succ` advances the invariant that every
off-diagonal entry touching a completed position is zero. `finish` recurses
through `min m n` positions; `finish_invariant` and `finish_diagonal` prove all
integral inverse identities, `U*A*V=S` and rectangular diagonality.
`decompose_valid` therefore establishes the full weak contract for every `Dense`
input, without a supplied trace, nonzero pivot, rank or square hypothesis.
`decompose_check` proves acceptance by the existing checker.
`decompose_of_empty` fixes the complete initial state in both empty orientations.
The eleven new declarations audit with only `propext`, `Classical.choice`,
`Quot.sound` or subsets. Finite evaluator regressions are separate evidence,
not the justification for the universal correctness theorem.

This completes a terminating weak integer diagonalizer. Canonical signs, zero
ordering and successive divisibility are not claimed. The unchanged output
bound still assumes a bound on every entry of all five matrices; there is no
global coefficient bound, polynomial operation count or encoded-machine runtime
theorem. Full optimizer composition remains open. The headline completion counts below
are unchanged, and the all-different CSP corollary stays complete.

`SmithIsolationCount.lean` now bounds one isolation's semantic sweep-pair count
by `s+1`, where `s` is that isolation input's complete dense encoded length.
`cross_pivot_dvd` and `cross_failure_halves` strengthen strict numeric descent
to proper-divisor halving. `nonzeroPasses_le_size` gives one pair per pivot
magnitude bit after seeding. `cross_pivot_le` bounds the seed pivot by the
incoming matrix height, even when initially zero; this yields
`isolationPasses_le_input_length` for arbitrary runtime positions and singular,
rectangular or empty inputs. `isolationPasses_replay` and
`isolate_eq_bounded_crosses` identify the exact existing result, including all
integral maps and inverses. This counts recurrence transitions, without a cost
for their tests, pairwise arithmetic, Lean evaluation or machine execution.
Later diagonal stages have transformed inputs: their encoded lengths are not
yet polynomially bounded in the original input. Global widths of all five
matrices, complete arithmetic counts, uniform machines and optimizer composition
therefore remain open; `thm:max-polytime` stays Partial.

`SmithPivotBounds.lean` bounds the actual internal Euclidean addition trace.
`gcdTrace_length_le` gives at most `8 * natAbs(b).size` additions, and
`gcdTrace_coefficient_le` bounds every multiplier by the incoming pair's common
height (at least one). `gcdTrace_prefix_pow_bound` includes the temporary signed
swap additions and all entries of `S,U,Uinv,V,Vinv`. For one pivot from a dense
input of complete encoded length `s`, `pivot_prefix_bound` bounds every prefix
magnitude by `2^(8s²+9s)`. `pivotDense_output_length_le` and
`reduceDense_output_length_le` bound all five framed output matrices by
`64s⁴+72s³+16s²+10s+25` bits. The latter includes both reduction orientations,
divisible and zero branches, missing indices and empty shapes. The twenty-one
public declarations audit with only `propext`, `Classical.choice`, `Quot.sound`
or subsets. These are local bounds and a semantic addition count, with no
arithmetic-machine or traversal/serialization runtime theorem. Repeated local
width bounds still compound; no polynomial global invariant through a whole
isolation or all diagonal stages is supplied. Headline status stays Partial.

`SmithSweepBounds.lean` extends those local bounds to one complete
divisibility-aware column/row sweep pair. `sweepRows_prefix_pow_bound` uses
the preserved selected-column height to bound all five matrices by
`2^(d+length(rows)*8c(c+1))`, including temporary signed swaps, repeated targets
and zero pivots. `crossTrace_run` replays the existing `cross` on the entire
five-matrix state. For complete dense input length `s`, put
`W=s+8s²(s+1)` and `C=W+8s(W+1)(W+2)`.
`crossTrace_input_prefix_bound` bounds every actual addition prefix by `2^C`;
`crossAdditions_le_input_length` bounds its semantic length by
`8s²+8s(W+1)`. `crossDense_output_length_le` bounds all five framed matrix
encodings by `2*(5s+10+2s²*(2(C+1)+2))+5`. These are degree-seven widths,
degree-four addition counts and degree-nine output size, retaining signs,
dimensions and both inverse matrices for arbitrary singular rectangles and
empty inputs. The 34 public declarations audit with only `propext`,
`Classical.choice`, `Quot.sound` or subsets. No quotient, arithmetic, traversal,
trace-construction or serialization machine cost is assigned. Iterating the
degree-seven width update over a bit-bounded number of pairs does not yield
a polynomial global bound. Polynomial widths through full isolation and all
diagonal stages, uniform machine runtime and final optimizer composition
therefore remain open; `thm:max-polytime` stays Partial.

`SmithForwardBounds.lean` reduces the required global size invariant to the
two forward transformations, conditionally. `inverse_entry_natAbs_eq_adjugate`
uses an integral left inverse to identify its entry magnitudes with cofactors;
`inverse_natAbs_le_pow` reuses the existing determinant bound to give
`|(Uinv)ij| <= 2^(m*(d+size(m)))` when `|Uij| <= 2^d`, and likewise for `V`.
For original complete dense input length `s`, `bounded_of_input_forward` proves
all five matrices have magnitudes at most `2^B`, where
`B=(s+2)*(d+s+1)`, from the two forward bounds and the existing integral
state invariant. `trace_prefix_bound` applies to any actual addition prefix,
including an unfinished signed swap; `output_length_le_of_forward` gives the
full framed output bound `2*(5s+10+2s²*(2(B+1)+2))+5`.
These implications preserve arbitrary singular/rectangular and empty shapes.
The hypotheses on `U,V` have not been established uniformly across repeated
sweep pairs and diagonal stages. No global polynomial, new algorithm, machine
runtime or optimizer composition is inferred; `thm:max-polytime` stays Partial.

`SmithTraceCount.lean` reifies the entire existing diagonalizer's selected row
and column additions. `decomposeTrace_result` proves exact equality with all
five computed matrices; `decomposeTrace_valid` has no width premise. For a
positive common transformed-entry width `b` at **every addition prefix**,
`decomposeTrace_length_le_of_width` bounds the semantic row/column addition
count by `8s²b(b+1)`, where `s` is the complete original dense input length.
`decomposeTrace_length_le_of_forward` gives `8s²(B+1)(B+2)`, with
`B=(s+2)*(d+s+1)`, assuming the two forward transformations have magnitude at
most `2^d` uniformly through the computed trace. These width assumptions are
still open, and no global polynomial `d=P(s)` is supplied. Rectangular,
singular, zero-pivot and empty cases are retained. All 23 new declarations
audit with only standard axioms. The count charges elementary matrix additions,
not their scalar implementation, division, traversal, trace construction,
serialization or uniform-machine execution. The headline remains Partial.

`SmithPivotMinors.lean` now proves exact determinantal numerators for the existing
pair reducer. At every addition prefix of `gcdTrace`, both selected `S,S` minors
and mixed `S,U` minors are fixed, including unfinished swaps. For row reduction
from selected entries `a=S[r,j]`, `b=S[s,j]`, let `g` be the **signed resulting
pivot**, `R=reduceRows Q r s h j`. Then
`g*R.S[s,l]=a*Q.S[s,l]-b*Q.S[r,l]` and
`g*R.U[s,c]=a*Q.U[s,c]-b*Q.U[r,c]`. The transposed theorem covers `S,V` for
column reduction. Both zero entries and the exact-division shortcut are included.
The gcd-scaled magnitude bounds yield target heights `2HK` in `S` and `2HF`
in `U` for a nonzero selected pair with selected height `H`, source-row height
`K`, and source-map height `F`. From identity maps the target's forward
coefficients have magnitude at most `2^s` and at most `s+1` binary magnitude
bits in original dense input length `s`, including the all-zero branch.
These endpoint bounds cover the cleared target, not the pivot row or the
complete five-matrix output. Existing integral inverse and empty-case contracts
are unchanged. Ten new declarations audit with only standard axioms.

The checked parametric family `A=[[1],[0]]`, trace `[row 0 1 t]`, leaves `S=A`
and all integral inverse identities intact while `U[0,1]=t`. Thus transformed
entries and their minors alone cannot control forward maps for arbitrary traces;
the actual diagonalizer needs a stronger controller-specific invariant. This is
not a lower bound or counterexample for `decomposeTrace`. The global polynomial
prefix bound, actual encoded-machine runtime, full output handling and optimizer
composition remain open; `thm:max-polytime` remains Partial.

`SmithPivotLinearBounds.lean` sharpens the existing actual Euclidean pivot,
without changing its trace. `pairStep_bound` pays only `|q|+1` for the completed
four-addition step on all five matrices, including the reversed inverse update.
`quotient_height_bound` charges that quotient to the next magnitude:
`(|a.tdiv b|+1)*|b| <= 2*max(1,|a|,|b|)`.
`gcdTrace_prefix_height_bound` then bounds every addition prefix by
`H*max(1,|a|,|b|)*2^L`, for incoming height `H` and actual trace length `L`.
The three temporary signed-swap additions are explicitly included. Combining
this with the existing `L<=8c` theorem gives the local exponent **`d+9c`**,
replacing `d+8c(c+1)`. No sign, nonzero-pair, rank or square premise is needed.
For original dense input length `s`, `pivot_prefix_bound` gives magnitude
`2^(10s)`. `pivotDense_output_length_le` and `reduceDense_output_length_le`
bound the complete five-matrix encoding by **`80s³+16s²+10s+25`**, including
the existing unary dimensions, signs and frames. The total single-entry reducer
retains exact division, both orientations, singular/rectangular inputs and
empty/missing no-op cases. These are arithmetic and encoding-size proofs.
The incoming widths of successive sweeps/stages are still uncontrolled in the
original input length. No fixed global polynomial for both forward maps,
uniform machine runtime or optimizer composition follows; the headline stays
Partial. The earlier quadratic local bound remains valid but is superseded
for this single-pivot/single-entry use.

`SmithComputedBounds.lean` now uses the actual controller's quotient selection
to reduce global growth to transformed entries alone. Given `b>0` and
`SmithTraceCount.PrefixWidth (initial A.toMatrix) (decomposeTrace A) b`, every
selected multiplier has magnitude at most `2^b`. The existing conditional count
then bounds all five matrices at every addition prefix by
`2^(s+8s²b(b+1)²)`, where `s` is the original complete dense input length.
`decompose_output_length_le` bounds the complete five-matrix encoding by
`2*(5s+10+2s²*(2*(s+8s²b(b+1)²+1)+2))+5`. Unary dimensions, inverse maps,
singular rectangles and empty inputs remain covered.
`polynomial_growth_iff` proves equivalence of existence of a polynomial
transformed-prefix width and existence of a polynomial bound for both forward
maps, specifically for the computed trace. It supplies neither polynomial
witness. This does not contradict the arbitrary-trace shear obstruction: that
trace has no controller-selected quotient guarantee. Arithmetic correctness,
conditional growth and semantic counts remain separate from machine costs.
No uniform machine, unconditional global growth bound or optimizer composition
is added; `thm:max-polytime` stays Partial. All ten new public declarations
were separately audited with only standard axioms (the width definition is
axiom-free); see the dated research record in the Smith plan.

`SmithExactDivision.lean` now proves a restricted incoming-state invariant
for exact-division phases of that same controller. `ExactArms` requires the
pivot to divide its incoming row and column, with earlier pivot-column entries
zero; it is vacuous at missing positions. `sweepRows_entry_of_dvd` gives the
exact Schur-complement entries, including repeated targets and zero pivots.
`cross_target_numerator` transfers the incoming 2-by-2 minor formula to the
complete sweep pair. `crossTrace_prefix_width_of_dvd` bounds transformed width
by `2c+2` at every addition prefix; the second sweep cannot grow `S` once the
pivot column is cleared. `crossTrace_length_of_dvd` counts at most `m+n`
additions. In original dense input length `s`, the corresponding all-five prefix
exponent is `2s²+4s`, and `crossDense_output_length_of_dvd` bounds complete
output by `16s⁴+32s³+16s²+10s+25` bits, including both inverse maps and empty
rectangles. The 16 public declarations audit with standard axioms or none.
This does not prove `ExactArms` throughout the diagonalizer, or bound the
pivot-changing phases or later-stage inputs. Iterating the local bound alone
still compounds widths. The thesis correspondence is unchanged:
`thm:max-polytime` remains **Partial**, with global encoded-bit bounds, uniform
machines, total runtime and final optimizer composition still open.

`SmithExactMinors.lean` controls two exact sweep pairs at successive runtime
positions through their common incoming 3-by-3 minors. If `R=cross Q k` and
`T=cross R (k+1)`, exact arms at both positions imply
`Q.S[k,k] * R.S[k+1,k+1] * T.S[i,l]` equals the corresponding incoming
3-by-3 determinant for `i>k+1`. The identity includes zero pivots without
cancelling zero; an exact zero-pivot pair fixes all five matrices. Every
transformed-entry addition prefix of an exact pair is bounded by a common
bound for its endpoints.
Consequently two successive pairs have transformed height at most `6H³` for
incoming height `H≥1`, or width `3c+3` for incoming width `c`. This avoids
composing the earlier quadratic estimate twice. Both inverse maps are included
in the all-five input-bit exponent `6s²+9s`, and complete output has at most
`48s⁴+72s³+16s²+10s+25` bits. The trace counts at most `2(m+n)` additions,
without charging arithmetic, traversal or machine steps. Rectangular, singular,
zero and missing-position cases remain covered. All 14 public declarations
are separately axiom-audited. `exactArms_not_preserved` proves a concrete
counterexample to propagating the premise to the next position. These are two
conditional pairs, not a global growth bound for `decomposeTrace`; the arbitrary
number of stages and pivot-changing phases remain unresolved. The thesis
correspondence stays **Partial** for `thm:max-polytime`.

`SmithExactStages.lean` now controls an arbitrary number of successive exact
pairs with one original minor bound, rather than repeating a local estimate.
`cross_minor` preserves any selected minor containing the pivot row and column.
`stages_minor_of_nonzero` omits zero exact stages because they fix all five
matrices. Selecting the nonzero completed pivots and a trailing entry makes
the restricted final matrix diagonal; its determinant is the trailing entry
times the product of those nonzero pivots. This proves
`stages_trailing_height`, including singular rectangles, without cancelling
zero or assuming a nonzero determinant. Completed diagonal entries and exact-pair
prefix interpolation give `stagesTrace_prefix_height`: every addition prefix
has transformed height at most `(k+1)! H^(k+1)` in common incoming height
`H≥1`. `stagesTrace_prefix_width` gives `(k+1)(c+k+1)+1` bits for incoming
width `c`, avoiding exponential compounding over exact stages.

The trace replays every component of `stages`, preserves the integer inverse
identities, and counts at most `k(m+n)` additions. Missing positions contribute
no additions; both empty orientations retain their identity maps. For original
complete dense input length `s` and `k≤min m n`,
`stagesTrace_input_prefix_bound` bounds all five matrices by
`2^(2s⁴+3s³+3s²+s)`. `stages_output_length` charges every sign, dimension,
inverse map and frame, giving `16s⁶+24s⁵+24s⁴+8s³+16s²+10s+25` bits.
`stages_valid` establishes the weak integer contract when every rectangular
stage is exact. All 20 public declarations are independently type/axiom-audited
with standard axioms or none.

These theorems require `ExactArms (stages Q a) a` separately at every visited
position. The earlier checked counterexample still prevents an unconditional
induction, and the new trace has not been identified with `finishTrace`.
Arbitrarily many **exact** stages are now controlled; pivot-changing phases
and their interaction with the selected-minor invariant remain open. No global
polynomial witness for `decomposeTrace`, uniform arithmetic/control/serialization
machine, total encoded runtime or optimizer composition follows. The thesis
correspondence and headline status of `thm:max-polytime` remain **Partial**.

`SmithPivotMinorTransport.lean` now treats a selected minor when a computed
pivot mixes in a row outside that minor. `rowMinor_rowAdd` proves exact
linearity in its distinguished row, provided the fixed rows avoid the mixed
pair. `gcdTrace_prefix_rowMinor` and `reduceRowsTrace_prefix_rowMinor` replay
these determinants as virtual entries under the same actual trace, including
unfinished signed swaps and the exact-division shortcut. The existing
quotient-height theorem then gives exponent **`d+9c`** from incoming minor
exponent `d` and selected-entry width `c`, independently of minor order.
The transposed prefix theorem covers column operations on rectangular matrices.
The determinant bound is reused from `RationalWitnessBounds`; no new generic
arithmetic or machine foundation is introduced.

`dense_selected_minor_prefix_bits` bounds genuine selected row minors containing
the pivot and omitting the mixed-in row by **`2s²+9s+1` magnitude bits** at every
prefix of one reducer, in actual complete dense input length `s`. Injectivity
and the existing paid dimension header supply the order bound. The all-zero
selected pair, negative entries and singular rectangles are retained.
`outside_mix_changes_minor` gives a kernel-checked example on
`[[2,1],[3,0],[0,1]]`: the actual nondivisible pivot changes the minor on rows
0 and 2 from `2` to `−1`. Equality of that one original minor therefore cannot
be the invariant through an outside row mixture.

These are local determinant transport and size theorems. They do not bound
the evolving family of minors across successive pivot mixtures or propagate
`ExactArms`; repeatedly charging `d+9c` with uncontrolled `c` does not produce
the missing fixed polynomial. Integer unimodularity, the weak rectangular
decomposition and both empty orientations retain their existing proofs.
Global prefix widths, uniform arithmetic/control/serialization machines,
actual total binary runtime and optimizer composition remain open.
The thesis correspondence for `thm:max-polytime` remains **Partial**.

Validation (16 November 2026 UTC): targeted module build and both complete
libraries pass (9,347 full-build jobs). An independent type/axiom audit checks
all 17 new public declarations, the two reused pair-support declarations made
public, and ten existing correctness/empty/growth/optimizer endpoints: 29
standard-only reports, including one axiom-free definition, with no warnings.
The full build reports 1,523 standard-only axiom sets, including 42 axiom-free,
and 551 existing warnings; neither changed module has warnings. All 217
project/adapter Lean files pass the comment/string-aware prohibited-token scan.
All ten dependency HEADs/tracked sources and reviewed pins remain unchanged.

`SmithMinorFamily.lean` closes the family of **all minors of a fixed order**
under row reselection through the actual successive reducers of one sweep.
Neither/both selected mixed rows give unchanged determinants; exactly one
selected row uses the existing variable-row transport; repeated selections
give zero. `sweepRowsTrace_prefix_minorBound` gives exponent
`d+9*length(rows)*c` from incoming family exponent `d` and a single selected
column width `c`, independently of minor order. It follows the actual updated
states, including pivot changes, repeated targets and unfinished signed swaps.
The transposed `rowTrace_prefix_minorBound` covers the actual mapped row trace.

`dense_columnTrace_prefix_minor_bits` and `dense_rowTrace_prefix_minor_bits`
give **`11s²+1` magnitude bits** for every minor at every addition prefix of
either sweep started from the original dense input. The determinant estimate
is charged once; the dimension headers pay for the minor order and targets.
Order zero, repeated selections, zero pivots, missing positions and singular/
rectangular/empty inputs are retained. The predicate quantifies over minors;
no algorithm enumerating or serializing this family is asserted.

This extends local family control across all targets **within one sweep**.
It supplies no original-input bound on the incoming width of the next
alternating sweep or later stage. Iterating the new estimate using a growing
entry width does not establish a fixed polynomial. All five integral
equivalence/correctness proofs are unchanged; global coefficient and output
bounds, actual uniform binary runtime and optimizer composition remain open.
The thesis correspondence for `thm:max-polytime` remains **Partial**.

Validation (17 November 2026 UTC): both complete libraries pass (9,351 jobs).
An independent type/axiom audit covers all eleven new public declarations, one
reused lemma made public and ten previous correctness/growth/optimizer endpoints:
22 standard-only reports, no warnings. Six scope specializations pass, including
both empty orientations and zero-order/repeated-row minors. All 221 project/
adapter Lean sources pass the prohibited-token scan; reviewed pins and all ten
dependency HEADs/tracked sources remain unchanged. These are checked proof and
source validations, without a uniform-machine execution claim.

`SmithCrossMinorFamily.lean` extends the all-minor bound across **both phases
of one actual column/row pair**. `columnTrace_prefix_entries_lt` extracts
order-one control at the actual midpoint. Given incoming entry width `c` and
order-`q` minor exponent `d`, `crossTrace_prefix_minorBound` gives exponent
`d+9mc+9n(c+9mc+1)` at every addition prefix, independently of minor order.
It reuses the actual updated controller and the transposed row trace; it adds
no nonzero, divisibility, square or rank hypothesis.

`dense_crossTrace_prefix_minor_bits` bounds every selected minor by
**`81s³+20s²+9s+1` magnitude bits** in the original dense encoding length `s`.
The initial determinant estimate is paid once, while dimension headers pay
for the order and both target lists. Repeated selections, order zero, singular
rectangles, missing positions and both empty orientations remain covered.
`dense_crossTrace_prefixWidth` specializes order one to a common transformed
entry width for this one pair. All five integral transformation identities
continue to follow from the unchanged trace invariant.

`SmithRepeatedPairGrowth.second_pair_unbounded_amplification` proves a stronger
obstruction for a second pair actually needed at the same stage. In dimension
three the pivot falls from 2 to 1 while one outgoing magnitude exceeds any
prescribed multiple of the maximum incoming magnitude. Consequently a global
width proof must account for more than dimension and pivot loss to pay for
this pair. The constructed outgoing entry is quadratic in the family parameter.

`cross_entries_can_grow` checks that `[[2,1],[1,7]]` has a pair with pivot
`2→1` and trailing entry `7→13`. Pivot descent therefore does not justify a
nonincreasing entry budget. Directly iterating the new estimate yields the
majorant recurrence `c'=(1+9m)(1+9n)c+9n+1`; this is not a fixed polynomial
bound over arbitrary many pairs or stages, and is not a lower bound on actual
growth. The global coefficient/output bound, actual uniform binary machine
and final optimizer composition remain open. `thm:max-polytime` is **Partial**.

Validation (18 November 2026 UTC): target build passes (3,224 jobs); both
complete libraries pass (9,354 jobs). All six new public declarations and nine
previous correctness/empty/growth/optimizer endpoints pass independent type and
axiom audit (15 standard-only reports, no warnings). Eight independent scope
specializations pass. All 224 project/adapter Lean sources pass the nested
comment/string-aware prohibited-token scan; all ten dependency HEADs/tracked
sources and reviewed pins remain unchanged. No uniform-machine execution or
global polynomial growth is inferred from these checks.

## Headline statement catalogue

| Thesis label | Status | Lean declaration or remaining work |
|---|---|---|
| `core-theorem` | Complete | `ContactTheorem.contact_theorem`; the underlying theorem is slightly stronger. |
| `thm:fixed-prime-hardness` | Complete | `FixedPrimeMaxCut.fixed_prime_hardness` proves the complete Max-Cut reduction for every prime over `ℚ_[p]`: `local_boolean_snapping` (`lem:local-boolean-snapping`), the forcing objective `maxCutLoss` with `M_j = d_j + 1`, Booleanity of every global minimiser (`globalMin_boolean`), existence, the characterisation of global minimisers as embeddings of maximum cuts (`isGlobalMin_iff`), the Boolean value `∑ M_j + #monochromatic`, and the optimal value `∑ M_j + |E| - maxcut`. `homogeneousLoss_maxCutRows` identifies the objective with the homogeneous summed loss of an explicit `{0,1}`-valued row family of `5|E| + 2n` rows. Edges are an arbitrary finite index type (multigraphs allowed). The complexity statement is checked end to end: `PadicRegressionLanguage` states the decision problem as a `lean-np-hardness` `EncodedLanguage` (integral rows, natural bound, unary and binary CNF-style encodings); `FixedPrimeMaxCutReduction.maxCut_iff_regression` proves for every prime that the edge-streamed variant of the reduction (one forcing pair per edge endpoint, plus a pendant edge to a fresh vertex and `K + 2` constant rows absorbing the threshold) preserves membership, with snapping over `ℚ`; `FixedPrimeMaxCutMachine.fmcR_exits` and `cost_le` give an exact TM2 run within `10⁶(n+1)²` steps; and `encodedUnaryRegression_NPHard p` / `encodedRegression_NPHard p` derive NP-hardness from the library's Cook–Levin-based `encodedUnaryMaxCut_NPHard`. |
| `cor:affine-hardness` | Complete | `FixedPrimeMaxCut.intercept_pinning` proves `lem:intercept-pinning` for any integral instance (`L_aff(β,0) ≤ L_aff(β,c) - (T - r)‖c‖`, with `affineLoss_zero_lt` and `isGlobalMin_affine_iff` for `T ≥ r + 1`, and `affineRowLoss_pinnedRows` realising the pinning rows literally). `affine_hardness` then shows the affine minimisers of the pinned Max-Cut instance are exactly `(embed s, 0)` for maximum cuts `s`, with the same optimal value and `10|E| + 4n + 1` rows. The complexity statement is checked: the rows emitted by `FixedPrimeMaxCutMachine` include `r + 1` zero rows for `r` other rows, `FixedPrimeMaxCutReduction.loss_le_affineLoss` is intercept pinning over `ℚ` for these instances, `maxCut_iff_affine` proves the reduction to `PadicRegressionLanguage.AffineRegressionLang p`, and `encodedUnaryAffineRegression_NPHard p` / `encodedAffineRegression_NPHard p` conclude NP-hardness for every prime. |
| `thm:sparse-medoid-representation` | Complete | `SparseMedoid.sparse_medoid_representation`. |
| `prop:medoid-robustness` | Complete | `Medoid.medoid_robustness`. |
| `thm:threshold-coreset` | Complete | `Coreset.threshold_coreset`. |
| `prop:subset-summary-lower-bound` | Complete | `SubsetSummary.bounded_information_subset_summaries` and its weighted/unweighted component theorems. |
| `thm:max-polytime` | Partial | `MaxObjective.Pivot.solve_spec` verifies the total direct rational solver for both outputs. `MaxObjective.max_objective_attained` proves the minimum defining `ρ_max` is attained (for arbitrary `p`-adic data), and `max_objective_rational_optimum` proves that for rational data an optimal `β` may be chosen in `ℚ^n`, realising `ρ_max` (`max_objective_rational_optimum_rhoMax`); `exists_rat_solution_of_padic_solution` closes the exact-fit case by base change. The algorithm's reductions are checked: sup-norm invariance under `GL_m(ℤ)` (`norm_mulVec_generalLinearGroup`) and denominator clearing (`isGlobalMin_clear_denominators_iff`); `sum_objective_not_unimodular_invariant` witnesses the thesis's closing remark. `MaxObjectiveSmith` proves the algorithm's formula for any Smith decomposition `UAV = S` (`U`, `V` unimodular, `S` with zero off-diagonal): `smith_isGlobalMin` exhibits the optimiser `β = Vγ` with `γ_i = b'_i/s_i` (the image of a rational vector, `smith_optimizer_rational`), `rhoMax_smith` gives `ρ_max = max_{i>t}|b'_i|_p` over the zero rows of `S`, and `rhoMax_rational_smith` gives the thesis's `ρ_max(X, y) = |D|_p⁻¹ max_{i>t}|b'_i|_p`. `SmithDiagonalization.decompose_valid` now proves that a terminating rectangular integer algorithm computes a decomposition satisfying the weak contract. The complete five-matrix bit bound is checked for 2×2 inputs of every rank (`SmithTwoByTwoBudget.decompose_output_length`). The complete multiplier budget is bounded for signed 2×3 inputs of every rank (`SmithOutsideMinor.twoByThree_decompose_budget`). For every signed 2×4 input, the complete trace charge and five-matrix output length have degree-six bounds (`SmithOutsideMinor.twoByFour_decompose_budget` and `SmithOutsideMinor.twoByFour_decompose_output_length`). For arbitrary two-row width N ≥ 2, the second isolator has a degree-five multiplier bound when the original first-column gcd lies between 1 and the input bit length (`SmithTailCredit.second_isolate_budget_of_small_gcd`). The same second-stage bound holds if the pivot magnitude after the opening pair is at most the input length times the final first-stage pivot magnitude, taking each magnitude to be at least one (`SmithTailCredit.second_isolate_budget_of_pivot_ratio`). The cumulative perpendicular charge at any fixed target position of the first two-row isolation has a polynomial bound whose degree depends on position (`SmithTargetExposure.dense_isolate_target_charge_wire`). General Smith coefficient bounds and polynomial encoded-machine runtime remain open. |
| `thm:equidistributed-sum-refines-max` | Complete | `EquidistributedSumRefinesMax.equidistributed_sum_refines_max`: for `x_i ∈ ℤ_p^d` exactly equidistributed modulo `p`, an intercept in the model, and no exact affine fit, every `L_1` minimiser is an `L_∞` minimiser. The stronger `isGlobalMin_Linf_of_isGlobalMin_L1` drops the no-exact-fit hypothesis. The Lean proof is purely finite (a counting lemma `card_affZ_zero_mul_le` for nonzero affine functions on `𝔽_p^d` plus an average over `p` intercept shifts) and replaces the thesis's compactness and Haar-measure steps; the conclusion is identical. |
| `thm:nested-easy-hard-easy` | Complete | `NestedEasyHardEasy.nested_easy_hard_easy` constructs the literal multiset nesting `A_G ≤ A'_G ≤ A''_G` over `ℚ_[5]` for any self-loop-free (multi)graph and proves all three stages: `stage1_globalMin_iff` (unique optimum `0`, loss `0`); `loss_A'` and `card_A'` (the loss of `A'_G` is exactly the fixed-prime Max-Cut objective, with `5|E|+2|V|` rows); and `stage3_globalMin_iff`, `stage3_optimum`, `loss_A''_optimum` (for every `L ≥ 1` the global minimisers of `A''_G` are exactly the grid `T^n`, with `(c,…,c)` optimal at the closed-form value `m_H 5^L + 4nN5^L`). `NestedEasyHardEasyHardness.loss_A'_eq_maxCutLoss` identifies the Stage 2 loss with `FixedPrimeMaxCut.maxCutLoss`, so `stage2_globalMin_iff` and `stage2_optimal_value` give the Max-Cut characterisation of the hard stage; `nested_easy_hard_easy_with_hardness` bundles all three stages. The Stage 2 complexity clause is checked: `NestedStage2Reduction.maxCut_iff_stage2` proves that the map to the rows of `A'_{G''}` (for `G''` the graph with a pendant edge to a fresh vertex absorbing the threshold, padded to the input length `L`) preserves Max-Cut membership with bound `3|E| + 2 + L - K`; `stage2_rows_eq_A'_G` shows the produced rows are literally the multiset `A'_G` of that loopless graph; `NestedStage2Machine` computes the map with the two-pass machine (the second pass reads the reversed input and uses a flag so that the threshold's marks do not enter the bound, avoiding subtraction); and `satStage2_NPHard` with `satStage2_dataset_eq_A'_G` gives a polynomial-time reduction from CNF-SAT, through the library's chain and Max-Cut gadget reductions, all of whose datasets are `A'_G` of loopless graphs. |
| `thm:discrete-regularised` | Complete | `DiscreteRegularization.discrete_regularized_regression`. |
| `cor:discrete-algorithm` | Complete | `DiscreteRegularization.discrete_algorithm`. |
| `thm:additive-contact` | Complete | `AdditiveContact.additive_contact_theorem`. |
| `cor:additive-contact-special-cases` | Complete | `AdditiveContact.additive_contact_special_cases` and the count/\(q\)-loss component theorems. |
| `thm:q-lexicographic` | Complete | `AdditiveContact.q_lexicographic_theorem`. |
| `thm:max-contact-existence` | Complete | `MaxContact.max_contact_existence`. |
| `thm:3sat-clausewise` | Complete | `ClauseCompiler.three_sat_clausewise` and `satisfiable_iff_minimum_value` for the distinct-variable three-literal convention, and `CNFNormalisation.normalise_satisfiable_iff`, `general_satisfiable_iff_minimum_value`, `general_three_sat_clausewise` for arbitrary 3-CNF syntax (repeated literals, tautological and empty clauses), via a computable normalisation with three fresh variables and at most eight clauses per source clause (`normalise_cellSize_le`). |
| `thm:compiler-template` | Complete | `FiniteDomainCompiler.finite_domain_signed_affine_compiler`; the coefficient-norm formulation is slightly stronger. |
| `cor:qp-extension` | Complete | Included in `finite_domain_signed_affine_compiler` and the global-minimiser lemmas over all of \(\mathbb Q_p^n\). |
| `thm:all-different` | Complete | `AllDifferent.all_different_correctness`. |
| `cor:all-different-csp` | Complete | `AllDifferentCSPEncoding.all_different_csp` in `AllDifferentCSPCorollary.lean` joins the concrete Boolean-input/Boolean-output `runtimeCompilerComputableInPolyTime` witness, the complete `64(s+1)^4` output-bit bound, selected-prime validity, and exact semantics of the emitted `RuntimeObjective.loss`: a global minimum exists, its minimizers are exactly embedded minimum-conflict assignments, and for satisfiable systems exactly embedded satisfying assignments. Input domains are nonempty and scope indices are in range; repeated entries/scopes use set semantics and conflicts count deduplicated primal edges. `RuntimeCompilerInput.finEncoding` checks its unary occurrence header and has length at most `2s+1` in compact input length. All finite scans, counters, transfers, header construction and framing are included. |
| `cor:signed-nphard` | Complete | `FixedPrimeHardness.fixed_prime_signed_decision_is_three_sat_hard_in_cell_model` proves the explicit \(p=5\) reduction, correctness, output size, and a quadratic unit-cell construction bound; `CNFNormalisation.general_compileFixedPrime_correct` and `fixed_prime_signed_decision_is_general_three_sat_hard_in_cell_model` extend it to arbitrary 3-CNF syntax with a `392 · size²` cell bound. The library-native transfer is checked: `PadicRegressionLanguage.SignedRegressionLang` states the signed threshold problem (signed rows, natural bound, unary and binary encodings); `SignedThreeSatReduction.signed_iff` proves, for every prime `p > 3` and every formula of exact width three, that the streaming variant (one negative clause-reward row per clause, one forcing pair per literal occurrence, bound `2m`) preserves satisfiability; `SignedThreeSatMachine.sgR_exits`/`cost_le` give an exact two-pass TM2 run within `10⁶(n+1)²` steps; and `satReduction` composes it with the library's chain reduction, so `encodedUnarySignedRegression_NPHard`, `encodedSignedRegression_NPHard` and `signed_nphard_five` follow from the library's Cook–Levin theorem. |
| `cor:sudoku-polynomial-dyadic-hardness` | Complete | `PolynomialResidualHardness.dyadic_no_tractability_transfer` and `dyadic_compilePolynomial_correct` prove the positive polynomial-residual reduction at `p = 2` (and `polynomial_residual_hardness`, `compilePolynomial_correct` at every prime): the unit-weight objective with `α = 1 + Δ` has global minimisers on `ℤ_2^n`, all of them Boolean (`globalMinOnBall_boolean`), its minimum is `α n` iff the 3-CNF formula is satisfiable, any exact optimiser decides satisfiability, every clause residual is an `MvPolynomial` of total degree `≤ 3` and degree `≤ 1` in each variable, and the instance has `2n + m` rows. The complexity statement is checked: `PolynomialResidualLanguage.PolyRegressionLangML` states the problem over `ℤ_p` with residuals given as products of affine factors and restricted to `MultilinearDeg3` residuals (at most three factors on pairwise disjoint coordinates); `PolynomialResidualReduction.poly_iff` proves for every prime and every formula of exact width three that a per-occurrence variant (an occurrence coordinate carrying each literal's failure value, an affine linking residual, the clause product `y_k y_{k+1} y_{k+2}` on distinct coordinates, forcing pairs per occurrence, bound `9m`) preserves satisfiability, with `multilinear_polyReduce` checking the restriction; `PolynomialResidualMachine` computes it with the two-pass machine of `TwoPassMachine`; and `encodedUnaryPolyML_NPHard`, `encodedPolyML_NPHard` and `dyadic_poly_nphard` follow from the library's chain reduction and Cook–Levin theorem. |
| `cor:sudoku-special-case` | Complete | `SudokuSpecialCase.sudoku_special_case`: on the 81-cell deduplicated peer graph (`PeerEdge`, 810 edges, `degree_eq_twenty` by kernel `decide`), with clue singletons and `{1,…,9}` domains for `p > 9` and `α > 20`, the minimal objective (`sudokuLoss_eq` unfolds it to the displayed form) has a global minimiser, its global minimisers are exactly the clue-respecting digit assignments minimising the peer-conflict count, and when the puzzle is satisfiable they are exactly the valid completions (`validCompletion_iff_isProper`). `digit_difference_norm` is `cor:sudoku-differences`; `unit_complete` records that every row, column and box of a valid completion contains every digit once. |

For the completed `cor:all-different-csp` runtime path,
`AllDifferentCSPSourceSections.lean` splits the complete runtime
source into the existing checked pair of domain and scope encodings.
`SourceSectionMachine.computer` uses six stacks with separate binary row and
entry countdowns. It removes the outer count and singleton header length,
retains the domain count, copies exactly the declared domain rows, and tags
the remaining scope payload separately. The exact execution proof clears all
non-output stacks and handles empty sections, empty rows, repeated entries,
and arbitrary natural values through their encoded bit lengths.
`sourceSections_outputsInTime` and `sourceSectionsComputableInPolyTime` give
an explicit `40 * (s+1)^2` bound for the full raw input length `s`;
`RuntimeSourceSections.output_length_le_input` proves the complete paired
output is no longer than the input.
`runtimeCompilerSectionsComputableInPolyTime` starts from the actual checked
Boolean compiler input and constructs both sections internally.

The dependency is now pinned to `lean-np-hardness` commit
`21e6eb462b14c0b612895b4ff03add15eea54e70`. Its checked generic pair-left
machine supplies `pairedDomainSectionComputableInPolyTime`, which expands
domains while preserving every scope. The composed
`runtimeCompilerDomainAndScopesComputableInPolyTime` maps the actual compiler
input to exactly `(indexedDomainOccurrences C.domains, C.scopes)` under the
existing tagged pair encoding.
The generic codec, arithmetic, framing, counted-row, Boolean-fold and
unary-prime machine implementations have moved to `lean-np-hardness`;
compatibility exports retain the old thesis-facing names.
`AllDifferentCSPProcessedSections.lean` now also composes scope processing
within that pair: `LeanNPHardness.PairExchange.outputsInTime` checks each canonical
section exchange in at most `4s+6` steps for full paired wire length `s`;
`pairedScopeSectionComputableInPolyTime` specializes the dependency
`MachineAdapters.pairRightComputableInPolyTime` while preserving domain output.
`runtimeCompilerProcessedSectionsComputableInPolyTime` constructs both exact
tagged sections from the actual Boolean compiler input, with a checked
polynomial bound. `AllDifferentCSPVariableHeader.lean` now preserves the
variable count before expansion: `variableHeader_outputsInTime` and
`variableHeaderComputableInPolyTime` copy the third checked source field in
at most `3s+6` steps while retaining the complete source. The paired output is
at most `2s` cells, and `runtimeCompilerVariableHeaderComputableInPolyTime`
constructs it from the actual Boolean compiler input. This includes zero
variables and trailing empty domains. `AllDifferentCSPCountedSections.lean`
now carries that count through the source split and both section passes using
the checked generic pair-left API.
`runtimeCompilerCountedSectionsComputableInPolyTime` constructs the exact
occurrence/scope/count tuple from the actual Boolean compiler input with a
checked polynomial bound. `CountedSections.toStructuralView_ofRuntimeSystem`
proves that tuple reconstructs exactly the intended structural view;
`recordCount_le_encode_length` bounds its record count by the actual tuple
encoding length, and `raw_encode_eq_sections` gives the exact assembly and
reversal contract. `AllDifferentCSPStructuralAssembly.lean` now checks the
complete variable-header/record payload through exhaustion, reusing the
upstream counted-row decoder and existing structural tag parser.
`payloadDecode_encode` proves exact recovery; the complete merged wire has
exactly three more cells than the counted-section tuple.
`payloadEncode_length_le_encodedSize` bounds this payload by the existing framed
encoding; `payloadEncode_ofRuntimeSystem_length_le_compilerInput_quadratic`
therefore retains the `32 * (s+1)^2` bound in actual Boolean compiler input
length `s`. `rowCount_le_payloadEncode_length` bounds the required outer row
count, including its singleton header, by the payload's actual length.
`AllDifferentCSPAssemblyMachine.lean` realizes that merge in at most `2s+3`
steps using four finite stacks, clearing every non-output stack at halt.
`runtimeCompilerStructuralPayloadComputableInPolyTime` composes from the
actual Boolean compiler input to exactly `RuntimeStructuralView.ofRuntimeSystem`
under `RuntimeStructuralView.payloadFinEncoding`, with a polynomial bound.
The local `2s+3` bound is only for the final assembly pass. Empty scopes,
repetitions, zero variables, and trailing empty domains are retained.
`raw_encode_eq_count_payload` identifies the original-format bridge:
prepend the outer row count, then reverse and frame the complete stream.
`AllDifferentCSPRowCount.lean` now computes the count in unary while retaining
every payload cell. `structuralRowCount_outputsInTime` and
`structuralRowCountComputableInPolyTime` traverse the binary row lengths with
explicit predecessor loops, emitting one tally mark for each complete row.
Their exact output is `(view, view.records.length + 1)` in the standard tagged
pair encoding, in at most `20 * (s+1)^2` steps for actual payload length `s`.
The singleton variable header, empty scopes, and repetitions are counted;
all non-output stacks are empty at halt.
`runtimeCompilerStructuralCountedPayloadComputableInPolyTime` now composes this
pass from the actual Boolean compiler input, producing exactly the view and
`C.domainEntryCount + C.scopes.length + 1` with a checked polynomial bound.
`StructuralCountedPayload.encode_retain_length` gives the exact paired length;
`encode_retain_length_le` bounds it by twice the payload length, and
`encode_retain_ofRuntimeSystem_length_le_compilerInput_quadratic` bounds the
complete output by `64 * (s+1)^2` in actual Boolean input length `s`.
`AllDifferentCSPBinaryHeader.lean` now supplies the checked redundant-count
codec `StructuralCountedPayload.checkedFinEncoding` and the concrete
`StructuralBinaryHeaderMachine.computer`. `structuralBinaryHeader_outputsInTime`
and `structuralBinaryHeaderComputableInPolyTime` increment a binary counter
once per tally mark, insert the outer count, and reverse into exactly
`RuntimeStructuralView.rawFinEncoding`, preserving every payload cell.
The bound is `8 * (s+1)^2` finite-machine steps in the complete counted-payload
wire length `s`, with all non-output stacks empty at halt. The internal proof
includes zero tallies and arbitrary carry growth. The existing counter is
repackaged as `structuralRowCountCheckedComputableInPolyTime` under the checked
redundant codec. `AllDifferentCSPStructuralCompiler.lean` now composes the
complete structural path. `structuralRawComputableInPolyTime` connects row
counting to binary-header staging;
`runtimeCompilerStructuralRawComputableInPolyTime` constructs that exact raw
view from the actual Boolean compiler input.
`runtimeCompilerStructuralViewComputableInPolyTime` adds the existing framing
machine and emits exactly `RuntimeStructuralView.ofRuntimeSystem` under the
original Boolean `FinEncoding`, with every header and intermediate stream
computed internally. Its polynomial bound covers all passes and intermediate
transfers. The existing `32 * (s+1)^2` output-size bound is now the bound for
this actual Boolean output, measured against the complete Boolean compiler
input length `s`. The local header bound is not the full composition bound.
The later canonical relabelling, finite-machine edge construction,
positive-row emission and complete objective/prime assembly are checked below,
together with the ordered edge specification and
negative-row emitter.
`AllDifferentCSPSymbols.lean` specifies executable occurrence extraction and
canonical rank computation on lists. `DomainSymbols.extract_toFinset` proves
that the extracted symbols have exactly `ExplicitSystem.domainValues` as
their set, including repeated values within and between domains.
`rank_extract_eq_relabelValue` identifies the list rank (deduplicate the
smaller values, count them, and add one) with the semantic compiler's rank.
`rank_eq_iff`, `rank_lt_domainEntryPrime`, and `relabeled_domain` connect it
to equality preservation, the selected prime, and each exact relabeled domain.
These semantic contracts connect to the complete local rank machine described
below, including its composition across all retained compiler sections.
`AllDifferentCSPSymbolMachine.lean` now implements the extraction step.
`domainSymbolExtractionComputableInPolyTime` retains the exact occurrence
wire and extracts every symbol field in source order in at most `3s+3`
finite-machine steps for occurrence-wire length `s`. Its four field phases
use only finite control; zeros, repetitions, and empty occurrence lists are
covered, and every non-output stack is empty at halt.
`runtimeCompilerSymbolSectionsComputableInPolyTime` uses the pinned generic
pair-left and sequential composition APIs to start from the actual Boolean
compiler input and construct the symbol list while preserving all indexed
occurrences, scopes, and the original variable count. Its overall polynomial
bound includes preprocessing and transfer costs; `3s+3` is only the local
extraction bound. `CountedSymbolSections.toStructuralView_ofRuntimeSystem`
proves exact reconstruction, `rank_symbols_eq_relabelValue` connects the
machine-produced list to the semantic rank, and `retain_encode_length_le`
bounds the complete augmented tuple by twice the counted-section wire length.
`AllDifferentCSPSymbolMembership.lean` now supplies the serialized membership
pass. `domainSymbolMembershipComputableInPolyTime` takes a checked pair of a
canonical binary query and source-order symbol fields and returns exactly
whether the query occurs, in at most `6 * (s+1)^2` steps for complete tagged
input length `s`. It loads every candidate internally, reuses the upstream
query-preserving equality kernel, and counts loading, comparison, restoration,
and final cleanup. Empty lists, zero, repeated symbols, and unequal bit
lengths are covered; every non-output stack is empty at halt. Both loaded
words are reversed, which preserves equality and avoids a separate reversal
pass. This local membership machine is reused inside the complete rank driver
below and composes from the complete compiler input.
`AllDifferentCSPSymbolRankStep.lean` connects that machine result to the next
loop. `DomainSymbolMembership.contains_extracted` identifies membership with
the semantic union of domains; `dedup_cons` uses the returned bit to skip
repeated symbols, and `rank_cons` counts a smaller symbol only at its final
source-order occurrence. `input_cons_length` proves that taking the head as
the query removes exactly one field delimiter from the original stream.
`tailMembership_outputsInTime` therefore bounds this local query by six times
the square of that stream's length. `dedup_fields_length_le` proves that
removing duplicates cannot increase the raw binary field length. These are
checked recurrence and size contracts used by the complete rank loop below.
`AllDifferentCSPSymbolComparison.lean` now constructs the aligned binary
input needed by the rank loop's comparison. Its seven-stack loader reads the
checked tagged symbol/target pair, restores each word's original bit order,
aligns corresponding bit positions with explicit padding on the exhausted
side, and restores the complete output order. `domainSymbolAlignment_outputsInTime`
and `domainSymbolAlignmentComputableInPolyTime` give a `4s+5` bound in the
complete serialized pair length; `domainSymbolAlignment_output_length_le`
proves that alignment does not enlarge that wire. Empty words (zero), unequal
bit lengths, and cleanup of every work stack are included. This constructs
comparison input from the complete serialized pair.
`alignedSymbolLessComputableInPolyTime` reuses the upstream less-or-equal
kernel with explicit alphabet recodings that swap the aligned components and
complement the result. `domainSymbolLessComputableInPolyTime` composes that
kernel with the loader and proves an explicit `9s+10` bound, including the
complete intermediate transfer. Its encoded Boolean is exactly `symbol < target`.
`DomainSymbolComparison.rank_cons` connects that computed bit and the checked
membership bit to the existing rank recurrence. `input_head_length` charges
both comparison words and the remaining fields to the complete target/symbol
query; `input_length_le_rank_query` gives the corresponding comparison-size
bound. `AllDifferentCSPRankQueries.lean` now constructs all three queries from
the original target/nonempty-symbol-list wire: `(symbol, tail)` for membership,
`(symbol, target)` for comparison, and `(target, tail)` for the next iteration.
Its decoder checks nonemptiness without adding a header or assuming a pre-split
input. `rankQueries_outputsInTime` and `rankQueriesComputableInPolyTime` prove
a `3s+5` bound for the eight-stack preparation pass in complete input length
`s`, including every copy, ordering pass, and cleanup. Zero symbols, empty
tails, repeated values, and arbitrary binary magnitudes are included.
`RankQueries.output_length` proves the exact output equation `output + 2 = 2s`.
`AllDifferentCSPRankPredicates.lean` now calls both predicates while preserving
that next query. `rankPredicatesComputableInPolyTime` composes preparation,
query membership, and strict comparison with the checked upstream pair-left
and pair-right adapters. Its result is exactly
`(symbol ∈ tail, (symbol < target, (target, tail)))`, with Boolean predicates
and all copying, transfers, and reassembly included in the polynomial bound.
`RankPredicates.rank_step` connects those exact outputs to canonical rank:
add one only when the symbol is smaller than the target and absent from the
tail. `remaining_length` proves that the retained input loses precisely the
head's bit length plus its delimiter; `remaining_length_lt` includes zero
heads. The complete predicate output is at most `s+1` cells.
`AllDifferentCSPRankAccumulator.lean` adds the concrete three-stack conditional
accumulator machine. It consumes the two predicate bits, retains the exact
remaining query, and adds one unary tally mark exactly when the symbol is
smaller and absent from its tail. `rankAccumulator_outputsInTime` and
`rankAccumulatorComputableInPolyTime` bound this complete update by `2s`
finite-machine steps in the full predicate/query/accumulator wire length.
Every copy and order-restoration pass is charged, all work stacks are empty
at halt, and zero accumulators and empty remaining symbol lists are included.
`rankIterationComputableInPolyTime` now composes query preparation, both
predicates, and this accumulator update from the original nonempty query and
its unary tally. It reuses the pinned generic pair-left and sequential-machine
APIs, charging all intermediate copies and transfers to the complete input.
`RankIteration.rank_invariant` preserves the tally plus the remaining canonical
rank. `output_length_balance` charges the consumed head's binary length and
its delimiter against the optional tally cell; `output_length_le` proves the
complete retained state never grows. Exactly one symbol disappears even when
the complete wire length stays constant (a counted zero-valued symbol).
`RankIteration.finish` is an executable recursive specification with an
empty-list branch; `finish_one_eq_rank` and `finish_extracted_eq_relabelValue`
prove its exact canonical-rank and thesis-relabelling semantics. Its tally is
bounded by the initial tally plus the number of explicit occurrences, not by
symbol magnitudes. `AllDifferentCSPRankInitialization.lean` now constructs
the initial state from the complete target/symbol query. Its
`rankInitializationComputableInPolyTime` appends the unary tally one while
preserving every query cell in `2s+2` finite-machine steps, with exactly one
additional output cell. The empty query (zero target, empty symbol list) is
included. `RankInitialization.finish_initialize` connects this starting state
to the semantic one-based rank. `AllDifferentCSPRankControl.lean` now checks
whether symbols remain while retaining the complete query and tally.
`rankControlComputableInPolyTime` emits that bit and the unchanged state in
`2s+2` steps, with exactly one added output cell. `source_present` proves that
a zero symbol's delimiter still selects the nonempty branch, and
`RankControl.nonempty_encode` identifies that branch's retained wire exactly
with the existing iteration input. `rankEntryComputableInPolyTime` composes
initialization and testing from the original query, including transfers.
`AllDifferentCSPRankFinalization.lean` supplies
`rankFinalizationComputableInPolyTime`, returning the unary tally and clearing
the query in `s+1` steps without increasing output length.
`result_eq_finish_of_empty` identifies that tally with the recursive result
only when the checked nonempty-list bit is false.
`AllDifferentCSPRankLoopMachine.lean` now supplies the finite loop controller.
`RankLoopMachine.iteration_cycle` scans a nonempty state, loads and runs the
existing checked iteration, restores its output in order, and returns to the
next scan with all body and scratch stacks empty. Its complete cycle cost is
`P(s) + 2s + 2t + 4`, where `P` is the checked iteration polynomial and `s`,
`t` are the complete input and output wire lengths. `exit_run` checks the
empty branch in `2s+2` steps, including target disposal and tally output.
The driver fuses the existing source-field test with its loading scan and
uses the same checked zero-field criterion. `AllDifferentCSPRankLoop.lean` proves the complete repeated execution.
`RankLoop.run_bounded` uses strict source-list decrease and nonexpanding full
state to bound every cycle by the same input size; `RankLoop.outputsInTime`
proves a total bound of `(s+1) * (P(s) + 4s + 4)` for the complete state length
`s`, including all control, loading, return transfers, and the final exit.
`rankLoopComputableInPolyTime` packages this finite machine under the checked
state and unary-result encodings. `canonicalRankComputableInPolyTime` composes
it with initialization from the original serialized target/symbol query and
returns the exact one-based rank. Its full polynomial also charges that
initialization and intermediate transfer. `canonicalRank_extracted_outputsInTime`
identifies the machine output with `ExplicitSystem.relabelValue` on extracted
domain symbols. Empty lists, zero values, repetitions, arbitrary binary
magnitudes, and cleanup of all work stacks are covered. This completes the
local rank machine. The following step stages its query from the retained
compiler sections and computes the rank of their next occurrence.

`AllDifferentCSPOccurrenceQuery.lean` now constructs the next rank query from
the existing occurrence/symbol wire, whose decoder checks that an occurrence
is present. `occurrenceQueryComputableInPolyTime` removes that head record,
pairs its value with the complete symbol list, and retains its variable index,
the exact remaining occurrence stream, and a second copy of the complete
symbol list in at most `3s+6` finite-machine steps. The bound uses the full
input wire length and includes copying, order restoration, and cleanup.
`OccurrenceQuery.output_length` proves `output + 6 = input + symbols`;
`output_length_le` consequently bounds the complete result by twice its input.
Zero indices/values, empty tails, repeated symbols, and arbitrary binary
magnitudes are covered.
`AllDifferentCSPOccurrenceRank.lean` composes that preparation with the complete
rank machine. `occurrenceRankComputableInPolyTime` returns the exact unary rank
while preserving the index, remaining records, and full symbol list.
`countedOccurrenceRankComputableInPolyTime` carries the complete scopes and
original variable count through the same step using the pinned pair-left API.
`CountedOccurrenceRank.input_encode_eq_source` proves its input is exactly the
existing nonempty counted-symbol-section wire; no preassembled query is assumed.
`step_eq_relabelValue` identifies the emitted index/rank pair with the thesis
compiler's canonical relabelling when the source is compiler-produced.
`remaining_step` and `remaining_length` preserve all remaining data and remove
exactly one occurrence. `remaining_encoded_length_balance` proves that the next
source loses the head's index/value bits plus six record-format cells, so its
encoded length strictly decreases even for zeros. The complete output,
including the unary rank, is at most twice the input length.
All adapter and transfer costs are included in the composed polynomial.
`AllDifferentCSPOccurrenceEmit.lean` now converts that unary rank and emits the
exact canonical binary `[3,0,index,rank]` record while preserving the remaining
occurrences and complete symbol list. `occurrenceEmitComputableInPolyTime`
proves `12(s+1)^2` steps in the complete ranked-input wire length, including
carry propagation, order restoration, source copying, and stack cleanup.
`OccurrenceEmit.output_length` accounts for exactly six record-format cells;
`output_length_le` bounds the result by the input length plus six. Zero ranks
and indices, empty retained sources, and binary carry growth are included.
`AllDifferentCSPOccurrenceStep.lean` composes query staging, canonical ranking,
and binary emission as `occurrenceStepComputableInPolyTime`.
`countedOccurrenceStepComputableInPolyTime` carries scopes and the original
variable count through that complete step on the existing nonempty counted
section wire. The composed polynomial includes every adapter and transfer;
`12(s+1)^2` is the emitter's bound alone. `output_length_balance` proves that
the only wire-size change is replacing the old value's binary word by the
rank's binary word, and `output_length_le` bounds the complete result by `2s`.
`output_length_eq_record_add_remaining` separates the emitted record from the
remaining source with no extra cells. The remaining source strictly shrinks;
its full symbol list survives, and `record_eq_relabelValue_of_symbols` supplies
the canonical-rank invariant for later suffixes as well as the initial input.
`record_encode_eq` identifies the exact thesis record, and `record_rank_bounds`
proves each actual emitted rank is positive and below `domainEntryPrime`.
`AllDifferentCSPOccurrenceAccumulator.lean` adds the ordered-output update.
`occurrenceAccumulatorComputableInPolyTime` appends the newly emitted binary
record after all prior records while retaining the complete next source, in
`2s+4` steps for the full input wire. The five-stack finite machine charges
each routed cell and each order-restoration pass, clears every work stack,
and handles empty prior output and zero-valued fields. `output_length` proves
that this update adds no cells.
`AllDifferentCSPOccurrenceIteration.lean` composes rank, binary emission, and
ordered append as `occurrenceIterationComputableInPolyTime`, carrying all
prior output through the checked pair adapter and charging its transfers.
`step_length_balance` replaces only the old value bits by rank bits.
`step_budget_le` reserves space for every remaining rank and proves that this
full-state budget never increases. `iterate_length_le_quadratic` bounds every
executable traversal state, including accumulated records, by `2(s+1)^2` in
the original complete wire length; `finish_encoded_length_le_quadratic` gives
the same bound for all final emitted records from an empty accumulator.
`finish_eq_append_map` and `iterate_eq_finish` prove exact ordered traversal
and exhaustion after one step per source occurrence. The compiler-specific
`finish_extracted_eq_relabelValue` and `finish_rank_bounds` identify every
final index/rank with the thesis relabelling and place each rank strictly
between zero and `domainEntryPrime`. Duplicate and zero-valued occurrences
survive; empty input preserves any prior output.
`AllDifferentCSPOccurrenceLoopMachine.lean` now supplies the finite dispatcher.
`source_present` detects remaining occurrence cells, including zero fields;
`body_run` embeds the complete checked body and redirects its halt to the
return transfer. `iteration_cycle` charges `P(s)+2s+2t+4` steps for a cycle
with input/output lengths `s,t` and body polynomial `P`. `exit_run` scans the
exhausted state and returns the accumulated records in `2s+2` steps, discarding
the retained symbols and clearing every work stack.
`AllDifferentCSPOccurrenceLoop.lean` completes the repeated runtime proof.
`OccurrenceLoop.run_bounded` carries the decreasing budget through induction
on remaining occurrences, and `occurrenceLoopComputableInPolyTime` returns
exactly the prior output followed by the ordered canonical-rank records.
With initial bit length `s`, `B=2(s+1)^2` bounds every intermediate state and
the complete machine takes at most `(s+1)*(P(B)+4B+4)` steps. This includes
all body calls, dispatch scans, transfers and the final empty exit.
`AllDifferentCSPOccurrenceInitialization.lean` constructs the empty-accumulator
state in `2s+2` steps, preserving the input wire length. The composed
`occurrenceRelabellingComputableInPolyTime` starts at the existing
occurrence/symbol encoding without requiring any preconstructed loop state.
`AllDifferentCSPRelabelling.lean` then retains scopes and the original variable
count through the checked pair adapter. Its headline
`runtimeCompilerRelabelledSectionsComputableInPolyTime` starts at the actual
Boolean `RuntimeCompilerInput.finEncoding` and returns the exact existing
`CountedSections.finEncoding` with all domain values replaced by thesis ranks.
`CountedRelabelledSections.domains_ofRuntimeSystem` proves that correspondence;
scopes, occurrence order, repetitions, and variable count are preserved, and
`rank_bounds` puts every output rank strictly between zero and the selected
domain-entry prime. The complete composed runtime includes source preparation,
symbol extraction, initialization, the whole loop and both retained-section
adapters; the displayed loop polynomial alone is not the whole compiler cost.
The pair-loop composition below now constructs deduplicated primal edges.
The positive-row scan, row assembly and objective serialization are checked
below, together with computed variable/prime header attachment and the final
`all_different_csp` theorem. The full corollary is **Complete**.

`AllDifferentCSPPrimalEdges.lean` now defines an executable bounded pair scan
from the retained variable count and scope lists. `PrimalEdgeEnumeration.enumerate`
emits increasing endpoints in strict lexicographic order, so scope repetitions,
shared edges and repeated entries cannot duplicate an edge. The theorem
`enumerate_eq_sorted_primalEdges` identifies the exact ordered list with the
semantic compiler's sorted primal graph, including its treatment of out-of-range
scope entries. `enumerate_relabelledSections` connects the scan input to the
completed relabelling stage. `enumerate_length_le` bounds the list by `n^2`
for `n` explicitly listed variables. These executable semantics and size
results are realized by the complete finite pair loop below, with a checked
polynomial runtime from actual compiler input. The complete positive-row scan
and row assembly are documented below.

`AllDifferentCSPNegativeRows.lean` adds checked endpoint-pair and negative-row
section encodings by reusing the counted-row codecs. Its
`negativeRowsComputableInPolyTime` reuses the complete scope-tagging machine:
`[2,i,j]` becomes the exact raw negative residual row `[3,1,i,j]` in at most
`20(s+1)^2` steps for the supplied edge-stream wire length `s`. Decoders check
pair arity, tags and row exhaustion. `NegativeRows.rows_enumerate_eq` and
`outputEncode_enumerate_eq` give exact agreement with the semantic compiler's
ordered negative rows; `pinningWeight_eq_edgeCount` also connects edge counting
to its positive pinning weight. `outputEncode_length` charges exactly two added
cells per edge. `compiler_output_length_le_cubic` bounds the whole negative
section by `9(s+1)^3` in the actual Boolean compiler-input length. The finite
emitter starts with an already enumerated edge list. The pair loop and
projection below now construct that list and compose this emitter from actual
compiler input. Positive rows, full objective assembly and prime composition
are checked in the final stages below.
`AllDifferentCSPRowCount.lean` now reuses the existing row-counting machine
on the original domain rows. `domainVariableCountComputableInPolyTime`
retains every domain cell and constructs the exact unary variable count in
`20(s+1)^2` steps for payload length `s`, including empty domains.
`completeDomainVariableCountComputableInPolyTime` includes removal of the
checked outer count. `DomainCountedPayload.encode_retain_length_le` bounds
the complete retained payload and tally by `2s`.
`AllDifferentCSPBoundedSections.lean` carries that computed tally and every raw
scope through the complete domain-relabelling path using existing pair
adapters. Its headline
`runtimeCompilerBoundedRelabelledSectionsComputableInPolyTime` starts at the
actual Boolean compiler input and produces exact thesis-ranked occurrences,
the unary variable count, and unchanged scopes. `toCountedSections_ofRuntimeSystem`
identifies the result with the established relabelling semantics.
`variableCount_le_encode_length` holds for every value of this checked
intermediate encoding, so `candidates_length_le_square` bounds the complete
pair grid by its actual input length squared. `negativeRows_length_le_cubic`
also bounds the negative-row target in this intermediate length. These size
lemmas prepare the missing finite pair scanner; they do not assert its runtime.
Empty domains, an empty occurrence stream, and zero variables are covered.

`AllDifferentCSPScopeQueries.lean` now constructs both endpoint-membership
queries for one scope from a checked serialized endpoint-pair/scope input.
`scopeQueriesComputableInPolyTime` proves the finite routing machine takes at
most `3s+3` steps in the complete input length, including copying every scope
cell twice, restoring both query orders and clearing all scratch stacks.
`ScopeQueries.output_length` charges exactly one additional copy of the scope;
`output_length_le` bounds the entire paired output by `2s`.
`AllDifferentCSPScopeCooccurrence.lean` composes this preparation with both
existing serialized membership calls, the checked pair adapters, and a fixed
finite conjunction of their two result cells.
`scopeCooccurrenceComputableInPolyTime` supplies a genuine finite-machine
polynomial bound for the complete one-scope predicate; copying, transfers and
cleanup are included. `scopeCooccurrence_correct` identifies its answer with
the singleton-scope predicate in the exact primal-edge enumeration.
`ScopeCooccurrence.adjacent_cons` specifies the outer OR of these same-scope
answers, and `query_length_le` bounds each bounded-pair/scope query by twice the
full retained intermediate wire length. `scopeCooccurrence_steps_le` then
bounds the actual composed predicate steps by its polynomial evaluated at `2s`.
The pair scan still supplies the separate `i < j` condition. Checked examples
distinguish endpoints in different scopes from a pair occurring in one scope, including
zero, repeated entries and empty scopes.

`ScopeHead.inputFinEncoding` now checks a nonempty contiguous scope section,
without requiring an externally supplied split. `scopeHeadComputableInPolyTime`
reuses the existing source parser at its first-row entry point to separate the
first counted scope from the exact remaining section in at most `20(s+1)^2`
steps. Every work stack is clear at halt. `ScopeHead.output_length` proves
that the split changes only alphabet tags, and `tail_length_lt` proves strict
progress even when the removed scope is empty. Removing the isolated scope's
count and retaining both endpoints now compose as described below.

`AllDifferentCSPScopePayload.lean` reuses the pinned counted-row header-removal
machine with a new proof for one scope's arbitrary entry fields.
`scopePayloadComputableInPolyTime` removes only that scope's count in at most
`2s+1` steps, including empty scopes and complete cleanup.
`AllDifferentCSPScopeExtraction.lean` composes the split and header removal,
then uses the pinned pair adapters to retain both binary endpoints and every
later scope. `scopeExtractionComputableInPolyTime` starts with one contiguous
nonempty counted section and includes parsing, copying, transfers and cleanup
in its standard finite-machine polynomial bound. `output_length_balance`
charges precisely the removed count bits and delimiter; `remaining_length_lt`
proves strict progress, and `query_length_le` bounds the next membership query
by the actual incoming state length. `adjacent_step` connects the extracted
head and unchanged tail to the exact primal-edge recurrence.

`AllDifferentCSPScopeRouting.lean` now constructs both the predicate query and
its continuation, duplicating the binary endpoints while preserving the exact
head and tail order. `scopeRoutingComputableInPolyTime` proves `3s+3` steps
including restoration and scratch cleanup. `ScopeRouting.output_length`
charges exactly one extra copy of the two endpoints and bounds output by `2s`.
`AllDifferentCSPScopeTest.lean` composes extraction, routing and the existing
co-occurrence machine through the pinned pair-left adapter.
`scopeTestComputableInPolyTime` starts at the unsplit nonempty counted section
and returns the first scope's answer with both endpoints and the entire tail.
No split, copied index or membership answer is supplied externally.
`ScopeTest.output_length_balance` accounts for replacing the first counted
scope with one Boolean cell, so the complete result never grows, including
empty scopes. `result_eq_true` and `adjacent_step` give the exact same-scope
semantics and primal-edge recurrence.

`AllDifferentCSPScopeAccumulator.lean` combines the old and tested answers by
Boolean OR, copies the full retained state in order, and clears all scratch
stacks in at most `2s+3` steps. It removes exactly one Boolean cell.
`AllDifferentCSPScopeIteration.lean` composes extraction, query construction,
both membership tests and accumulation as `scopeIterationComputableInPolyTime`.
`nonempty_encode` proves that a nonempty loop state already has the exact
iteration wire format. `adjacent_invariant` preserves the accumulated answer
OR the remaining adjacency question. `output_length_balance` charges the
precise counted head removed, and `output_length_lt` proves strict progress
even for empty scopes. The executable recursion `finish` agrees with the exact
primal-edge predicate by `finish_false_eq_adjacent`, including repeated and
empty scopes. `AllDifferentCSPScopeLoopMachine.lean` now supplies the finite
dispatcher: it scans for counted scope cells, loads the complete iteration,
returns its output in order, and clears all work stacks on exit. An empty
scope has a count delimiter and cannot be mistaken for an exhausted list.
`AllDifferentCSPScopeLoop.lean` proves the complete repeated execution.
`scopeLoopComputableInPolyTime` computes the accumulated adjacency answer in
at most `(s+1) * (P(s)+4s+4)` steps, where `P` is the checked iteration's
polynomial and `s` is the original full state encoding length. The bound
includes scans, loading, all body calls, return transfers, and final cleanup.
`scopeLoop_adjacent_outputsInTime` proves exact adjacency from a false initial
accumulator. `AllDifferentCSPScopeInitialization.lean` now constructs that
false accumulator from the bare serialized endpoints and counted scope section
in `2s+2` steps, adding exactly one cell. Its composed
`scopeAdjacencyComputableInPolyTime` decides whether both endpoints occur in
one common scope, including initialization, all scope tests and cleanup.
`scopeAdjacency_query_length_le` bounds the complete query by twice the
retained intermediate length for a pair bounded by its unary variable tally;
`scopeAdjacency_steps_le` supplies a uniform polynomial bound for that call.
`AllDifferentCSPPairQueries.lean` now constructs strict-order and complete
adjacency queries from the serialized candidate-pair state. Its checked
`PairQueries.inputFinEncoding` retains binary endpoints, ranked occurrences,
the unary variable count, full scopes and previously emitted edge rows.
`pairQueriesComputableInPolyTime` copies and restores every required cell in
`4s+4` steps and clears all scratch stacks. `PairQueries.output_length` charges
two extra endpoint copies and one complete scope copy; output is at most `3s`.
`AllDifferentCSPPairTest.lean` composes those queries with the existing binary
comparison, full adjacency traversal and finite conjunction.
`pairTestComputableInPolyTime` returns precisely the increasing-endpoint,
same-scope filter while retaining the complete state, adding one answer cell.
`accept_iff_mem_enumerate` identifies it with the checked edge enumeration for
bounded candidates, and `accept_ofRuntimeSystem` connects it to the thesis
primal graph. `state_length_le_cubic` bounds a candidate state with at most
`n^2` bounded emitted edges by `12(s+1)^3` cells in the original retained-section
length `s`; `pairTest_bounded_steps_le` supplies the corresponding uniform
polynomial bound for a complete call. These are conditional bounds for the
outer loop. `AllDifferentCSPPairInitialization.lean` now constructs the exact
zero-endpoint, empty-edge state in `2s+2` steps, preserving its wire length.
`runtimeCompilerPairInitializationComputableInPolyTime` composes this from the
actual Boolean compiler input, including complete domain relabelling and unary
variable counting. `zero_edges` checks that zero variables yield no candidates,
even if malformed scopes mention indices. `AllDifferentCSPPairAdvance.lean`
now defines the executable conditional emission and row-major counter step.
`afterTest_invariant` preserves bounded counters, a bounded accumulated row
count, sound edge membership and strict output order. `advance_budget` removes
exactly one candidate from the grid budget; `run_position`, `run_exhausted` and
`run_stable` prove that `n^2` steps visit the entire grid and then stop changing.
`run_edges_eq` proves exact list equality with the existing deduplicated edge
enumerator, and `run_ofRuntimeSystem` connects this to compiler-produced input.
`iterate_length_le_cubic` bounds every state, including terminal and zero-variable
states, by `12(s+1)^3`; `iterate_test_steps_le` bounds complete predicate calls
uniformly in the original section length with no external invariant assumptions.
The executable scan's cycle count is at most `s^2`.
`AllDifferentCSPPairEmit.lean` now realizes conditional edge emission as a finite
machine. `pairEmitComputableInPolyTime` consumes the computed answer bit and
appends exactly the counted `[2,i,j]` row when true, preserving endpoints,
ranked domains, the unary bound, scopes and previous edge order. The bound
`4s+5` includes every copy, all five row framing cells and scratch cleanup;
`output_length_le` bounds the complete result by `2s+5`.
`PairEmit.afterTest_eq` identifies this result as the exact retained portion of
the abstract advancement step. `AllDifferentCSPPairFilter.lean` now composes
testing and emission: `pairFilterComputableInPolyTime` computes its own decision
from serialized endpoints and scopes, with all transfers included.
`mem_rows_iff_primalEdges` gives the exact old-or-new edge membership condition
on compiler-produced sections. `output_length_le_cubic` preserves the original
`12(s+1)^3` bound after filtering a reached active state, before counter advance;
`pairFilter_iterate_steps_le` uniformly bounds complete calls along the semantic
scan. `exhausted_eq` confirms that filtering the terminal `(n,0)` state changes
nothing, including zero variables. `AllDifferentCSPPairCounters.lean` now implements both counter actions.
`pairInnerCounterComputableInPolyTime` increments the second binary endpoint;
`pairOuterCounterComputableInPolyTime` resets it to canonical zero and increments
the first. They reuse the pinned successor and pair adapters, preserving every
retained section and edge. The reset pass takes `2s+2` steps including cleanup;
either continuation adds at most one encoded cell. `PairCounters.nextPair_eq`
identifies the two actions with the branches of the abstract row-major step.
`AllDifferentCSPPairStepBranches.lean` composes each counter action with the
complete computed filter and emitter. `pairInnerStepComputableInPolyTime` and
`pairOuterStepComputableInPolyTime` execute those complete branches, including
all transfers. `run_succ_eq` identifies the correct branch with the next
semantic scan state; its invariant, one-candidate budget decrease and cubic
wire bound follow without a new assumed invariant. `final_outer` proves the
last active outer call reaches `(n,0)` with exactly the complete ordered edge
list, for every positive `n`. Both complete branch calls have uniform polynomial
bounds in the original retained-section length.
`AllDifferentCSPPairBound.lean` now computes a binary copy of the retained unary
variable count. Its preparation pass takes `3s+3` steps, preserves the complete
scan state, and feeds the existing structural-header machine with an empty
payload. `unaryBoundComputableInPolyTime` reuses that machine's checked carry
loop in `8(n+1)^2` steps for unary length `n`; no new arithmetic machine is
assumed. `pairBoundComputableInPolyTime` composes preparation and counting,
including transfers and cleanup; its complete output has at most `2s+1` cells.
`AllDifferentCSPPairControl.lean` now implements both control predicates:
`pairActiveComputableInPolyTime` computes `i<n`, and
`pairContinuesComputableInPolyTime` computes `j+1<n`, from the complete original
state. The bound conversion, endpoint copy, successor, binary comparison,
transfers and cleanup are internal. The finite query router costs `5s+5` for
its bound-bearing input; each completed test adds exactly one answer cell and
preserves the original state. `PairControl.advance_eq` identifies the two
computed answers with the exact scan recurrence; `run_active_iff` proves
exhaustion occurs after precisely `n^2` cycles, including zero variables.
Both complete tests have uniform polynomial bounds in the original retained
section length.
`AllDifferentCSPPairGate.lean` now provides checked conditional calls on the
Boolean/pair-state wire. `PairGateMachine.skip_run` returns every cell unchanged
in `2s+2` steps without entering the body; `call_run` invokes a supplied checked
state transformer with its original step count plus `2s+2t+4` routing steps for
input/output lengths `s,t`. `computableInPolyTime` uses the pinned generic
output-size bound to include all routing and scratch cleanup in a polynomial.
`AllDifferentCSPPairDispatch.lean` composes the actual continuation test with
complementary gates that preserve the original answer, so exactly one complete
inner/outer branch runs. `PairDispatch.selectedComputableInPolyTime` removes
the temporary answer using a checked `2s+2` erasure pass.
`PairDispatch.computableInPolyTime` additionally computes exhaustion and gates
that whole active step, implementing exactly `PairAdvance.advance` on every
checked state. Exhausted states retain every cell, including arbitrary stored
edges; no external decision or well-formedness assumption is required.
`run_step_outputsInTime` gives the exact next semantic state with all dispatch,
body, transfer and cleanup costs bounded by one fixed polynomial evaluated at
`12(s+1)^3` in original retained-section length `s`. Kernel-reduced examples
cover zero/singleton bounds, carry, wrapping, duplicate scopes and an exhausted
state whose endpoints would otherwise pass the edge test.
`AllDifferentCSPPairLoopMachine.lean` supplies the finite repeated controller.
Its body erases the old answer, invokes the complete dispatcher and computes
new active control. `iteration_cycle` charges the full body plus `2s+2t+4`
steps for input/output lengths `s,t`; `exit_run` removes the false answer and
returns the entire terminal state in `2s+2` steps. Every return restores wire
order and clears all scratch stacks.
`AllDifferentCSPPairLoop.lean` proves the total repeated runtime. The checked
internal entry encoding retains the complete initialized state plus one active
bit, rejecting a different state in its decoder. `PairLoop.run_bounded`
charges all remaining grid cells and the final false-answer exit. At complete
entry length `s`, every flagged working state is bounded by `B=12(s+1)^3+1`,
and the loop takes at most `(s^2+1)*(P(B)+4B+4)` steps, where `P` is the checked
complete-body polynomial. `PairLoop.entryComputableInPolyTime` constructs the
zero counters, empty edge list and computed control bit; it is composed with
the loop in `pairEnumerationComputableInPolyTime`.
`runtimeCompilerPairEnumerationComputableInPolyTime` starts from actual Boolean
compiler input and returns terminal counters `(n,0)`, all retained ranked
sections, and exactly the deduplicated primal-edge list. The full composition
includes preparation and entry costs, beyond the displayed loop polynomial.
Zero variables, empty/overlapping/repeated scopes and arbitrary binary values
are covered.

`AllDifferentCSPPairFinalization.lean` removes only the scan counters in
`2s+2` steps. `runtimeCompilerGraphSectionsComputableInPolyTime` returns the
ranked sections paired with the exact ordered graph.
`runtimeCompilerNegativeSectionsComputableInPolyTime` composes the checked
pair-right negative-row emitter from the actual Boolean compiler input,
preserving every ranked section. `GraphSections.negative_encode` identifies
the complete paired wire with the semantic compiler's ordered `unequalRows`;
`negative_length_le_cubic` bounds that whole paired output by `10(s+1)^3` in
the retained-section input length, including both retained data and rows.
`AllDifferentCSPEdgeCount.lean` reuses the complete row counter on the
constructed graph. `EdgeCount.outputsInTime` retains every endpoint and emits
one unary mark per edge in `20(s+1)^2` steps; the complete result is at most
`2s` cells. `runtimeCompilerCountedGraphSectionsComputableInPolyTime` composes
this pass from actual Boolean compiler input, retaining every ranked section.
`CountedGraphSections.count_eq` identifies its computed tally plus one with
the semantic pinning weight.

`AllDifferentCSPPinningWeight.lean` constructs that weight. Its finite
preparation pass appends one tally mark and routes the count in `2s+2` steps,
retaining every edge cell. `pinningWeightBinaryComputableInPolyTime` reuses the
checked binary-header machine and pair-right adapter to count the marks into
an exact reversed raw binary field, including its delimiter. The complete
`runtimeCompilerWeightedNegativeSectionsComputableInPolyTime` starts from
actual Boolean compiler input and returns all ranked sections, the exact
negative rows and the internally computed binary pinning weight.
`WeightedGraphSections.encode_eq` identifies both row and weight fields with
the semantic compiler, while `encode_length_le_cubic` bounds the entire output
by `11(s+1)^3+2` in the complete retained-section length `s`. Empty graphs have
weight one; repeated scopes do not inflate the count; binary carry is included.

`AllDifferentCSPPositiveEnumeration.lean` now specifies an executable scan of
variable indices and ranks bounded by the stored occurrence count.
`PositiveEnumeration.rows_eq_pinningRows` proves exact equality with the
semantic compiler's ordered positive rows, using the computed edge count plus
one as weight. Repeated entries produce one row, and empty domains preserve
later variable indices. `enumerate_nodup` and `enumerate_length_le` prove that
no pair repeats and output count cannot exceed stored occurrence count.
`enumerate_eq_filter` connects the scan to its explicit candidate grid;
`candidates_length_le_wire_quadratic` bounds that grid by `s(s+1)` in the
complete retained-section wire length. This executable specification and semantic/order proof are implemented by
`positiveEnumerationComputableInPolyTime`, described below.

`AllDifferentCSPPositiveBlock.lean` adds a concrete finite machine and checked
input/output encodings for one positive row. `positiveBlock_outputsInTime`
and `positiveBlockComputableInPolyTime` preserve all binary index, rank and
weight fields, prefix exactly `[4,0]`, and clear scratch stacks in `2s+2`
steps. The complete output adds exactly five cells to the three-field input.
`AllDifferentCSPPositiveRows.lean` checks concatenated positive-row blocks;
its decoder rejects negative rows and wrong arities.
`PositiveRows.outputEncode_ofRuntimeSystem` identifies the exact raw output
from weighted ranked sections with the semantic compiler's ordered pinning
rows. `outputEncode_length_le_wire_quadratic` bounds that whole positive
section by `11(s+1)^2` in the complete weighted-section wire length, including
the binary weight field. This is a wire-size theorem; the complete positive-scan runtime is checked
below, as are row assembly, variable/prime header attachment, final framing
and the whole-compiler correctness theorem.

`AllDifferentCSPOccurrenceCount.lean` reuses the checked row-counting machine
on the exact tagged ranked-occurrence wire in `20(s+1)^2` steps. The composed
`runtimeCompilerCountedPositiveSectionsComputableInPolyTime` starts from the
actual Boolean compiler input, counts every stored occurrence, and retains the
unary variable count, scopes, negative rows and binary weight.
`CountedPositiveSections.count_eq` identifies the computed tally with the
original domain-entry count; repeated entries contribute separate tally marks.
The complete retained output is at most twice its weighted-section input
length, and `gridSize_le_wire_quadratic` bounds both numerical scan dimensions
by the actual encoded length for every intermediate value. This constructs
the positive scan's bound; membership traversal and repeated row emission are
checked below, together with variable/prime header attachment and final composition.

`AllDifferentCSPPositiveWeight.lean` now stages the graph compiler's common
binary weight for one selected `(variable, rank)` pair. The concrete
`positiveWeightPrepare_outputsInTime` machine copies and restores the weight
in `3s+5` steps for complete input length `s`, including all field delimiters
and cleanup. `positiveRowWithWeightComputableInPolyTime` composes this pass
with the checked positive-row emitter while retaining the original weight.
`PositiveWeight.row_encode` identifies the emitted component with the exact
counted pinning row; the full row/weight output has at most `2s+7` cells.
`positiveRowWithWeight_steps_le` gives a uniform complete-call polynomial
bound for every bounded candidate in the retained positive-scan state.
The initialized membership decision and complete positive-row traversal are
checked below, together with variable/prime header attachment and final composition.

`AllDifferentCSPPositiveMembership.lean` checks the exact ordered-pair
membership predicate. `contains_cons` requires both fields to match the same
occurrence, and `enumerate_eq_filter` connects it to positive-row selection.
`positiveMembershipExtractionComputableInPolyTime` reuses the existing counted
row extractor and count-removal machine to expose one `[0,index,rank]` payload
while retaining both candidate fields and the exact remaining occurrence
stream. Its checked decoders reject incorrect tags and arities. Extraction
removes exactly three row-count cells; `remaining_length_balance` charges
both removed binary words plus six header/delimiter cells, proving strict
progress even for zero-valued fields. `input_length_le_sections` bounds the
whole candidate query by the retained positive-section wire length. The
ordered-pair comparison and repeated traversal are now checked below.

`AllDifferentCSPPositiveRouting.lean` reuses the existing finite scope router
to copy the candidate and retain the exact occurrence tail in `3s+3` steps.
`AllDifferentCSPPositiveComparison.lean` parses the checked `[0,index,rank]`
head into two separate singleton queries in another `3s+3` finite steps.
`PositiveQueries.output_length_balance` removes exactly the zero-tag delimiter
while preserving all four binary words and both field separators.
`positivePairMatchComputableInPolyTime` executes the existing binary equality
machinery once per coordinate and conjoins the answers, including all parsing,
transfers and cleanup. `PositivePairQuery.equal_eq_true` proves that its result
is true exactly when the ordered pairs agree. Zero coordinates and arbitrary
binary magnitudes are covered. Counted-record testing, OR accumulation and
repeated traversal now compose as described below.

`AllDifferentCSPPositiveTest.lean` composes extraction, candidate copying and
same-record comparison from the original contiguous counted occurrence wire.
`positiveTestComputableInPolyTime` returns that Boolean plus the unchanged
candidate and exact tail. `AllDifferentCSPPositiveIteration.lean` reuses the
checked finite OR accumulator in `2s+3` steps and composes the complete
`positiveIterationComputableInPolyTime`. Each iteration removes precisely the
head's two binary words and six structural cells, so it strictly shrinks even
when both fields are zero. `PositiveIteration.contains_invariant` proves that
the accumulated answer OR membership in the remaining tail stays unchanged.
`finish_false_eq_contains` verifies the executable recurrence, including empty
and repeated records and cross-record false positives.

`AllDifferentCSPRecordLoopMachine.lean` factors the existing scope dispatcher
into one shared finite controller for the exact CSP record alphabet. Both scope
and positive-occurrence loops reuse its scan, call, return and cleanup proofs.
`PositiveLoopMachine.iteration_cycle` runs the complete ordered-pair test and
returns its exact shortened state. `positiveLoopComputableInPolyTime` now
traverses every occurrence, returning the accumulated answer OR exact pair
membership. If `P(s)` bounds one checked body call, the complete loop costs at
most `(s+1)*(P(s)+4s+4)` in its original encoded state length `s`. This includes
all transfers and final query cleanup, even for empty lists or zero fields.
`AllDifferentCSPPositiveInitialization.lean` now reuses the scope initializer
on the identical serialized alphabet, adding the false answer in at most
`2s+2` steps with exactly one extra encoded cell.
`positiveMembershipComputableInPolyTime` composes this pass and the complete
loop from the original serialized candidate and counted occurrence list.
`PositiveInitialization.result_ofRuntimeSystem` identifies acceptance exactly
with membership in that variable's canonical relabelled domain.
`positiveMembership_steps_le` bounds every candidate call by the same polynomial
in the complete retained positive-section length. Empty lists, zero fields,
repeated records, swapped fields and large binary values are checked.
`AllDifferentCSPPositiveCandidateQueries.lean` now constructs the exact
candidate/occurrence query while retaining the entire positive-scan state:
both unary bounds, scopes, negative rows, common binary weight and accumulated
positive rows. `positiveCandidateQueriesComputableInPolyTime` supplies a
four-stack finite machine with bound `3s+3` in complete state length `s`.
`PositiveCandidateQueries.output_length` charges exactly one query copy and
`output_length_le` bounds the output by `2s`; all scratch stacks are cleared.
The caller supplies one serialized state, not an extracted occurrence query.

`AllDifferentCSPPositiveCandidateTest.lean` composes that constructor with the
complete membership decision through the checked generic pair-left adapter.
`positiveCandidateTestComputableInPolyTime` returns the acceptance bit and the
entire original state; its output adds exactly one cell.
`PositiveCandidateTest.accept_ofRuntimeSystem` proves exact relabelled-domain
acceptance, and `filter_eq_enumerate` recovers the existing positive scan in
its precise candidate order. `state_length_le_cubic` bounds every state with
closed candidate bounds and at most a grid of bounded, common-weight rows by
`16(s+1)^3` in immutable-section wire length `s`, including all weight bits.
`positiveCandidateTest_bounded_steps_le` then gives one polynomial bound for
all such complete calls. The reached-state invariants are established by `PositiveAdvance` below;
the repeated finite controller is checked in `PositiveScanLoop` below.

`AllDifferentCSPPositiveCandidateEmit.lean` now consumes the computed answer
and conditionally appends the exact counted positive row while retaining the
candidate, both unary bounds, ranked occurrences, scopes, negative rows,
common binary weight and all earlier positive rows.
`positiveCandidateEmitComputableInPolyTime` implements this with a finite
seven-stack machine in at most `6s+7` steps for complete tested-state length
`s`. Both coordinate fields and the reversed binary weight are copied into
row order; all scratch stacks are empty at halt. `output_length` charges
exactly the accepted row, including its eight tag/delimiter cells and every
weight bit; `output_length_le` bounds the result by `2s+8`.

`AllDifferentCSPPositiveCandidateFilter.lean` composes the complete test and
conditional emitter through the pinned generic sequential-machine API.
`positiveCandidateFilterComputableInPolyTime` now computes one full candidate
filter from its serialized state, including query copying, membership,
weight copying, emission and all transfers. `rows_ofRuntimeSystem` identifies
its output exactly with relabelled-domain membership. Repeated occurrences
produce only one row per candidate. `rows_bounded`, `rows_capacity` and
`rows_nodup` preserve the shared weight, coordinate bounds, grid capacity and
uniqueness under their explicit input/freshness hypotheses.
`PositiveCandidateFilter.state_length_le_cubic` preserves the `16(s+1)^3`
bit bound after emission when a grid slot remains, and
`positiveCandidateFilter_bounded_steps_le` bounds every complete call by one
polynomial in the immutable-section wire length. `PositiveAdvance` below now
establishes capacity and freshness for reached states.

`AllDifferentCSPPositiveAdvance.lean` now gives the executable rectangular
traversal, including its canonical terminal `(variableCount, 0)`.
`run_position`, `run_pair_at`, `run_exhausted` and `run_stable` prove that each
candidate is visited exactly once and that traversal stops after
`variableCount * (occurrenceCount + 1)` visits. `step_invariant`, `fresh` and
`active_capacity` establish the previously required row bounds, common weight,
freshness and capacity for every reached state. `run_rows_eq` identifies the
terminal ordered list exactly with the positive enumeration when the occurrence
header is consistent, and `run_ofRuntimeSystem` gives the actual semantic
compiler's pinning rows. `run_nodup` excludes duplicates. `run_length_le_cubic`
retains the complete `16(s+1)^3` bit bound; `run_filter_steps_le` bounds every
actual finite test-and-emit call by one polynomial in the original section
length. `PositiveScanLoop` below realizes this executable iteration with a
complete repeated finite-machine runtime bound.

`AllDifferentCSPPositiveCounters.lean` supplies both finite binary counter
continuations using the pinned successor, pair-left/right and sequential
machine APIs. `PositiveRankResetMachine.outputsInTime` erases the rank word
in its bit length plus one steps; the pair adapters preserve every other
state field. `positiveInnerCounterComputableInPolyTime` increments rank, and
`positiveOuterCounterComputableInPolyTime` increments index and resets rank.
Each continuation adds at most one bit to the full state. The complete
`positiveInnerStepComputableInPolyTime` and
`positiveOuterStepComputableInPolyTime` compose membership, conditional emission
and the appropriate counter, including all transfers. `PositiveCounters.run_succ_eq`
identifies the required branch of the reached semantic state, and
`positiveInnerStep_run_steps_le` / `positiveOuterStep_run_steps_le` bound each
complete branch by one polynomial in the original section wire length.

`AllDifferentCSPPositiveScanInitialization.lean` now constructs the exact
`PositiveAdvance.seed` with binary candidate `(0, 0)` and an empty positive-row
list. `positiveScanInitialization_outputsInTime` preserves every counted-section
bit in at most `2s+2` steps, with no increase in encoded length and all work
stacks cleared. `runtimeCompilerPositiveScanInitializationComputableInPolyTime`
composes this initializer from the actual Boolean compiler input. The initialized
state satisfies the existing complete reached-state invariant.

`AllDifferentCSPPositiveBound.lean` now selects either retained unary bound
in `3s+3` finite-machine steps, then converts it to canonical binary using the
checked counting and pair-left APIs. `binary_length_le` charges the full bound
copy and retained state by `2s+1`. `AllDifferentCSPPositiveControl.lean` routes
the appropriate candidate coordinate and computed bound into binary comparison
order in `5s+5` steps. `positiveActiveComputableInPolyTime` decides
`index < variableCount`; `positiveContinuesComputableInPolyTime` decides
`rank < occurrenceCount`, including the last-rank transition and zero counts.
Both return the entire original state with just one added Boolean cell.
`PositiveControl.advance_eq` matches these decisions to the existing exact
rectangular traversal; `run_active_iff` gives precisely
`variableCount * (occurrenceCount + 1)` active visits. The two
`*_iterate_steps_le` declarations bound complete calls uniformly by polynomials
in the original retained-section wire length, including count conversion,
comparison, transfers and cleanup.

`AllDifferentCSPPositiveDispatch.lean` now composes the complete finite
rectangular step. `PositiveDispatch.computableInPolyTime` computes exhaustion
and continuation, invokes exactly one membership/emission/counter branch, and
returns exhausted states unchanged. The conditional-call controller and
`decisionEraseComputableInPolyTime` are shared with the pair scan by
parameterizing the retained encoding. Every copy, decision and cleanup is
included; `iterate_steps_le` and `run_step_outputsInTime` bound the complete
next-state call in the original counted-section bit length.

`AllDifferentCSPPositiveScanLoopMachine.lean` and
`AllDifferentCSPPositiveScanLoop.lean` now check the entire repeated scan.
The pair and positive scans share `FlaggedLoopMachine`; each cycle executes
the complete dispatcher and computes the next active bit. `run_bounded`
charges every one of the `n(q+1)` candidate visits and the final false-bit exit.
At loop-entry bit length `s`, set `B=16(s+1)^3+1`: the loop takes at most
`(s(s+1)+1)*(P(B)+4B+4)` steps, where `P` is the checked complete-body polynomial.
`positiveEnumerationComputableInPolyTime` also constructs the seed and control
bit; `runtimeCompilerPositiveEnumerationComputableInPolyTime` includes all
preparation from the actual Boolean compiler input. Its result retains the
ranked sections, negative rows and weight, ends at counters `(n,0)`, and contains
exactly the ordered semantic pinning rows (`result_ofRuntimeSystem` and
`result_outputEncode_ofRuntimeSystem`). `result_nodup` proves uniqueness and
`result_length_le_cubic` bounds the complete retained output. Count consistency
is needed only for the intermediate row-correspondence lemma; the actual
compiler constructs that count internally.

`AllDifferentCSPObjectiveRows.lean` now collects the complete residual-row list.
`objectiveRowsComputableInPolyTime` retains the unary variable count and puts
all positive rows before all negative rows in at most `2s+4` finite-machine
steps, clearing every scratch stack. Its complete output is no larger than
its input. `runtimeCompilerObjectiveRowsComputableInPolyTime` composes this
assembly from actual Boolean compiler input; `ObjectiveRows.assemble_result`
proves exact equality with the variable count and rows of
`compileUsingDomainEntryBound`, including order, weights and multiplicity.
The row decoder checks every tag and arity.

`AllDifferentCSPObjectiveEncoding.lean` now serializes a complete objective
payload into the exact canonical Boolean `RuntimeObjective.finEncoding`.
`ObjectiveEncoding.computableInPolyTime` composes the existing counted-row
traversal, binary outer-header constructor and framing machine. It counts the
variable/prime header as well as every residual row internally: counting takes
at most `20(s+1)^2` steps in payload length `s`, header conversion takes at most
`8(t+1)^2` in counted-wire length `t`, and framing takes at most three times
raw-wire length. The tally-retaining wire is at most `2s`, and the raw wire is
at most `2s+1`. The checked payload already contains the variable/prime header.

`AllDifferentCSPObjectiveHeader.lean` now computes both header fields while
retaining the exact residual rows. `ObjectiveHeader.runtimeCompilerComputableInPolyTime`
starts from actual Boolean compiler input, copies the retained occurrence
count, selects the same prime as `compileUsingDomainEntryBound`, and converts
both that prime and the original variable count to binary. The finite unary
encoding bridge takes `2s+2` steps without changing length; all prime selection,
binary counting and pair transfers are included in the composed polynomial.
`prepare_result` proves exact compiler correspondence, and `output_length_le`
bounds the complete binary-header/row tuple by `3s+4` in terminal scan length.
`AllDifferentCSPObjectiveAssembly.lean` now attaches the computed binary fields
and all residual rows in at most `3s+4` finite-machine steps, adding exactly
three arity cells. `runtimeCompilerComputableInPolyTime` composes the entire
compiler from `RuntimeCompilerInput.finEncoding` to the canonical Boolean
`RuntimeObjective.finEncoding`; no prime, counter, rank, graph or row list is
supplied by the caller.

The final declaration is `AllDifferentCSPEncoding.all_different_csp` in
`AllDifferentCSPCorollary.lean`. It combines that genuine polynomial-time
machine, the `64(s+1)^4` complete output-bit bound, primality and a sufficiently
large prime, attainment, exact minimum-conflict minimizers, and the satisfiable
specialization. `RuntimeObjective.loss` interprets the emitted rows at the
emitted prime and dimension; `compileUsingDomainEntryBound_loss` proves exact
agreement with the dependent semantic objective. The input encoding includes
a checked unary occurrence header and is at most twice the compact input
length plus one. Well-formed inputs have nonempty domains and in-range scope
indices; repetitions use set semantics and conflicts count deduplicated primal
edges. This completes `cor:all-different-csp` under those explicit conventions.

The complete scope-section machine in `AllDifferentCSPScopeMachine.lean`
remains checked. `ScopeSectionMachine.computer` uses five
finite-alphabet stacks. For each count-prefixed row it saves the original
binary count, emits its successor and the scope tag, and copies exactly that
many entries using an explicit binary predecessor loop. It restores any
looked-ahead delimiter before proceeding, preserving empty rows, repeated
scopes, repeated entries, and final-row exhaustion. The exact execution proof
halts with every non-output stack empty.
`scopeSection_outputsInTime` and `scopeSectionComputableInPolyTime` prove the
identity on whole scope lists from `ScopeFieldSection.rowPayloadFinEncoding`
to `ScopeFieldSection.outputFinEncoding` in at most `20 * (s+1)^2` steps for
actual payload bit length `s`. `completeScopeSectionComputableInPolyTime`
uses the pinned generic sequential-composition theorem to run the checked
linear outer-count removal internally, starting from
`ScopeFieldSection.inputFinEncoding`.

The checked scope output interface in `AllDifferentCSPScopeSection.lean`
continues to provide exact decoding, tag rejection, and the `4s` complete
output-size bound. `StructuralFieldStream.encode_eq_header_sections` fixes
the exact record and variable headers followed by the domain and scope
outputs; `raw_encode_eq_reversed_sections` identifies their reverse staging
with the checked raw structural view. Both complete section machines are now
present, and source splitting with both paired section passes now composes
from the actual compiler input. Variable-count extraction and source retention
now also compose from that input and the count survives both section passes.
The structural view now assembles under its checked payload encoding, and a
separate pass retains it while computing the unary outer row count. Binary
header conversion, raw assembly, and the original Boolean framing bridge now
compose from the actual input as
`runtimeCompilerStructuralViewComputableInPolyTime`.

The complete indexed domain-section machine remains checked:
`DomainFieldSection.rowPayloadFinEncoding` parses count-prefixed rows through
exact payload exhaustion, rechecks every row count, preserves empty rows, and
is no longer than `DomainFieldSection.inputFinEncoding`.
`rowFields_injective` proves the outer-count-free payload loses no domain
boundaries. `domainRowPayloadStructuredComputableInPolyTime` repackages the
existing concrete three-stack header-removal pass as an identity machine on
the structured domain list in at most `2s+1` steps.
`domainSectionComputableInPolyTime` consumes that checked payload, maintains
and increments its canonical binary index, and emits exactly
`RuntimeStructuralView.indexedDomainOccurrences` in at most `100(s+1)^3`
steps for payload bit length `s`; empty sections, empty rows, singleton rows,
and index carry growth are all covered by the exact execution proof. The
composed `completeDomainSectionComputableInPolyTime` starts instead from
`DomainFieldSection.inputFinEncoding` and internally runs both verified passes
to the same exact occurrence stream. The accompanying
`occurrences_indexedRowsFrom` theorem advances consecutive indices across all
rows, including empty rows, while `outputEncode_eq_row_outputs` and
`outputEncode_eq_structuralFields` prove that concatenating the already
checked per-row machine outputs is exactly the domain portion of the complete
structural target. `domainFieldRowComputableInPolyTime` remains the checked
quadratic machine for each indexed row, and
`scopeFieldBlockComputableInPolyTime` supplies the intact-scope branch.
`StructuralFieldStream.raw_decode_encode_reverse` still supplies the complete
full-stream target, and the prior quadratic theorem bounds that target in the
actual compiler input bit length. Source splitting, paired domain expansion,
and paired scope processing now compose from that input. The exact structural
view, including its original variable count, now assembles under the checked
payload encoding and also under the original Boolean encoding. The complete
composition includes outer row counting, binary-header staging, and framing;
`binaryPredComputableInPolyTime` already supplies its empty- and
singleton-safe binary countdown operation.

The headline catalogue contains 24 labelled entries: 23 complete and 1
partial, with nothing pending. The remaining partial row has its mathematical
content checked and lacks the Smith-normal-form algorithm and polynomial
running time (`thm:max-polytime`). `cor:all-different-csp` is complete. The clause-wise theorem is complete without
qualification: `CNFNormalisation.lean` normalises arbitrary 3-CNF syntax into
the three-distinct-variable convention and transfers the theorem.

## Post-snapshot formalisation queue

The following statements were added to the active thesis after the 24 July
snapshot. They are queued separately so that the audited 24-statement baseline
and its source commit remain unchanged. All five are now formalised in
[`PhdThesisLean/PrecisionGrowth.lean`](PhdThesisLean/PrecisionGrowth.lean),
and the corresponding checkbox tasks in [`TODO.md`](TODO.md) are complete.

| Thesis label | Status | Lean declaration or remaining work |
|---|---|---|
| `prop:precision-growth-covering` | Complete | `PrecisionGrowth.precision_growth_covering` proves $N_{\mathcal H}(S,k)$ equals the covering number of the prediction set in `ℤ_[p]^m` by closed radius-$p^{-k}$ balls in the product sup metric. `mem_closedBall_iff_toZModPow` identifies same-ball membership with coordinatewise agreement under `PadicInt.toZModPow`, and `coveringNumber_eq_ncard_image` proves the class-counting identity for arbitrary vector sets. |
| `prop:precision-growth-vc` | Complete | `PrecisionGrowth.precision_growth_binary` identifies the precision-one growth function at $p=2$ with the ordinary growth function of the reduced class, and `precision_growth_vc` proves the shattering-defined VC dimension of the reduced class equals the largest $m$ with $\Pi_{\mathcal H}^{(2)}(m,1)=2^m$, via `shatters_iff_patternCount_eq`. |
| `thm:affine-precision-growth` | Complete | `PrecisionGrowth.affine_precision_growth` proves $\Pi = p^{k\min(m,d+1)}$ for the affine class on `ZMod (p ^ K)` reduced to precision $k \le K$: `affine_patternCount_le` bounds every sample through the reduced coefficient vector, and `affine_patternCount_basisSample` attains the bound on the thesis sample $0,e_1,\ldots,e_{r-1}$ padded by zeros. `affine_precision_growth_log` records the base-$p$ logarithm form $E = k\min(m,d+1)$. |
| `prop:tree-syntax-growth-bound` | Complete | `PrecisionGrowth.tree_syntax_growth_bound` bounds the pattern count of `syntaxClass` — any interpretation of a finite shape family with `R` split-rule choices per internal node and `ZMod (p ^ k)` leaf labels — by $\min(p^{km}, \sum_T R^{I(T)} p^{kL(T)})$. |
| `cor:binary-tree-precision-growth` | Complete | `PrecisionGrowth.binary_tree_precision_growth` specialises the bound to ordered full binary trees with at most $n$ internal nodes via mathlib's `Tree.treesOfNumNodesEq_card_eq_catalan` and `Tree.numLeaves_eq_numNodes_succ`, giving $\min(p^{km}, \sum_{i\le n} C_i R^i p^{k(i+1)})$. |

The cardinality equalities and inequalities are the primary Lean interface,
as planned. For the affine theorem the base-`p` logarithm identity
`E = k * min m (d + 1)` is also recorded via `Nat.log`; the real-logarithm
entropy formulas can be derived later if useful.

## Rational witnesses and conditional counting consequences (28 October additions)

Specification: `../phd-thesis/complexity-regimes/eth-addendum.tex`, at thesis
commit `3ed947f5c3f82710ab2e253d235e604e3a9e97de`, SHA-256
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
Audited on 4 December 2026 (Sydney). These additions are separate from the
earlier headline catalogue. `prop:regression-np-complete` is **Complete**.
Semantic attainment, certificate size, verifier runtime, and NP-completeness
are separately checked milestones; the conditional counting consequences remain open.

| Obligation | Status | Checked declaration or remaining work |
|---|---|---|
| Independent-column reduction | Complete (semantic) | `RationalWitnesses.exists_column_reduction` selects exactly `A.rank` distinct original columns, proves their independence and equality of the entire rational prediction spaces. `mulVec_extend` and `extend_eq_zero` prove the original-coordinate embedding with zeros off those columns. Rank zero is included. |
| Contact refinement and rational attainment | Complete (semantic) | `contact_refinement` produces a full independent contact set in the reduced design without increasing any original residual norm. `finite_candidateModels`, `exists_candidate_le`, and `exists_global_minimizer` prove finite-family domination and attainment for arbitrary rational matrices and targets. `threshold_iff_candidate` covers every rational threshold. `exists_affine_global_minimizer` adds the column of ones. |
| Exact determinant representation | Complete (algebraic) | `contact_cramer` proves nonsingularity of the selected row minor and Cramer's formula. `exists_global_minimizer_cramer` exhibits an optimum supported on `rank A` columns whose coefficients are ratios of determinants of a nonsingular `rank A` square minor and its target-column replacements. This is not a coefficient-size bound. |
| Polynomial certificate bit length | Complete (size, ordinary and affine) | `RationalWitnessBounds.commonDen_le_pow`, `cleared_natAbs_le`, `det_size_le`, and `det_ratio_sizes_le` bound denominator clearing, integer determinants and reduced rational fields. `exists_global_minimizer_bits` applies the bound to a genuine global optimum. For actual binary input length `L`, `RationalWitnessEncoding.exists_global_minimizer_encoding` bounds a complete dense certificate by `12L³ + 9L + 1`; `threshold_iff_short_certificate` restricts threshold witnesses to that bound. `exists_affine_minimizer_encoding` bounds the intercept and all coefficients by `28(L+1)³ + 9(L+1) + 1` in the original input length. Binary dimensions, signs, denominators and framing are charged. |
| Fixed-prime valuation of binary magnitudes | Complete (machine primitive) | `FixedDivisorBinary.division_pass` retains quotient and remainder after exactly `2s+2` TM2 steps; `computableInPolyTime` outputs the canonical binary quotient after `2s+3`. `PadicValuationMachine.valuation_run` proves actual repeated binary division computes `padicValNat p n`, including zero. `outputsInTime` and `computableInPolyTime` give at most `4(s+1)²` steps from the standard binary input alone to the library unary output, with both work stacks empty and state reset. `valuation_le_size` bounds that output by `s` bits. Here `s = Nat.size n`; `p` is fixed in the finite control, not another binary input. |
| Intermediate verifier bit lengths | Complete (size and arithmetic correctness) | `RationalVerifierBounds` evaluates unreduced fractions without gcd normalization. `check_correct` proves exact agreement with the thesis loss, for arbitrary thresholds and all shapes. `residual_prefix_bounds`, `norm_power_bounds`, `loss_prefix_bounds` and `comparison_bounds` bound every stored accumulation prefix, norm power and final signed comparison product in actual combined input/certificate length `S` (positive row count). `compareWidth_polynomial` gives `2*size(p)*S³ + 3*size(p)*S² + (size(p)+3)*S + 1` bits for each comparison product. `Fraction.encode_length_le` charges signs and frames. `short_comparison_bounds` specializes to the proved cubic certificate bound; `threshold_iff_short_check` connects the executable arithmetic checker to short witnesses. No complete machine runtime follows. |
| Fixed-base powers and valuation composition | Complete (machine primitive) | `FixedBasePowerMachine.mulBits_encodeNat` and `multiply_run` prove canonical binary multiplication by a fixed positive base, with carry in `Fin p`; `multiplyTime_le` bounds a full pass by `2s+2*size(p)+3` TM2 steps. `power_run`, `outputsInTime` and `computableInPolyTime` compute `p^e` in at most `(2*size(p)+7)(e+1)²` steps from a **unary** exponent. `valuationPowerOutputsInTime` and `valuationPowerComputableInPolyTime` compose the existing binary valuation machine with powering and the checked transfer machine: binary `n` to binary `p^(padicValNat p n)` in at most `(2*size(p)+15)(size(n)+1)²` steps. All work stacks are cleared and control reset. |
| Exact rational norm on binary fractions | Complete (machine component) | `RationalNorm.computableInPolyTime` computes the existing `Fraction.norm p` in the original signed/framed binary input and output encoding for every fixed prime, allowing unreduced fractions and zero. `Prepare.outputsInTime` parses both frames and retains the zero flag in at most `2L+3` TM2 steps. `pairPowerComputableInPolyTime` and `fieldsPowerComputableInPolyTime` execute both valuation-power calls with checked pair retention; `Assemble.outputsInTime` swaps fields, restores frames, handles zero and clears all stacks in at most `5T+5` steps in its tagged input length. Checked composition supplies an actual polynomial TM2 runtime, including all transfers. `assemble_power_prepare` identifies the exact output with `Fraction.norm`; `rationalOutputsInTime` and `rational_value_correct` connect the thesis rational encoding and norm. |
| Fraction-string validity on arbitrary binary inputs | Complete (machine component) | `RationalFractionValidity.valid_iff` proves acceptance exactly for the existing `Fraction.encode` image: canonical binary magnitudes, positive zero sign and positive denominator, permitting unreduced fractions. `field_iff` characterizes framed prefixes with arbitrary unused suffixes. `Machine.step_cfg` connects each abstract transition to one actual finite TM2 step; `run`, `outputsInTime` and `computableInPolyTime` decide validity in at most `3L+10` steps for **every** Boolean string of length `L`. Missing signs/separators/payload, redundant high zeros, negative zero, zero denominators and trailing data are rejected. Both private stacks are emptied and control reset on all paths. |
| Signed integer and final cross-product comparison | Complete (machine component) | `SignedIntegerComparison.computableInPolyTime` compares two concatenated `SmithEncoding.encodeInt` words in at most `2L+1` actual TM2 steps, including sign/frame reading, stack reversals, magnitude comparison and cleanup/reset. All sign combinations, zero and unequal widths are covered. `RationalThresholdComparison.lossComparisonOutputsInTime` consumes the **already computed and serialized** final cross-products and takes at most `16*size(p)*S³ + 24*size(p)*S² + 8*(size(p)+3)*S + 17` steps in original combined input/certificate bits `S`; `loss_answer_correct` identifies the thesis threshold. Product construction is now supplied by `RationalArithmetic` below; malformed-input rejection remains separate. |
| Multiplication of two binary magnitudes | Complete (machine component) | `BinaryMultiplication.run` computes the canonical binary product with a concrete six-stack TM2. `outputsInTime` and `computableInPolyTime` bound all routing, Horner shifts, finite-carry additions, factor restoration and final cleanup by `6(L+1)² + 12(L+1)` transitions, where `L = size(m)+size(n)` is the tagged-pair input length. Both factors vary; no unbounded arithmetic register or runtime hypothesis is used. `output_length_le` bounds the result by `L` bits. This uses the library pair encoding over `Sum Bool Bool`; the following machine compositions bridge to signed/framed integers and fractions. |
| Signed integer multiplication | Complete (machine component) | `SignedIntegerMultiplication.computableInPolyTime` computes the exact signed/framed integer product, including routing, magnitude multiplication, sign retention, canonical zero, output assembly and all adapter transfers. See the 7 November increment below. |
| Fraction multiplication and comparison | Complete (machine components) | `RationalArithmetic.multiplicationComputableInPolyTime` and `comparisonComputableInPolyTime` consume two concatenated original Boolean fraction words. Both products, field routing, pair retention, output serialization and comparison are charged. `Prepare.outputsInTime` proves exactly `2L+10` steps; `Assemble.outputsInTime` proves at most `2T+2`. `crossProductsComputableInPolyTime` constructs the signed comparison input. The product and cross-product pair each have output length at most `L`. `boundedLossComparisonOutputsInTime` bounds this full final phase by an actual polynomial in original combined input/certificate bits, consuming an **already evaluated and serialized loss fraction** and threshold. Unreduced fractions, all numerator signs and zero are included; arbitrary malformed strings are outside the contract. |
| Subtraction of aligned binary magnitudes | Complete (machine component) | `BinarySubtraction.Machine.run`, `outputsInTime` and `computableInPolyTime` compute natural subtraction, returning zero on underflow, in exactly `2L+2` finite TM2 transitions. Here `L=max(size(m),size(n))` is the complete library aligned-pair length over `Option Bool × Option Bool`. Borrow propagation, high-zero removal, canonical empty zero, input/work cleanup and state reset are included. `subtract_borrow` identifies the underflow bit; `output_length_le` bounds output by `L`. Signed addition/subtraction on the original framed words is supplied by the following increment. |
| Signed integer addition and subtraction | Complete (machine components) | `SignedIntegerAddition.run`, `outputsInTime`, `additionComputableInPolyTime` and `subtractionComputableInPolyTime` consume two concatenated `SmithEncoding.encodeInt` words and return the exact sum or difference in that same format. A concrete six-stack finite TM2 takes at most `4L` transitions in all source Boolean bits, including parsing, comparison with digit retention, recovery, finite carry/borrow, high-zero removal, sign selection, framing and cleanup/reset. `output_length_le` bounds the complete result by `L`. No arithmetic-cost premise or adapter runtime assumption is used; arbitrary malformed-string rejection remains outside this encoded-pair contract. |
| Fraction addition and subtraction | Complete (machine components) | `RationalAddition.additionComputableInPolyTime` and `subtractionComputableInPolyTime` consume the original concatenated Boolean fraction words and return exactly the existing unreduced `Fraction.add`/`Fraction.sub` encoding. Three signed products, signed addition/subtraction, source duplication, denominator projection, preservation and every adapter transfer are charged. `Copy.run` takes exactly `3L+3` steps; `Right.run` takes `u+2v+2` for its tagged component lengths. `assemble_operation` proves exact serialization; `value_correct` gives rational semantics; `output_length_le` bounds the full result by `2L`. No arithmetic-cost or runtime premise is supplied. Malformed-input rejection and iteration across regression data remain separate. |
| Repeated fraction summation | Complete (machine component) | `RationalSum.computableInPolyTime` and `sumComputableInPolyTime` run a uniform finite TM2 over an initial fraction and a runtime-length delimited list. Every addition, delimiter, transfer, tail retention and final output is charged. An additive source-width budget bounds every accumulator prefix; the complete time is `(L+1)*(P(8L+6)+24L+24)` in actual serialized length, where `P` is the proved addition-machine polynomial. `boundedLossOutputsInTime` specializes to the already serialized norm list and charges summation against original combined input/certificate bits. Norm-list production from serialized residuals is supplied by the following increment; residual computation is supplied by the internal checker below; original parsing remains pending. |
| Norm-list traversal and summed loss from residuals | Complete (machine components) | `RationalNormList.computableInPolyTime` maps the original binary norm machine over a runtime-length delimited fraction list, preserving order and multiplicities and producing the exact summation encoding. All calls, tail/prefix preservation, transfers, delimiters, reversal and the six-symbol zero prefix are charged. In complete source length `L`, time is `(L+1)*(P(L)+(8*size(p)+2)*L+20)` and output length is at most `(4*size(p)+8)*L+6`. `sumComputableInPolyTime` composes this with actual fraction summation; `boundedLossOutputsInTime` returns the exact stored loss fraction from serialized residuals in polynomial original combined input/certificate length. Residual-list generation is supplied below; original parsing remains open. |
| Runtime-length dot products and one complete residual | Complete (machine components) | `RationalDotProduct.computableInPolyTime` traverses an internal delimited list of fraction pairs, computes every product, and emits the summation format in `(L+1)*(P(L)+4L+6)` steps; output length is at most `L+6`. `sumComputableInPolyTime` includes actual accumulation. `RationalRowResidual.computableInPolyTime` retains the response while evaluating that dot product, removes pair tags in `2T+2` steps, and subtracts. `evaluate_row` proves equality of the exact unreduced fraction with the original left-subtraction residual; `boundedRowOutputsInTime` charges this complete arithmetic phase polynomially in original combined bits `S`, using a source bound `8S²+11S+3`. The source response and paired columns must already be serialized; pairing and the loop over all observations are supplied below; original parsing remains open. |
| Separate row/certificate column pairing | Complete (machine component) | `RationalColumnPairing.computableInPolyTime` consumes two separately serialized delimited fraction lists and produces the exact paired-column format in at most `3L+2` finite TM2 steps. `rejectsInTime` clears both source tails and any partial output on unequal list counts within `3L+5`; the rejection word cannot encode a paired fraction list. Empty lists, signs, unreduced fractions, order and multiplicity are retained. `rowComputableInPolyTime` composes pairing with the response-preserving residual evaluator; `boundedRowOutputsInTime` charges the complete per-row phase in original combined bits through source bound `8S²+12S+3`. The following increments close certificate reuse, row-source assembly and the outer arithmetic loop; extracting these lists from the original binary record remains open. |
| Certificate reuse and observation source assembly | Complete (machine component) | `RationalCertificateBroadcast.computableInPolyTime` takes one certificate plus runtime-many internally serialized rows, restores the certificate after each copy, and outputs all separated row words in order. At most `3L²+8L+5` actual TM2 steps and `L²+L` output symbols. `source_length_le` gives `L≤2S` in original bits; `regressionOutputsInTime` proves bound `12S²+16S+5`, and `regression_output` matches the existing per-row evaluator input exactly. Empty shapes, signs, unreduced fields and multiplicities are covered. The following increment executes the row evaluator; original-record parsing remains open. |
| Residual traversal and complete internal checker | Complete (machine components) | `RationalResidualList.computableInPolyTime` executes pairing and residual arithmetic over runtime-many framed rows in `(L+1)*(P(L)+2Q(L)+2L+6)` actual TM2 steps; `Q(L)=L+P(L)*machinePushBound` follows from the checked row machine. `RationalRegressionInternal.computableInPolyTime` composes single-certificate broadcast, traversal, exact norms/sum, threshold retention and comparison. `outputsInTime` charges a full internal source of at most `3S` symbols in original combined bits `S`; `check_correct` matches the thesis. Empty shapes, arbitrary rank, signs, unreduced fractions, order and multiplicity are covered. Equal column counts are a typed source contract; the whole binary verifier below now supplies it from actual successful parsing. |
| Retaining binary fraction and count prefixes | Complete (machine components) | `RationalFractionPrefix.Machine.computableInPolyTime` parses one original signed/framed fraction from every raw Boolean word in at most `4L+10` TM2 transitions. Success retains the exact fraction and untouched suffix with one delimiter; failure emits the empty word. `naturalComputableInPolyTime` handles canonical binary natural prefixes, including zero, in `4L+11`. Both bounds include malformed inputs, copying, cleanup and state reset. The natural value remains binary; its numerical bound and record-count compatibility are not checked here. |
| Bounded count and counted-list parsing | Complete (machine components) | `BoundedBinaryCount` rejects malformed/oversized binary counts before unary allocation and preserves the payload. `RationalCountedList.computableInPolyTime` validates exactly the declared number of fractions on every raw binary word, retaining their bits, order and suffix. See the 19/20 November increments below. |
| Rectangular data validation and row partitioning | Complete (machine component) | `RationalRectangularFields.output_fields_success_iff` and `output_fields_nil_iff` prove acceptance/rejection exactly by the actual field count `r*(d+1)`. The six-stack finite TM2 takes at most `4rd+21r+3d+4M+10` transitions in parsed payload length `M`, with header loading, column-counter restoration, suffix retention and complete failure cleanup. `computableInPolyTime` gives `32(L+1)²` in the complete unary-header/stage input length; output length is at most `M`. `output_original_data` matches the preceding counted-list output to the existing internal observation encoding, up to a fixed alphabet renaming. `originalDataOutputsInTime` charges this stage by `4S²+32S+14` in original combined bits. The subsequent record-parser and whole-verifier entries close original routing, certificate-count agreement and checker composition. |
| Total original binary record parser | Complete (machine component) | `RationalRecordParser.computableInPolyTime` executes all dimension/data parsing, rectangular validation, row preservation during threshold/certificate validation, exact certificate count, final exhaustion and joint rejection. `output_success_iff` with `RationalRecordValidation.validated_iff` characterizes success on every raw word. Failure emits the empty word; success retains exact internal rows and certificate/threshold fields. Output is at most `16L+14`; `originalOutputsInTime` charges the complete parser to original combined bits. |
| Polynomial-time verifier on binary rational data | Complete (whole machine) | `RationalRecordSource.exists_source` supplies a compatible typed source for every successful raw parse. `RationalRecordAssembly.Machine.outputsInTime` reorders retained fields in at most `2L+5` actual TM2 steps, including rejection output and cleanup. `RationalBinaryVerifier.computableInPolyTime` composes the complete original binary parser, assembly and internal arithmetic. `check_invalid` rejects malformed records; `check_stored_values` covers unreduced fractions; `check_correct` and `originalOutputsInTime` match the thesis in `P(totalBits)`. `shortOriginalOutputsInTime` gives `P(12L³+10L+1)` in original instance bits for short witnesses; `threshold_iff_short_verifier` joins the semantic and size results. No external runtime hypothesis. |
| Ordinary binary rational NP membership | Complete | `RationalRegressionNP.inNP` instantiates the pinned library NP class with arbitrary Boolean certificates, soundness for every word, the bound `12L³+9L+1`, and the complete polynomial-time machine. Pair tags are physically removed in `2S+2` transitions; composition transfers are charged. `accepts_original_iff` matches the rational threshold problem for every positive-row instance, including zero columns. |
| Affine binary rational NP membership | Complete | `RationalAffineNP.inNP` uses original instance bits and arbitrary Boolean certificates, with bound `28(L+1)³+9(L+1)+1`. `RationalAffineData` physically inserts the unit column and increments the retained count in at most `10M+4` stage transitions. The complete parser, certificate validation, arithmetic and transfers have a polynomial clock in original combined bits; `accepts_original_iff` gives the affine objective exactly. |
| Ordinary and affine binary rational NP-completeness | Complete | `RationalRegressionComplete.computableInPolyTime` executes the exact sparse-to-dense binary encoding bridge in `50000(L+1)^4` TM2 transitions, including record assembly and transfers. `ordinary_NPComplete` and `affine_NPComplete` compose existing hardness with the independently checked memberships. `RationalPositiveComplete.ordinary_NPComplete` and `affine_NPComplete` enforce exactly the thesis dimension boundary r,d ≥ 1, with the same literal bits and verifier machines; `ordinary_accepts` and `affine_accepts` identify the original matrix objectives. |
| `prop:sparse-compiled-subexp` | Partial | `RationalDomainCNF.rational_cnf` starts from explicitly listed rational domains with union size ≤q and coordinate predicates of arity ≤a. It constructs injective q-bit codes, preserves predicate occurrences and exact threshold counts, and gives unique gate extensions and O(n+m) variables/clauses for fixed q,a. This completes the finite-domain counting-preserving 3-CNF size obligation. `CircuitBinaryCNF.rational_binary_cnf` now provides executable consecutive numbering, canonical binary output, parser round trips and a charged output-length bound with the same exact counts. `FiniteObjectiveInput.compile_correct` now supplies canonical binary input with explicit finite truth tables and exact objective-threshold counts; `compile_output_length` bounds binary output quadratically in complete input length for fixed q,a. Compiler machine runtime and explicit-counter optimisation/counting/recovery time/space transfers remain open. |
| `cor:compiled-subexp-approx` and applications | Pending | Uniform sampling with multiplicities, error/failure bounds and bounded sampling runtime; signed clauses, list-colouring and positive Max-Cut instantiations, with floor counts distinguished from nonzero-conflict optima. |
Correspondence: `RationalWitnesses.loss_eq_thesis` identifies the Lean objective
with `sum_i |y_i - (A beta)_i|_p`. The proved semantic statements are stronger
in dimensions: they allow empty rows/columns as well as the thesis's positive
dimensions. They impose no full-rank, distinct-row, consistent-response, or
minimizer-existence hypothesis. Indexed rows retain multiplicity. The candidate
family is finite only after selecting a column basis and zeroing the unused
coordinates; no finiteness claim is made about all minimizers of a deficient
design. Column selection is semantic, not a polynomial-time algorithm.

The size proof uses `b = dataBits (inputData A y)`, the sum of binary
numerator-magnitude and denominator lengths. The common denominator product is
at most `2^b`, cleared integer magnitudes are at most `2^(2b)`, and each
rank-`s` determinant has magnitude length at most `s*(2b + Nat.size s) + 1`.
Canonical rational reduction cannot increase either field. These coefficient
bounds allow empty shapes. The **dense serialized** bounds require `r > 0`,
as the thesis does: with binary dimensions and no rows, arbitrarily many zero
coordinates would otherwise have an uncharged dense output cost. No positivity
assumption on `d` is needed. The affine proof charges the added ones against
the original input (`affineData_bits` adds exactly `2r` payload bits).
The serializers are concrete; neither parser efficiency nor a uniform machine
follows from these length and round-trip theorems. No thesis claim was changed.

The proof reuses `RegularisedCandidates.hindependent_contact_refinement` and
`hfinite_candidateModels`; mathlib's `exists_linearIndependent'`,
`Matrix.range_mulVecLin`, row-independence/invertibility equivalence, and
adjugate identity supply the linear algebra. The size proof additionally uses
mathlib's Leibniz determinant bound, factorial/power bounds, `Nat.size`, and
divisibility of canonical rational fields. The earlier semantic/size audits
and the eighteen division/valuation endpoint audits use only `propext`, `Classical.choice`, and `Quot.sound`.
The new machine theorem checks the repeated-division ingredient in the
thesis proof of `prop:regression-np-complete`. Each long-division digit transition
uses only a remainder in `Fin p` and finitely many Boolean flags, so the
control arithmetic is a finite lookup at fixed `p`. The quotient is kept in
canonical binary, and its bit length strictly decreases on each positive
exact division. The exact runtime recurrence charges both scans, all empty
checks, the terminal failed division and quotient cleanup. Its quadratic bound
is in the supplied **binary** magnitude length, not in the integer value.
The valuation output is explicitly unary and has at most that length; this
is suitable for subsequent norm computation but is not yet a complete rational
input verifier. No uniform-in-`p` claim is made. Neither ordinary nor affine
NP membership follows yet. No thesis correction was needed or made.

The 1 November increment discharges the intermediate-width obligation for a
specific exact arithmetic evaluation. `Fraction` stores an integer numerator
and a positive natural denominator, without requiring coprimality. Addition,
subtraction and multiplication use cross-products; `Fraction.value_norm`
proves that `p^(v_p denominator) / p^(v_p |numerator|)` is the exact norm of
any nonzero stored fraction, with zero handled separately. No gcd is needed.
This is executable Lean arithmetic, not a finite-machine implementation.

For `S = length(encodeInput A y B) + length(encodeRats beta)`, put
`R = (S+1)(2S+1)`, `Q = size(p)*R+1`, and `F = 1+S*(Q+1)`.
Every original coefficient product has field width at most `2S`; each
left-to-right residual prefix has width at most `R`; each norm and each
power prefix used to compute it has width at most `Q`; and every accumulated
loss prefix has width at most `F`. Both final comparison cross-products have
width at most `F+S`. Generic cross-product bounds also bound the temporary
arithmetic products. A raw fraction with both fields bounded by `h` has at
most `4h+3` encoded bits, including sign and framing. All these bounds are on
unreduced fields; cancellation is not assumed. Substituting the existing short
certificate bound gives `S ≤ 12L³+10L+1`, hence a degree-nine size bound in
original input length. These are bounds on stored numbers, not operation counts
or execution times. `r > 0` charges dense dimensions, as in the thesis;
`d = 0`, rank deficiency, repeated/conflicting rows, negative thresholds and
zero residuals remain covered. Arithmetic correctness itself permits `r = 0`.
The independent endpoint audit includes the checker, valuation, certificate and
hardness declarations and uses only the standard foundational axioms.
No mathematical discrepancy with `prop:regression-np-complete` was found.
The remaining work is the explicit machine implementation/composition and
hardness encoding bridge, rather than another semantic or width proof.

The 2 November increment closes fixed-base powering and its **actual machine
composition** with binary valuation. Multiplication processes little-endian
bits with carry in `Fin p`; each control transition is a finite lookup for
fixed `p`. The final carry is emitted bit by bit, then the result is reversed
into canonical binary. `scanTime`, `multiplyTime` and `powerTime` describe exact
executions, charging empty checks, carry emission, reversals, loop control and
halting. `mulBits_encodeNat` includes zero magnitudes and arbitrary initial
natural carries; the machine uses bounded carries. The power machine permits
any positive fixed base, including one, and exponent zero returns one.

The standalone exponent is **unary**, exactly the encoding produced by
`PadicValuationMachine`. This does not assert polynomial time in arbitrary
binary exponents. The composed `valuationPowerOutputsInTime` uses
`valuation_le_size` and the library's checked `compositionMachine_outputsInTime`
(including `4v+4` steps for transfer of `v` unary valuation marks) to obtain the
explicit quadratic bound in the original binary magnitude length. The output
is the canonical binary encoding of `p^(padicValNat p n)` and has at most
`size(p)*size(n)+1` bits. For `n=0`, mathlib's valuation convention gives output
one; the existing `Fraction.norm` handles a zero numerator separately. Thus
the component matches both power fields in the thesis verifier's exact norm
formula, without asserting that their extraction, assembly, or the rest of the
rational verifier has been implemented. No new thesis assumption or correction
is needed, and no uniform-in-`p` runtime is claimed.

The 3 November increment closes the **complete exact-norm machine component**.
`RationalNormRouting.lean` reads the existing `Fraction.encode` bitstream: a
sign, framed binary magnitude, then framed positive denominator. Unary frame
lengths are held on a work stack, never in an unbounded control register. The
canonical numerator payload is empty exactly for zero. Its exact routing run
is `3*(a+b)+9` steps for payload lengths `a,b`, at most `2L+3` in the actual
input length `L=2a+2b+3`. `decodeFraction_encode` retains unreduced fields and
proves the new bundled encoding is the existing wire format.

`RationalNormMachine.lean` composes this router, the two existing binary
valuation-power machines, the checked left/right pair adapters and the output
assembler. The zero flag survives both calls. `RationalNormAssembly.lean`
swaps the fields into numerator `p^(v_p denominator)` and denominator
`p^(v_p |numerator|)`, generating the original Boolean frames and positive sign.
For zero it drains the computed result and emits `0/1`. The assembler takes at
most `5T+5` steps, including that drain. All scratch stacks are empty and finite
control is reset at each component boundary. Polynomial closure here invokes
actual machine/transfer execution theorems; no arithmetic-operation oracle,
supplied runtime hypothesis or unbounded integer control is introduced.

`assemble_power_prepare` proves literal output-bit equality with the prior
`Fraction.norm`; `value_correct` and `rational_value_correct` prove the thesis
norm. `ofRat_encode` identifies the input with `encodeRat`, and
`rationalOutputsInTime` supplies its actual execution. Shared numerator and
denominator factors are allowed; no gcd normalization is performed. The output
has at most `4*size(p)*L+7` bits. Runtime is polynomial for each **fixed** prime;
no tight degree or uniform-in-prime bound is claimed for the adapter-composed
machine. The independent audit covers all 63 explicitly declared public names
plus six earlier norm/certificate/hardness endpoints. All use only `propext`,
`Classical.choice`, `Quot.sound` or subsets. Eight concrete routing/assembly
executions check zero, negative and positive numerators, shared factors,
field order, unequal lengths, cleanup and reset; three kernel-checked examples
check the corresponding rational values.

This closes the norm operation in the rational-arithmetic sentence of
`prop:regression-np-complete`, with the unchanged thesis commit and addendum hash
above. It does not implement residual multiplication/addition, matrix traversal,
summing norms, threshold comparison, or a rejecting verifier for arbitrary
strings. The full verifier and NP-completeness remain pending. No mathematical
claim or thesis assumption changed.

`RationalFractionValidity.lean` and `RationalFractionValidityMachine.lean` close
the next parsing component. The parser's high-bit test is proved equivalent to
canonical binary magnitudes, including the empty zero encoding. Its prefix
theorem retains the unused suffix and requires a positive denominator without
requiring coprimality. `valid_rational` covers every original `encodeRat` input;
the larger accepted language is exactly the unreduced `Fraction` format used
by the evaluator, not an assertion that every accepted fraction is reduced.

The three-stack machine has finite labels and finite Boolean/optional-Boolean
state. Its unbounded frame counter is a stack of marks. A potential
`3 * remainingInput.length + 2 * count + phaseWeight` strictly decreases on
every nonhalting transition. `step_cfg` checks those transitions against the
actual program; `run` proves halting with the prescribed Boolean output, empty
input/count stacks and reset state. The initial potential is `3L+10`, including
all rejection and cleanup paths. This is an unconditional machine bound, not
an arithmetic-operation estimate or a well-formed-input-only contract.

The independent type/axiom audit checks all 42 explicit public declarations
and six prior norm/checker/certificate/hardness endpoints: 26 reports use only
`propext`, `Classical.choice`, `Quot.sound` or subsets, and 22 are axiom-free.
The full default and prototype build passes (9,309 jobs); neither new module
has warnings. Fourteen actual-machine examples cover valid/unreduced fractions
and malformed inputs, checking both cleanup and reset. All 2,047 strings of
length at most ten also agree with an independently enumerated finite set of
fraction encodings. Three concrete parser equalities are kernel-checked.

The thesis correspondence is the binary-rational verification ingredient of
`prop:regression-np-complete` at the unchanged commit and hash above. Individual
fraction recognition is complete; runtime-dimension parsing, signed arithmetic,
residuals, loss accumulation, comparison and complete verifier composition
remain open. The certificate-size, NP-membership and hardness milestones keep
their separate statuses. No thesis claim or mathematical assumption changed.

### Signed comparison increment (5 November 2026)

`SignedIntegerComparison.lean` supplies the finite comparison machine on the
concatenation of two existing signed/framed integer encodings. `field_run`
reads one sign and length frame and retains the canonical binary magnitude on
its stack; its count and reversal scratch are empty at the phase boundary.
`scan_run` compares aligned bits, reversing magnitude order for negative
pairs; different signs are handled separately. For magnitude widths `a,b`,
`run` proves exactly `3(a+b) + max(a,b) + 9` TM2 transitions, including all
empty-stack tests and final output. Since the complete input length is
`L = 2(a+b)+4`, `outputsInTime` gives `2L+1`. Every private stack and the input
are empty at halt, and the finite state is reset. `computableInPolyTime` has
no supplied parser, arithmetic or runtime premise. Its domain is encoded
integer pairs, not arbitrary Boolean strings.

`RationalThresholdComparison.lean` connects that actual machine to the
existing unreduced evaluator. `fraction_answer_correct` handles arbitrary
signed fractions with positive denominators, including unreduced and equal
fractions. `boundedOutputsInTime` compares two encoded integers of width at
most `w` in at most `8w+9` steps. With the previously proved comparison widths,
`lossComparisonOutputsInTime` gives
`16*size(p)*S³ + 24*size(p)*S² + 8*(size(p)+3)*S + 17` actual steps, where `S`
is the original combined regression-input and certificate length.
**The machine's input is the pair of already computed, serialized products.**
This theorem does not charge loss evaluation, multiplication, or construction
of that input. `loss_answer_correct` proves the output equals the thesis
threshold decision; no arithmetic-cost assumption is hidden in the statement.

Validation: the full `lake build PhdThesisLean DiscreteMetricRegression`
passes (9,313 jobs). The independent audit checks all 39 new public
declarations and six earlier norm/checker/certificate/hardness endpoints:
28 use only standard axioms and 17 are axiom-free. Neither new source module
has warnings. Twelve named executions (including 1,025-bit magnitudes), all
4,225 pairs in `[-32,32]²`, and five rational cross-product cases check actual
output, exact steps, cleanup and state reset. Three concrete comparisons are
kernel-checked. All 183 project/adapter sources pass the prohibited-token
scan; all ten dependency revisions and tracked sources match their pins.

The signed-comparison obligation in the rational-arithmetic sentence of
`prop:regression-np-complete` is closed, with no change to the thesis claim.
Signed addition/subtraction and multiplication, whole-input parsing,
residual/loss evaluation, product serialization and complete machine
composition still block NP membership and the hardness encoding bridge.


### Binary multiplication increment (6 November 2026)

`BinaryMultiplication.lean` closes multiplication of two variable natural
magnitudes, a required arithmetic component of the rational verifier. The
input is the existing library `PairEncoding` of two canonical binary words:
a left/right tag and one payload bit per symbol in `Sum Bool Bool`. Thus
`L = size(m)+size(n)` counts tagged symbols; this is not the concatenated
signed/framed `SmithEncoding.encodeInt` format or a raw Boolean-string parser.
The output is the canonical Boolean word for `m*n`, of length at most `L`.

The machine has six stacks, seven labels and finite Boolean/optional-symbol
control. It routes the first operand in most-significant-first order, retains
the second operand, then uses the Horner recurrence `a ↦ 2a + bit*n`.
`shift_encode` handles the empty zero word without introducing a redundant
zero digit. `add_run` proves each ripple-carry pass and preservation of the
factor; `round_run` includes restoration of both the result and factor.
`horner_encode` and `loop_run` identify the final stack with the product.
`run` proves the exact recursive runtime, including routing and draining the
retained factor at halt. All non-output stacks are empty and control is reset.

`next_size` bounds accumulator growth at each digit; `loopTime_le` then bounds
the actual repeated execution. `runtime_le`, `outputsInTime` and
`computableInPolyTime` give `6(L+1)²+12(L+1)` TM2 transitions. Both operands
are binary inputs of arbitrary width; the machine has no unbounded arithmetic
register, unit-cost multiplication instruction, supplied runtime hypothesis
or dependence on a fixed multiplier. Zero in either position is included.

Correspondence: this proves the natural-magnitude multiplication ingredient
in the rational-arithmetic sentence of `prop:regression-np-complete`, at the
unchanged thesis commit and addendum hash above. It is a partial component of
that proposition, not the complete signed/rational multiplication operation.
Sign/frame extraction, canonical zero-sign handling and product serialization
must still be composed with this machine. Signed addition/subtraction,
whole-input validation, residual/loss computation and complete verifier
composition remain open, followed by NP membership and the hardness encoding
bridge. No thesis claim or mathematical assumption changed.

Validation: `lake build PhdThesisLean DiscreteMetricRegression` passes (9,315
jobs). The independent type/axiom audit checks all 43 explicit public names
and seven prior norm/checker/certificate/comparison/hardness endpoints:
38 reports use only standard axioms, and 12 are axiom-free. The new module
has no warnings. Twelve named executions (including 128-bit carry chains
and 129-bit unequal operands), all 1,089 pairs in `[0,32]²`, and three
kernel-evaluated machine examples pass output, exact runtime, polynomial
bound, cleanup and control-reset checks. All 185 project/adapter sources
pass the prohibited-token scan; all ten dependency revisions and tracked
sources match their pins.

### Signed multiplication increment (7 November 2026)

`SignedIntegerMultiplication.computableInPolyTime` closes signed integer
multiplication on the original Boolean format: the input is the concatenation
of two `SmithEncoding.encodeInt` words and the output is exactly
`SmithEncoding.encodeInt (a*b)`. There is no arithmetic-cost or runtime premise.
The contract covers encoded integer pairs, including zero and arbitrary signs;
it does not assert rejection of malformed raw strings.

`SignedMultiplicationRouting.lean` extracts both canonical magnitudes and the
xor of their signs, using finite Boolean/optional-symbol control and a stack
counter for each length frame. `Prepare.run` proves exactly `3(u+v)+10` TM2
transitions, where `u,v` are magnitude widths. With full Boolean input length
`L=2(u+v)+4`, `Prepare.outputsInTime` gives `2L+2`.
`SignedMultiplicationAssembly.lean` serializes a magnitude and sign. It checks
whether the magnitude stack is empty before retaining a negative sign, so zero
is canonical even when supplied with a negative flag. `Assemble.run` proves
exactly `3w+4` transitions, or `3T+1` in its tagged input length `T=w+1`.
Both machines clear their input and scratch stacks and reset finite control.

The already-checked natural multiplier is lifted through the pair-retaining
adapter, then composed with these two machines using the checked sequential
adapter. Thus sign retention, all transfers, multiplication, framing and
cleanup have a polynomial TM2 bound. No tight degree is claimed for the
adapter-composed bound. `product_sign` and `assemble_multiply_prepare` prove
signed arithmetic and exact serialized-output agreement; `output_length_le`
bounds the complete framed output by the complete framed input length.

Correspondence: this closes signed integer multiplication within the rational
arithmetic sentence of `prop:regression-np-complete`, at thesis commit
`c700eca04c2d8a819c0403252a97134475857038`, with unchanged addendum SHA-256
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
It remains a component of that proposition. Rational field routing and operation
composition, signed addition/subtraction, whole-input/certificate parsing,
residual/loss traversal, and final comparison composition remain open, followed
by NP membership and the binary-rational hardness bridge. The existing
semantic, certificate-size and hardness milestones retain their separate
statuses. No thesis claim or mathematical assumption changed.

Validation: the full `lake build PhdThesisLean DiscreteMetricRegression`
passes (9,318 jobs). The independent audit covers all 59 new explicit public
declarations and eight earlier multiplication/norm/checker/certificate/
comparison/hardness endpoints: 42 reports use only `propext`, `Classical.choice`
and `Quot.sound` (or subsets); 25 are axiom-free. None of the three new modules
has warnings. Twelve named executions, including 128-bit carry chains and
129-bit unequal operands, and all 1,089 pairs in `[-16,16]²` pass actual
three-phase output checks and routing/assembly exact-step, cleanup and reset
checks. A separate negative-zero flag test and three kernel-evaluated examples
also pass. These executions test the three concrete phases; adapter transfers
are covered by the composition proof. All 188 project/adapter sources pass
the prohibited-token scan, and all ten dependency revisions and tracked sources
match their pins.

### Fraction multiplication and comparison increment (8 November 2026)

`RationalArithmetic.multiplicationComputableInPolyTime` and
`comparisonComputableInPolyTime` consume two concatenated `Fraction.encode`
words over `Bool`. The first returns exactly `Fraction.mul` in the same
unreduced representation. The second constructs the two signed cross-products,
serializes them and executes the signed comparison machine. No arithmetic-cost
or runtime premise is supplied. Positive denominators, arbitrary numerator
signs, zero, unequal widths and unreduced representations are covered. The
input contract is encoded fraction pairs; it does not reject arbitrary strings.
`decodePrefix_encode_append` and `decode_encode` check the encoding left inverse.

`RationalArithmeticRouting.lean` has finite Boolean field indices and a stack
counter for each frame. It retains the original frames and adds positive signs
to the two denominators. Its fixed mode selects ordinary or crossed products.
`Prepare.run` and `outputsInTime` prove exactly `2L+10` transitions in the full
original Boolean input length. Both field stacks and the counter are emptied,
and control resets. `RationalArithmeticAssembly.lean` removes pair tags and,
for multiplication only, the denominator sign. `Assemble.run` counts input
symbols plus retained output bits plus two transitions; `outputsInTime` bounds
this by `2T+2`. Its input and scratch stacks empty and control resets.

`productsComputableInPolyTime` executes both completed signed multipliers using
the checked left/right pair adapters. Sequential composition charges every
intermediate transfer, output assembly and final comparison. No tight degree
is claimed for the resulting polynomial. `assemble_mul`,
`assemble_crossProducts`, `multiplication_value_correct` and
`comparison_value_correct` prove exact representation and rational semantics.
Both the fraction product and serialized cross-product pair have length at
most the original input length.

`loss_input_length_le` bounds the full input of the final comparison phase by
`4W+6`, where `W=2*size(p)*S³+3*size(p)*S²+(size(p)+3)*S+1` and `S` is the
original combined regression input/certificate bit length. `lossComparisonTime`
is the actual composed comparison-machine polynomial evaluated at this cubic
bound. `boundedLossComparisonOutputsInTime` proves that bound on real machine
transitions, for positive row count. Unlike the earlier product-only phase,
it includes cross-product construction and serialization. It still consumes
an **already evaluated and serialized loss fraction** and the threshold;
computing that sum or traversing the regression data is not included.
`loss_answer_correct` identifies the result with the thesis summed-loss test.

Correspondence: these are multiplication and comparison ingredients of the
rational-arithmetic sentence in `prop:regression-np-complete`, checked against
thesis commit `c700eca04c2d8a819c0403252a97134475857038` and unchanged addendum
SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
The 28 October agenda is also unchanged. No mathematical discrepancy or thesis
edit was needed. The whole verifier remains pending: signed and fraction
addition/subtraction, runtime-dimension parsing with bounded count rejection,
residual/loss traversal and accumulation, loss serialization and their complete
composition are still required. NP membership, the checked binary-rational
hardness bridge and NP-completeness remain separate pending milestones.

Validation: full `lake build PhdThesisLean DiscreteMetricRegression` passes
(9,321 jobs). The independent type/axiom audit covers all 84 new explicit public
declarations and nine earlier arithmetic/norm/checker/certificate/hardness
endpoints: 70 reports use only `propext`, `Classical.choice` and `Quot.sound`
(or subsets), and 23 are axiom-free. The full build has 1,317 standard-only
reports and 38 axiom-free reports. Its 555 warnings are in existing modules;
none is in the three new modules. Ten named fraction-pair executions, including
129-bit fields, and all 1,296 pairs with numerators in `[-4,4]` and denominators
in `[1,4]` pass both multiplication and comparison. The concrete arithmetic
phases, routing/assembly exact steps, bounds, cleanup and reset are checked;
adapter transfers are covered by the composition proof. Three kernel-reduced
routing/assembly examples pass. All 191 project/adapter sources pass the
prohibited-token scan. All ten dependency revisions and tracked source trees
match their pins; toolchain and Lake configuration are unchanged.

### Binary subtraction increment (9 November 2026)

`BinarySubtractionMachine.lean` closes a magnitude-subtraction component of the
rational verifier. `Machine.run` proves exactly `2L+2` actual transitions on the
library `BinaryNatPair.finEncoding`, where `L=max(size(m),size(n))`. This is a
finite aligned-pair alphabet, with missing high digits represented by `none`.
It is not concatenated `SmithEncoding.encodeInt` input, and this bound does not
include producing an aligned pair from signed/framed words.

The first pass emits difference bits with a Boolean borrow. The second pass
uses the final borrow to discard underflow results, or reverses the bits while
removing high zeros. The result is exactly the canonical binary word for
natural subtraction `m-n`, including empty zero. Both exhaustion tests, every
discarded bit, scratch cleanup and control reset are charged. `outputsInTime`
and `computableInPolyTime` use no arithmetic-cost or runtime premise.
`BinarySubtraction.subtract_identity` proves the exact positional borrow
invariant; `subtract_borrow` identifies the final bit with underflow.
`pushBit_encode` proves canonical normalization and `output_length_le` bounds
the output by the input length. The corresponding definitions and invariant
are in `BinarySubtraction.lean`.

This supplies the subtraction ingredient needed when signed addition combines
opposite signs. It is a component of the rational-arithmetic sentence of
`prop:regression-np-complete`, not a signed addition machine, the full verifier,
or an NP-membership result. The thesis commit and addendum hash above remain
unchanged; no mathematical discrepancy or thesis edit was needed. Next compose
sign/frame extraction, aligned magnitude addition/subtraction, sign selection,
zero normalization and serialization, then implement fraction addition and the
residual/loss traversal. The whole-input parser, end-to-end verifier runtime,
NP membership and hardness-encoding bridge remain separate obligations.

Validation: the full `lake build PhdThesisLean DiscreteMetricRegression` passes
(9,324 jobs). A separate type/axiom audit checks all 43 new explicit public
declarations and seven earlier verifier/certificate/hardness endpoints: 35
reports use only `propext`, `Classical.choice`, `Quot.sound` (or subsets), and
15 are axiom-free. The full build has 1,336 standard-only reports and 38
axiom-free reports. Its 555 warnings are in existing modules; the new modules
have none. Twelve named executions, including 1,025-bit operands, and all
4,225 pairs in `[0,64]^2` pass exact output, step count, scratch cleanup,
state reset, width and underflow checks. Three small actual-machine examples
on literal aligned inputs reduce in the kernel. All 194 project/adapter Lean
sources pass the prohibited-token scan. All ten dependency revisions and
tracked sources match their pins; toolchain and Lake configuration are unchanged.


### Signed addition and subtraction increment (10 November 2026)

`SignedAdditionBits.lean` and `SignedIntegerAddition.lean` close signed integer
addition and subtraction on the original Boolean input encoding. The public
endpoints are `SignedIntegerAddition.additionComputableInPolyTime` and
`subtractionComputableInPolyTime`. They use the same concrete machine with a
fixed Boolean parameter selecting whether to flip the second input sign.

The six stacks contain Boolean symbols; all registers are finite. The machine
parses both sign/length frames, compares magnitudes while retaining every bit,
restores the two operands, and runs addition for equal effective signs or
subtracts the smaller magnitude from the larger for unequal signs. The borrow
semantics reuse `BinarySubtraction`; addition uses the library's finite carry
step. Normalization removes only high zeros, counts retained digits on a stack,
and writes the sign and frame in exactly `SmithEncoding.encodeInt` format.
The sign is cleared on zero, including exact cancellation and subtraction of
zero. No magnitude or length is stored in an unbounded machine register.

For magnitude widths `u,v`, raw arithmetic bits `w=resultBits sub a b`, and
`z=value w`, `run` proves the exact transition count
`4(u+v)+2 max(u,v)+length(w)+size(z)+14`. `runtime_le` bounds it by `4L`, where
`L=2(u+v)+4` is the complete concatenated signed/framed Boolean input length.
`outputsInTime` includes all exhaustion transitions, empty scratch stacks and
reset finite control. `output_length_le` bounds the complete result by `L`.
`rawBits_value`, `signed_magnitude` and `operation_eq_signed` connect the bit
computation to integer addition/subtraction for all signs, zero, unequal widths
and arbitrary carry/borrow chains. The input contract is encoded integer pairs;
this does not claim to validate arbitrary malformed words.

**Thesis correspondence:** this proves the signed addition/subtraction part of
the rational-arithmetic sentence in `prop:regression-np-complete`, at the thesis
commit/hash recorded above. The specification and its mathematical claims are
unchanged. It is a machine component of that proposition, which remains Partial.
Fraction addition/subtraction, runtime-dimension parsing with bounded count
rejection, full residual/loss traversal and serialization, complete verifier
composition, NP membership and the binary-rational hardness bridge remain open.
Counting circuits, conditional transfers and sampling remain separate and
pending; no external SAT-counter hypothesis is used by this increment.

Validation: full `lake build PhdThesisLean DiscreteMetricRegression` passes
(9,327 jobs). The independent type/axiom audit checks 58 new explicit public
declarations and seven earlier verifier/certificate/hardness endpoints:
43 standard-only and 22 axiom-free reports. The full build has 1,361
standard-only and 38 axiom-free reports; 555 existing warnings, none in the
new modules. Sixteen named pairs are executed under both operation modes,
including 1,025-bit operands; all 8,450 operations on `[-32,32]^2` pass output,
exact transition count, `4L` bound, cleanup, reset and output-width checks.
Four small executions reduce in the kernel using literal step counts because
`Nat.size` does not reduce in those test expressions; the general exact-count
and bound theorems and all executable tests use the actual size formula.
All 197 project/adapter Lean sources pass the prohibited-token scan, and all
ten dependencies match their pins with clean tracked sources. Toolchain, Lake
configuration, adapters, sibling repositories and schedules are unchanged.
Failed intermediate diagnostics are excluded from the final evidence.


### Fraction addition and subtraction increment (11 November 2026)

`RationalAdditionRouting.lean` and `RationalAdditionMachine.lean` close addition
and subtraction on pairs of original Boolean `Fraction.encode` words. The
public endpoints are `RationalAddition.additionComputableInPolyTime` and
`subtractionComputableInPolyTime`. They return exactly the unreduced fraction
representation used by `RationalVerifierBounds`, without a gcd computation.

The machine copies the full source into a tagged pair. On the first copy it
computes both numerator cross-products and performs signed addition/subtraction;
on the second it routes the original fields, discards the numerators and
multiplies the denominators. Checked left/right pair adapters retain the other
component, then the existing assembler removes tags and the positive denominator
sign. Every arithmetic call, preservation and sequential/pair transfer is
charged by the existing finite-machine composition theorems. No supplied
arithmetic-cost or runtime assumption occurs; no tight composed degree is claimed.

`Copy.run` proves exactly `3L+3` steps in complete original input bits.
`Right.run` proves exactly `u+2v+2` steps for the tagged projection, bounded by
`2(u+v)+2`. Both include exhaustion, scratch cleanup and finite-control reset.
Their labels, state and alphabets are finite. `numerator_eq`, `denominator_eq`
and `assemble_operation` identify the precise stored output, and `value_correct`
proves its rational value. `output_length_le` separately bounds the complete
serialized result by `2L`. Unreduced fractions, all numerator signs, zero,
exact cancellation and unequal field widths are covered. The source contract
is a valid encoded fraction pair; arbitrary-word validation is not asserted.

**Thesis correspondence:** this closes fraction addition/subtraction in the
rational-arithmetic sentence of `prop:regression-np-complete`, at thesis commit
`c700eca04c2d8a819c0403252a97134475857038` and the unchanged addendum/agenda hashes
recorded above. No discrepancy or thesis edit was needed. Semantic attainment,
certificate size, component machine runtime, whole-verifier runtime and NP
results remain separate. The proposition remains Partial. Next implement the
runtime-dimension parser retaining source fields and rejecting oversized counts,
and the full residual/loss traversal and accumulation; compose these with the
completed arithmetic, norm and comparison machines. NP membership and the checked
binary-rational hardness bridge are still required. Counting circuits,
conditional transfers, sampling and their applications remain pending.

Validation: full `lake build PhdThesisLean DiscreteMetricRegression` passes
(9,329 jobs). Independent type/axiom checks cover all 41 new explicit public
declarations and seven earlier verifier/certificate/hardness endpoints:
39 standard-only and nine axiom-free reports. The full build has 1,370
standard-only and 38 axiom-free reports; 555 existing warnings, none in the
new modules. All 2,592 addition/subtraction operations on 1,296 fraction pairs
with numerators in `[-4,4]` and denominators in `[1,4]` pass; ten named pairs
also pass both modes, including 129-bit fields. The concrete phases execute
copying, all three products, signed arithmetic, projection and serialization;
composition proofs cover adapter transfers. Copy/projection checks include
exact steps, output, cleanup and reset, and all arithmetic checks include exact
output, rational value and the `2L` width bound. Five small copy/projection
executions also reduce in the kernel, including empty components. All 199
project/adapter Lean sources pass the prohibited-token scan. All ten dependency
revisions and tracked trees match their pins. Toolchain, Lake configuration,
adapters, siblings and schedules are unchanged. Failed intermediate diagnostics
are excluded from the final evidence.


### Repeated fraction summation increment (12 November 2026)

`RationalSumEncoding.lean`, `RationalSumMachine.lean` and `RationalSum.lean`
close runtime-length accumulation of binary fractions. The uniform finite TM2
returns exactly `xs.foldl Fraction.add z`, including its unreduced numerator and
denominator. `sumComputableInPolyTime` specializes to the existing evaluator's
`sum`, starting from zero. The input uses `Option Bool`: each original Boolean
fraction word is followed by one delimiter; the zero-initialized list includes
its fixed six-symbol prefix. This is an internal list encoding with a checked
round trip, not the original binary-counted regression record. Its full length
includes signs, frames, all bits, the initial fraction and every delimiter.

The controller scans the accumulator and next fraction, loads their concatenated
Boolean words into the existing checked addition machine, preserves the untouched
list tail on an external stack, collects the result and restores its delimiter
before continuing. `body_run` proves the embedded computation and preservation;
`iteration_cycle` charges both input scans, loading, the bounded
addition call and both return transfers. Its bound is
`P(u+v)+2(u+v)+2w+6`, where `u,v,w` are the complete operand/result lengths and
`P` is the existing actual addition-machine time polynomial. `exit_run` takes
`2u+3` transitions, including output, exhaustion, cleanup and control reset.
No unbounded register, supplied arithmetic-cost premise or uncharged call occurs.

`budget_step` proves that the sum of the accumulator's maximum field width and
all remaining source widths plus one per entry never increases. `prefix_bounded`
applies it to every accumulation prefix, even with unreduced denominators.
`budget_le_length` charges it to the original serialized input length `L`.
`run_bounded` and `time_eval` therefore give actual full execution time
`(L+1)*(P(8L+6)+24L+24)`; `output_length_le` bounds output length by `4L+3`.
This is a checked polynomial machine bound, with no tight degree claim.
Empty lists, zero, negative numerators, cancellation, repeated entries and
unequal widths are covered. Malformed-string rejection is outside this contract.

`lossOutputsInTime` returns the evaluator's exact stored loss fraction from its
already serialized list of norms. `loss_input_length_le` bounds that source by
`6+S*(4*Q+4)`, where `S` is original combined input/certificate length and
`Q=size(p)*(S+1)*(2S+1)+1`. `boundedLossOutputsInTime` composes this cubic with
the actual summation polynomial, assuming positive row count only for source
size charging. Computing residuals and producing the norm list are not charged
by this endpoint and remain to be implemented and composed.

**Thesis correspondence:** this completes repeated summation within the
rational-arithmetic sentence of `prop:regression-np-complete`, at thesis commit
`c700eca04c2d8a819c0403252a97134475857038`. Addendum SHA-256 remains
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`;
agenda SHA-256 remains
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
There is no mathematical discrepancy or thesis change. This is a completed
machine component of a Partial proposition. Original-input/certificate parsing,
residual/product traversal, norm-list production and whole-verifier composition
remain open, followed by NP membership and the checked binary-rational hardness
bridge. Counting circuits, conditional transfer, sampling and applications
remain separate pending milestones.

Validation: full `lake build PhdThesisLean DiscreteMetricRegression` passes
(9,332 jobs). A separate type/axiom audit covers all 69 new explicit public
declarations and eight prior arithmetic/verifier/certificate/hardness endpoints:
74 standard-only and three axiom-free reports. Full-build reports are 1,377
standard-only and 38 axiom-free, with 551 existing warnings and none in the new
modules. Three literal controller executions reduce in the kernel: two-field
routing with tail preservation, empty-remainder output, and delimiter/result
restoration. Executable decoder/arithmetic/width checks pass 252 varying-list
cases and five named cases, including cancellation, 64 repeated zero fractions,
and 129-bit numerators. These checks do not execute the noncomputable composed
addition witness end to end; the embedded-machine and complete-loop proofs
establish that execution. All 202 project/adapter sources pass the prohibited-token
scan; all ten dependency pins and tracked trees are clean. Toolchain, Lake
configuration and adapters are unchanged. Failed intermediate diagnostics are
excluded from the final evidence.

No external SAT counter is used. Such a counter must remain an explicit theorem
hypothesis until its actual theorem, encoding, machine model, toolchain and axioms are compatible
and checked; assuming it will not verify an ETH refutation.


### Norm-list traversal and loss composition increment (13 November 2026)

`RationalNormListMachine.lean` and `RationalNormList.lean` close production of
all norms and their exact sum from a serialized runtime-length residual list.
`computableInPolyTime` maps `Fraction.norm p`; `sumComputableInPolyTime` then
composes it with the checked `RationalSum` machine. These are actual uniform
finite TM2 computations for each fixed prime, with no supplied arithmetic-cost
or runtime assumption. The source alphabet is `Option Bool`, retaining each
original `Fraction.encode` Boolean word and adding one delimiter per fraction.
Unlike the prior summation source, it has no initial accumulator. `encoding`
has a checked decoder round trip. The produced norm list includes the exact
six-symbol zero prefix expected by `RationalSum.listEncoding`.

The controller scans and loads each source word, embeds the existing norm
machine while preserving both the remaining tail and the accumulated output,
collects each result into a reversed output list and appends its delimiter.
After exhaustion it reverses that list once, emits the constant zero prefix,
clears scratch stacks and resets control. `body_run` proves preservation during
every embedded step. `iteration_cycle` charges `P(u)+2u+v+4`, with `u,v` the
complete source/result word lengths and `P` the previously checked norm-machine
time polynomial. `exit_run` charges `a+2` for an accumulated list of length `a`,
including empty input. The constant prefix is a fixed finite TM2 statement,
not a variable-length operation hidden in one transition.

`run_bounded` charges all later output reversal as well as each call.
`time_eval` gives `(L+1)*(P(L)+(8*size(p)+2)*L+20)` in full internal input length
`L`. `output_length_le` gives `(4*size(p)+8)*L+6` for the complete produced list.
No tight degree is claimed for the composed map/sum machine. Fractions may be
unreduced, signed or zero; empty lists, repeated fractions and unequal widths
are included. Order and observation multiplicities are preserved.

`map_residuals` identifies the produced list with `RationalVerifierBounds.losses`.
`lossOutputsInTime` returns its exact stored sum fraction; `loss_value_correct`
identifies its rational value with the thesis summed loss. The internal source
has length at most `S*(4*(S+1)*(2S+1)+4)`, where `S` is the original combined
input/certificate bit length. `boundedLossOutputsInTime` composes this bound
with the actual map/sum runtime, assuming positive row count only for that size
charging. It starts with serialized residuals: their generation, the original
binary-counted input/certificate parser, malformed-structure rejection and
final threshold assembly/comparison are not part of this endpoint. Existing
comparison machines still need composition with these phases.

Correspondence: this closes norm traversal and its summation composition in the
rational-arithmetic sentence of `prop:regression-np-complete`, checked against
thesis `c700eca04c2d8a819c0403252a97134475857038` and the unchanged addendum hash
above. The agenda hash is
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
There is no mathematical discrepancy or thesis claim change. The proposition
remains Partial; semantic existence and certificate size remain complete,
whereas the whole verifier, NP membership, the hardness encoding bridge and
NP-completeness remain open. No external SAT-counter hypothesis is used.
Counting circuits, conditional transfers, approximation and applications remain
pending. Next implement the original bounded-count parser and residual-list
production, then compose the existing norm/sum phase and final comparison.

Validation: full `lake build PhdThesisLean DiscreteMetricRegression` passes
(9,335 jobs). Independent type/axiom audit covers all 52 new explicit public
declarations and nine prior endpoints: 57 standard-only and four axiom-free
reports. Full-build reports: 1,393 standard-only, 39 axiom-free and 551 existing
warnings, none new. Four literal controller executions reduce in the kernel
(scanning with tail/prefix retention, empty exit, returned-result delimiter,
and final reversal/prefix). Executable decoder, arithmetic-value, order/count
and width checks pass 1,080 varying-list/prime cases and 18 named/prime cases
at primes 2, 3 and 5, including unreduced fractions, repeated zeros, opposite
signs and 129-bit numerators. A rank-deficient design with conflicting repeated
rows has the checked expected loss. These examples do not execute the composed
noncomputable norm/summation witnesses end to end; the embedding, loop and
composition proofs establish that execution. All 205 project/adapter sources
pass the prohibited-token scan, all ten dependencies match pins with clean
tracked sources, and diff checks pass. Failed intermediate diagnostics are
excluded. Toolchain, Lake configuration, adapters, siblings and schedules are
unchanged. Remote CI is not claimed.


### Runtime-length dot products and row residuals (14 November 2026)

`RationalDotProductEncoding.lean`, `RationalDotProductMachine.lean`,
`RationalDotProduct.lean` and `RationalRowResidual.lean` close the complete
arithmetic computation of one residual from a response and a paired row.
The number of columns is part of the input, not a finite-control parameter.
The product-list source retains each pair's two original Boolean fraction
words, concatenates them, and adds one delimiter over `Option Bool`.
Its decoder round trip is proved. The row source is the library tagged pair
of the response fraction and this list; its finite alphabet is fixed.
Producing this internal source from the original binary regression record
and coefficient certificate is not included.

The product controller scans each source pair, loads the existing signed
fraction multiplication machine, preserves the remaining input and reversed
product prefix during every embedded step, and collects the result and its
delimiter. At exhaustion it reverses the prefix and emits the fixed six-symbol
zero field for `RationalSum.listEncoding`. Cleanup and state reset are checked.
`Machine.iteration_cycle` charges `P(u)+2u+v+4`, where `P` is the actual proved
multiplication-machine polynomial and `u,v` are encoded pair/product lengths.
The product has `v <= u`; charging its final reversal gives the whole traversal
bound `(L+1)*(P(L)+4L+6)` in source length `L`. The complete produced product
list has length at most `L+6`. `sumComputableInPolyTime` composes the existing
runtime-length summation machine, including its transfers and intermediate
accumulator bounds. No arithmetic-cost premise or unbounded register is used.

`RationalRowResidual.computableInPolyTime` retains the response through the
complete dot-product computation using the checked pair adapter. The existing
finite cell-map machine erases the resulting pair tags in `2T+2` transitions,
after which the original fraction subtraction machine computes the residual.
All copying, field retention, serialization and adapters are charged.
`fold_sub_eq_sub_sum` and `evaluate_row` prove equality of the stored numerator
and denominator with the original left-subtraction evaluator, not just equality
of rational values. `value_correct` identifies `y - sum_j row_j*beta_j`.
Zero columns, signed or unreduced fractions, cancellation, repeated columns
and arbitrary coefficients are included; there is no rank assumption.

`row_input_length_le` charges a paired row by `S*(8S+7)`, where `S` is original
combined regression-input and certificate bit length. Adding the response gives
`RationalRowResidual.input_length_le`: `8S²+11S+3`. `boundedRowOutputsInTime`
substitutes this quadratic into the complete composed residual-machine time.
Positive row count is needed only for this source-size charging. This theorem
does not charge preparation of the internal source. No tight degree for the
composed runtime is claimed.

Correspondence: this is another completed arithmetic ingredient of
`prop:regression-np-complete`, compared with thesis
`c700eca04c2d8a819c0403252a97134475857038`, addendum SHA-256
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`
and agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`.
No discrepancy or thesis change is needed. Semantic existence and certificate
size remain complete; the whole verifier, NP membership, hardness encoding
bridge and NP-completeness remain open. Next implement bounded whole-record
parsing/validation and row/certificate pairing, traverse all observations to
produce the residual list, and compose the existing norm/sum and comparison
machines. The counting circuits, conditional transfers, sampling theorem and
applications remain pending. No external SAT-counter assumption is used.

Validation: full `lake build PhdThesisLean DiscreteMetricRegression` passes
(9,340 jobs). An independent type/axiom audit covers all 76 new explicit public
declarations and ten earlier endpoints: 79 standard-only and seven axiom-free
reports, no warnings. Full build: 1,420 standard-only and 40 axiom-free reports;
551 existing warnings, none in the new modules. Five literal controller and
tag-erasure executions reduce in the kernel. Executable codec, exact arithmetic,
order/count, source/output size and unreduced-residual checks pass 405 varying
list cases and six named cases, including 129-bit numerators. Zero-column and
rank-deficient conflicting repeated-row examples pass, with expected residuals
`[0,1,-1]` and summed norm `2` at prime two. These examples do not execute the
noncomputable composed machine witnesses end to end; their executions follow
from the embedding, traversal and composition proofs. All 210 project/adapter
sources pass the prohibited-token scan, all ten dependencies match pins with
clean tracked sources, and the diff check passes. Failed intermediate
diagnostics are excluded. Toolchain, dependency pins, adapters, siblings and
schedules are unchanged. Remote CI is not claimed.


## Supporting-statement formalisations

These active-thesis statements are outside the headline catalogue. They are
recorded here once a statement-faithful Lean declaration exists.

| Thesis label | Status | Lean declaration or remaining work |
|---|---|---|
| `prop:chapter-residual-medoid` | Complete | `ResidualMedoid.exists_medoid_multiset` (nonempty finite multiset in `ℚ_[p]`; the minimiser of `∑_{r∈R}‖r-a‖` lies in `R`), with `exists_medoid` and `exists_medoid_finset` for indexed families. |
| `cor:chapter-monotone-update` | Complete | `ResidualMedoid.monotone_coordinate_update`: for the additive binary-tag model, an observed partial residual globally minimises the coordinate objective `F_j` and substituting it does not increase the full fitting objective (`loss_update_eq`). Rows and tags are arbitrary finite types; the current coefficient vector is arbitrary. |
| `thm:main` with `lem:toobig`, `lem:binary`, `lem:magnitude`, `lem:rounding` | Complete | `PublishedMaxCut.published_main`: the literal published `2`-adic reduction with uniform multiplicity `M = m + 1` over `ℚ_[2]`: `binary_lemma` (every prime), `loss_zero_eq`/`not_optimal_of_ge`, `not_optimal_of_norm_gt_one`, `rounding_le` (with the strict `rounding_lt` and `globalMin_boolean` as a bonus), `publishedLoss_embed` (`L(s) = Mn + m − cutsize(s)`), a Boolean optimum, `optimal_value` (`cutsize* = Mn + m − L*`), and `cut_ge_iff` (the `K`-decision form); `homogeneousLoss_publishedRows` identifies the objective with the explicit `{0,1}` instance of `m + 2Mn` rows. The theorem's NP-hardness claim is `FixedPrimeMaxCutMachine.encodedRegression_NPHard 2` (and its unary form), proved through the edge-streamed variant of the same Max-Cut reduction; as in the thesis's own proof scheme, hardness of the `p = 2` restriction is the content of the claim. |
| `lem:large-prime-unit-residuals` | Complete | `LargePrime.large_prime_unit_residuals`: with `ℋ = candidateFamily X y` (chosen rational interpolants of all affinely independent `(d+1)`-subsets, `d+1 = affineRank X`, degenerate data allowed via the rank-general `rank_refinement`), there is an explicit data-only bound `primeBound X y` such that for every larger prime the optimum is attained in `ℋ` and every residual of every member has `p`-adic norm `0` or `1`. `card_candidateFamily_le` gives `|ℋ| ≤ C(k, d+1)`. |
| `lem:large-prime-stability` | Complete | `LargePrime.large_prime_stability` and `large_prime_optimal_iff_most_contacts`: for primes above the bound, a member of `ℋ` is `q₁`-optimal iff `q₂`-optimal, and the optimal members are exactly those with the fewest misses (`loss_eq_missCount_of_large_prime`). |
| `poly-corollary` | Complete | `PolynomialCorollary.poly_corollary`: a degree-`≤ n` minimiser of `∑ |P(xᵢ) − yᵢ|_p` over data with at least `n+1` distinct abscissae interpolates at least `n+1` points. `poly_corollary_of_minimizes` drops the unused thesis hypotheses `k ≥ n+1` and `xᵢ = xⱼ ⇒ yᵢ = yⱼ`; `n = 0` is covered uniformly. |
| `poly-approxy` | Complete | `PolynomialCorollary.poly_approxy`: an optimal degree-`≤ n` `p`-adic approximant `Q` of `P` on a finite set of at least `n+1` points leaves a residual `P − Q` with at least `n+1` distinct rational zeros (`poly_approxy_filter` locates them inside the set). |
| `cor:residual-simple-roots` | Complete | `PolynomialCorollary.residual_simple_roots`: a polynomial residual of degree `n+1` (thesis definition `IsPolynomialResidual`, with the standing hypothesis of at least `n+1` evaluation points) has `Nodup` roots. |
| `cor:residual-rational-roots` | Complete | `PolynomialCorollary.residual_rational_roots`, `residual_splits`, `residual_roots_map`: a degree-`n+1` residual has exactly `n+1` distinct rational roots, factors into distinct linear factors over `ℚ`, and acquires no new roots in any field extension. |
| `thm:widespread-equioptimal` | Complete | `PolynomialCorollary.widespread_equioptimal`: for `n+1` points with pairwise `p`-adically equidistant abscissae (`c ≠ 0`) and an interpolant of degree exactly `n` (`1 ≤ n`), the degree-`≤ n−1` minimisers are exactly the `n+1` distinct candidates `P − a∏_{i≠j}(X − xᵢ)`, each missing exactly one point, all with loss `|a|_p cⁿ`. The hypotheses `1 ≤ n` and `c ≠ 0` are implicit in the thesis and made explicit. |
| `prop:3sat-hole-filling` | Complete | `ClauseErasure.clause_erasure`: for `p > 3`, filling the hole at `t_C` makes every clause well the constant `3` on Boolean inputs (`well_valueRange_embeddedBoolean`), the erased objective is the constant `αn + 3m` on `{0,1}^n`, and under the explicit domination hypothesis `4Δ < α` its global minimisers over `ℚ_[p]^n` are exactly the Boolean assignments. `well_at_mem`/`well_at_notMem`/`well_minimised_iff` are the well facts; `positiveLoss_globalMin_iff_maximizesSatisfied` is the positive-encoding analogue of `thm:3sat-clausewise`. |
| approximate negation (unlabelled lemma, `app:approximate-negation`) | Complete | `ClauseErasure.approximate_negation`: replacing negated-literal coefficients by integers `≡ −1 (mod p)` preserves the clause residual norm on Boolean-labelled inputs for `p > 3`; `pow_sub_one_modEq_neg_one` covers `p^k − 1`, and `modifiedClausewiseLoss_embeddedBoolean` transfers the identity to the compiled clause-wise objective. |
| sparse junta case (unlabelled corollary of `thm:sparse-medoid-representation`) | Complete | `SparseJunta.sparse_junta_case`: if `F(x) = H(x_T)` with `|T| ≤ s` and `H` non-expansive (`NonExpansive`, equivalent to the thesis valuation form by `nonExpansive_iff_val`), the medoid ensemble with constant active set `T` represents `F` exactly and every regressor uses only the features in `T`. |
| `prop:sudoku-locator-fingerprint` | Complete | `SudokuDiagnostics.locator_fingerprint` and `locator_fingerprint_prob`: over any finite field, a committed polynomial of degree `≤ D` different from the locator `Λ_x = ∏_{violated c}(Z − α_c)` agrees with it at most `D` points, so the uniform-sample collision probability is `≤ D/Q`; `locator_monic`, `natDegree_locator`, `roots_locator` record the locator's algebra. |
| `prop:sudoku-robust-decoding` | Complete | `SudokuDiagnostics.unique_nearest_dmin` and `separation_dmin`: under robust soundness `L(x) ≥ γ d_H(x, 𝒮)`, every `x` with `L(x) < γ d_min/2` has a unique nearest solution, and two low-loss assignments with different nearest solutions are at Hamming distance `≥ d_min − 2ℓ/γ`; the general forms take any pairwise lower bound `d` in place of `d_min`. |
| `lem:reg-finite-candidates` | Complete | `RegularisedCandidates.reg_finite_candidates`: for the six-point dataset at `p = 5` with per-point loss `2^{-v_5}` and slope penalty `λ 2^{-v_5(a)}`, every `λ ≥ 0` has an attained minimum, attained by a line through two distinct data points or a horizontal line through a data point; `not_fits_one_three` excludes the vertical pair and `nonvertical_pair_count = 14`, `distinct_horizontal_count = 4` check the thesis counts. Built on `weighted_exists_global_minimizer`, a weighted norm-monotone version of the finite-search theorem for arbitrary homogeneous designs. |
| `lem:row-swap-locality` | Complete | `RowSwapLocality.row_swap_locality` and `Hcb_swap_locality`: the change of the duplicated unit-scope objective under a within-row swap is exactly the change of the two column terms and the one or two box terms containing the swapped cells; `Hcb_swap_locality_of_box_eq` sharpens the shared-box case, and `H_eq_Hcb_of_rowsArePerms` records that row terms vanish on the row-permutation state space. |
| `lem:pow2-landscape` | Complete | `PowersOfTwoLandscape.pow2_landscape`: for odd `p`, `|2^a − 2^b|_p = |2^{|a−b|} − 1|_p`, a unit iff `ord_p(2) ∤ |a−b|`; every move is a unit step for `p ∈ {11,13,23,47,73,97}` (orders `10,12,11,23,9,48` by `decide`) and for `p > 255`; strict decrease iff `ε ≡ r (mod p^{v_p(r)+1})`; and `|r|_p < |ε|_p ⇒ |r − ε|_p = |ε|_p`. `seven_inversion` gives the `p = 7` example with exact values. |
| `prop:medoid-prefix-consensus` | Complete | `PrefixConsensus.prefix_consensus_identity` (`∑_j |c − z_j|_p = m − (1 − p⁻¹) ∑_{r≥1} p^{−(r−1)} #{j : z_j ≡ c mod p^r}`, with the series proved convergent) and `medoid_iff_maximises_score` (medoid argmin = weighted prefix-score argmax on any finite candidate set); `capped_medoid_iff_maximises_score` covers the implemented bounded medoid with non-integral predictions discarded as constants. |
| `prop:strict-refinement` | Complete | `StrictRefinement.valuation_sum_eq_valuation_head` and `valuation_sum_univ_eq_valuation_head`: nonzero coefficients with strictly increasing `p`-adic valuations have every tail sum of valuation equal to its first term; `tailSum_ne_zero` shows the tails are nonzero, and `norm_sum_eq_norm_head` is the norm form without a nonvanishing hypothesis. |

## The active thesis contains more than the headline catalogue

The active thesis checkout contains 54 theorem, corollary, proposition, or
lemma environments. The 24-row catalogue above intentionally records the main
mathematical contributions, not every supporting or applied statement.

Several of the additional environments already have Lean support even though
they do not have separate catalogue rows: the independent-contact refinement,
the coreset witness-point lemma, the 3-SAT row indicator, Boolean/domain
snapping, the all-different edge and unary identities, and the Sudoku
difference-indicator calculation. The supporting-statement table above records
the additional environments that now have their own statement-faithful
declarations.

Every theorem, corollary, proposition, or lemma environment of the active
thesis now has a corresponding Lean declaration, either in the headline
catalogue or in the supporting-statement table. The only remaining gaps are
the external complexity ingredient recorded in the Partial row, together
with the following items that are prose or data rather than stated results:
the APX-hardness discussion (left open by the thesis itself), the numerical
enumeration table of the six-point regularisation example, and the Sudoku
heuristic traces.

The separate question about how many distinct solutions occur along a
regularisation path remains an open research question in the thesis. It is not
counted as an unproved theorem because the thesis does not assert it as one.


### Separate column pairing increment (15 November 2026, Sydney)

`RationalColumnPairingMachine.lean` and `RationalColumnPairing.lean` close the
per-row pairing obligation. The input is the library tagged pair of two
`RationalSum.fields` lists: all row coefficients followed by all certificate
coefficients, retaining their original `Fraction.encode` words. `row_encode`
exposes this physical source explicitly. The source contains one delimiter
per fraction in each list. Its length is exactly the produced paired-column
length plus the number of columns; this is an internal finite-alphabet format,
not `RationalWitnessEncoding.encodeInput` or the binary-counted certificate.
The decoder round trip is checked separately from machine execution.

The concrete machine has four stacks and seven control labels. One routing
pass reverses each list onto its own stack. Processing corresponding fields
from last to first writes the right word, then the left word, directly onto
the final output stack, restoring the original column order. All source bits,
delimiters, exhaustion transitions, cleanup and control reset are charged.
`Machine.zip_run` and `Machine.outputsInTime` give at most `3L+2` transitions
in the complete tagged source length. `Machine.mismatch_run` and
`rejectsInTime` handle unequal field counts in `3L+5`, clearing both tails and
any previously emitted pairs before returning `[none]`. `reject_not_output`
proves that this word cannot be a valid paired fraction list. The generic
routing theorem even permits empty raw word fields; fraction validity is a
separate contract, and no rejection of arbitrary malformed strings is claimed.
No binary counts are expanded by this machine.

`rowComputableInPolyTime` retains the response through pairing using the
existing finite-machine pair adapter, then executes the already proved
product/sum/subtraction machine. `rowOutputsInTime` returns exactly the
original unreduced residual, including its stored numerator and denominator.
The source bound is `8S²+12S+3` in original combined input/certificate bits;
`boundedRowOutputsInTime` composes it with the actual machine-time polynomial.
There is no supplied arithmetic-cost premise or tight polynomial-degree claim.
Positive row count is used only to charge the source size; the machine handles
zero columns, repeated columns, signed/unreduced fractions and cancellation.

Thesis comparison: `complexity-regimes/eth-addendum.tex`,
`prop:regression-np-complete`, at thesis commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`. Agenda/addendum hashes remain
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` /
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
This is a partial machine ingredient of the polynomial bit-time claim.
Semantic attainment and certificate size remain complete; the whole verifier,
NP membership and NP-completeness remain pending. No thesis correction, external
SAT-counter hypothesis or ETH-refutation claim is introduced.

Validation: targeted and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,343 jobs). Independent type/axiom audit checks
all 58 new explicit public declarations and ten prior endpoints: 59
standard-only reports and nine axiom-free. Full build: 1,438 standard-only,
40 axiom-free; 551 existing warnings, none in the new modules. All 213
project/adapter Lean sources pass the comment/string-aware prohibited-token
scan, and all ten dependency pins/tracked source trees are clean.
Execution examples and the final repository checks are recorded in
`AUTOMATION_LOG.md`; successful evidence is in the dated projectless `work/`
directory. No sibling, adapter, dependency, toolchain or schedule changes.

Next: parse/validate the original binary record and certificate while retaining
fields, reject oversized/mismatched binary counts within a bit-length bound,
extract a row and a reusable certificate copy, and run the outer observation
loop. Reuse the completed pairing/residual endpoint for each row, then compose
the existing norm/sum and comparison machines. The current row machine consumes
its source lists; certificate reuse across observations still needs a proved
machine. Whole-verifier runtime, NP membership and the binary-rational hardness
bridge follow; counting circuits, conditional transfers, sampling and the three
applications remain pending.


### Certificate reuse increment (16 November 2026, Sydney)

`RationalCertificateBroadcastMachine.lean` and
`RationalCertificateBroadcast.lean` close certificate copying/restoration and
construction of all observation sources. The finite source alphabet tags one
`RationalSum.fields` certificate followed by a delimited list of rows. Each row
contains the response's Boolean fraction word and its separate delimited
coefficient list. There is one certificate in the source, independent of row
count. The semantic encoders have checked decoder round trips; these do not
assert machine validation of arbitrary malformed source words.

The concrete TM2 has five stacks and eight control labels. It reads the
certificate once, restores its forward order, scans each row, copies the
certificate onto that row and a restoration stack, and restores it before the
next observation. It clears the certificate at exit and reverses the accumulated
output once. `Machine.cycle`, `rows_run` and `outputsInTime` charge all symbol
transfers, delimiters, exhaustion transitions, cleanup and control reset.
The time is at most `3L²+8L+5` in the complete single-copy source length;
`output_length_le` bounds output by `L²+L`. No arithmetic-cost premise or
binary-count expansion occurs.

`source_length_le` proves `L≤2S` in the actual original binary input plus
certificate length, by retaining every rational bit and charging the additional
delimiters to original fields. `regressionOutputsInTime` therefore gives
`12S²+16S+5` actual steps. `regression_output` identifies every produced word
with `RationalColumnPairing.rowEncoding`, in observation order. This includes
zero rows, zero columns, arbitrary rank, signs, unreduced fractions in the
internal contract, repeated coefficients and conflicting repeated observations.
The machine constructs sources; it does not yet run the residual evaluator on
them or parse the original binary record. No whole-verifier runtime, NP
membership or NP-completeness claim follows.

Thesis comparison: a partial machine ingredient of
`complexity-regimes/eth-addendum.tex`, `prop:regression-np-complete`, at thesis
commit `3ed947f5c3f82710ab2e253d235e604e3a9e97de`. The agenda/addendum hashes
remain `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` /
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
No mathematical discrepancy or thesis correction. No external SAT-counter
hypothesis is used. The weekly 13 November literature checkpoint was read;
its Smith and machine-class observations supply no replacement parser or
whole regression verifier, and no fresh literature search is claimed.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,346 jobs). An independent type/axiom audit
covers all 63 new explicit public declarations plus ten earlier endpoints:
48 standard-only reports and 25 axiom-free. Full build: 1,465 standard-only and
41 axiom-free reports, 551 existing warnings and none in the new modules.
Three kernel full-machine traces and 241 actual execution examples pass,
including zero rows/columns, reused certificates, raw empty fields, repeated
rows, signed/unreduced fractions and 129-bit numerators. Each execution checks
the time bound, exact output, reset and every private stack. Fraction cases
also compare an independently assembled existing row format and output bound.
All 216 project/adapter Lean files pass the prohibited-token scan; all ten
dependency pins and tracked source trees are unchanged and clean. Successful
logs and audit/example sources are retained in the dated projectless `work/`
directory; failed intermediate diagnostics are excluded from evidence.

Next: parse/validate original binary input/certificate words into the single-copy
source, with bounded rejection of oversized or mismatched dimensions/counts.
Then traverse the produced row words with the completed pairing/residual
machine to emit the residual list, and compose norm/sum and comparison. The
short-witness theorem and checked binary-rational hardness bridge can then
establish NP membership/completeness. Counting circuits, conditional transfers,
sampling and the three applications remain pending.


### Complete internal regression checker (17 November 2026, Sydney)

`RationalResidualListMachine.lean` supplies the missing outer observation loop.
It uses the complete `RationalColumnPairing.rowComputableInPolyTime` machine as
its body, four additional stacks and five additional control labels. Row input
symbols and residual output bits have separate finite alphabet types. The body
runs with the unprocessed rows and reversed residual prefix preserved; every
row load, result collection, delimiter, exhaustion transition, reset and final
reversal is charged. The output has exactly the original unreduced residuals,
in observation order. All private stacks are empty at halt.

`RationalResidualList.lean` proves actual runtime
`(L+1)*(P(L)+2Q(L)+2L+6)` for the complete framed list. Here `P` is the existing
row-machine time polynomial and `Q(L)=L+P(L)*machinePushBound` comes from its
checked finite program and execution theorem. This is a polynomial in encoded
source length, without an arithmetic-operation hypothesis or a claimed tight
degree. `Machine.body_run`, `iteration_cycle`, `run_bounded` and
`computableInPolyTime` expose the execution and cost proofs.

`RationalRegressionInternal.lean` composes the actual broadcast machine with
this traversal, norm traversal, exact fraction sum, threshold retention, pair-tag
removal and full fraction comparison. One certificate enters; the result is one
Boolean. The `Source` subtype expresses equal column counts in all rows; its
semantic decoder checks that property, and `rows_encode` identifies the physical
broadcast output with the row evaluator's encoding. This is not a machine
parser or a malformed-string rejection theorem. `residuals_regression` and
`loss_regression` identify the exact stored fractions, and `check_correct`
identifies acceptance with the thesis loss threshold. `input_length_le` bounds
the entire internal input, including the threshold, by `3S` for original combined
input/certificate length `S`. `outputsInTime` substitutes `3S` into the actual
composed checker time polynomial. These results include zero rows/columns,
rank deficiency, repeated/conflicting rows, signs and unreduced fractions.

Thesis comparison: `prop:regression-np-complete` at thesis commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`; agenda/addendum SHA-256 remain
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` /
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
This closes the internal arithmetic/control composition obligation. Original
binary parsing/validation and bounded dimension/count rejection remain open,
so the whole verifier, NP membership and NP-completeness remain pending.
Semantic attainment and polynomial certificate size remain complete. No thesis
correction or external SAT-counter assumption is introduced.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,350 jobs). Independent type/axiom audit checks
all 73 new explicit public declarations and ten prior endpoints: 75 reports
using only `propext`, `Classical.choice`, `Quot.sound`, and eight axiom-free.
Full build: 1,496 standard-only and 42 axiom-free reports, 555 existing warnings
and none in the new modules. Fifteen executable semantic assertions pass for
empty shapes, conflicting repeated rows, signed/unreduced fractions, negative
and exact thresholds, and primes two and three. They execute the arithmetic
specification, not the noncomputable composed TM2; its execution follows from
the universal embedding/traversal/composition proofs. All 220 project/adapter
Lean sources pass the prohibited-token scan; all ten dependency pins and
tracked sources are clean. Successful evidence is in the dated projectless
`work/` directory; failed intermediate diagnostics are excluded.

Next: parse the original binary input/certificate into the complete internal
checker source, validate fractions and all counts without expanding oversized
binary counts, and prove total rejection/runtime. Then compose short witnesses
and the checked binary-rational hardness bridge. Counting circuits, conditional
transfers, sampling and the three applications remain pending. The 13 November
human-literature checkpoint was read; no fresh external search or external
artifact audit is claimed. Upstream Smith work was preserved; dependencies,
adapters, siblings, thesis and automation schedules were unchanged.


### Retaining binary-prefix parsers (18 November 2026 Sydney)

`RationalFractionPrefix.lean` and `RationalFractionPrefixMachine.lean` close the
field-retention part of binary parsing. `parse_iff` characterizes success on
**every Boolean word** as an exact stored fraction prefix plus the unchanged
suffix. `parse_none_iff` characterizes rejection as the absence of such a prefix.
Signs, canonical magnitude bits, numerator zero and a strictly positive
denominator are checked. Unreduced fractions are retained literally; there is
no gcd normalization. The suffix may itself be malformed and is deliberately
left uninterpreted for the subsequent record parser. `output_rational_append`
and `rationalOutputsInTime` cover the original `encodeRat` serializer.

The four-stack finite TM2 stores the unary **frame width**, never the binary
numeric value, as marks on a stack. `step_cfg` proves each abstract transition
is exactly one actual TM2 step. The potential
`4*remainingInput.length + 2*frameCount + saved.length + phaseWeight`
decreases on every nonhalting transition. `outputsInTime` and
`computableInPolyTime` give `4L+10` actual steps on every input of length `L`,
including early rejection, complete input/scratch cleanup, suffix copying,
output reversal and finite-state reset. Success emits exactly `L+1` symbols:
the original bits with one delimiter at the fraction boundary. Failure emits
no symbols. No arithmetic-cost premise or unbounded control register is used.

A second entry point, `naturalComputer`, reuses the transition system to parse
canonical framed binary naturals, including zero. `natural_iff` identifies its
prefix language; `naturalOutputsInTime` and `naturalComputableInPolyTime` give
`4L+11` actual steps on every raw input, with output length at most `L+1`.
Even an exponentially large declared count stays binary. **It is not yet
rejected for being too large for the record.** Count-versus-payload bounds,
`r*(d+1)` data count, `d` certificate count, record traversal, internal-source
assembly and final checker composition remain open. This is a completed
parser component, not whole-verifier runtime, NP membership or NP-completeness.

Thesis comparison: this closes retained-field parsing in the binary-rational
verification ingredient of `prop:regression-np-complete`, at thesis commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`. The agenda and addendum hashes remain
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` and
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
No mathematical discrepancy or thesis edit was needed; no SAT-counter
hypothesis is used. The later counting, transfer and approximation milestones
remain pending.

Validation: targeted module build and full
`lake build PhdThesisLean DiscreteMetricRegression` pass (9,353 jobs).
Independent type/axiom audit covers all 59 new explicitly declared public
names and seven earlier checker/certificate/hardness endpoints: 40 use only
`propext`, `Classical.choice`, `Quot.sound` (or subsets), and 26 are axiom-free.
Full-build reports are likewise standard-only; no new-module warnings.
Four small actual-machine executions are kernel-checked. All 8,191 Boolean
words of length at most 12 pass for each entry point (16,382 executions),
against independently enumerated canonical prefix languages. Seven named
fraction/suffix cases, five malformed words and five natural/count cases also
pass, giving 16,399 actual executions in total. They include unreduced and
negative fractions, 129-bit magnitudes, a 1,000-bit suffix, truncated frames,
negative zero, zero denominator, noncanonical high bits, zero counts and a
count of `2^128` retained in binary. Output, time, cleanup and reset are checked.
All 223 project/adapter sources pass the prohibited-token scan; all ten
pinned dependency revisions and tracked sources are clean. Toolchain,
configuration and adapters are unchanged. Failed intermediate diagnostics are
excluded. Evidence: the 18 November projectless `work/` directory, including
`prefix-build.log`, `full-build.log`, `final-axiom-audit.log`, `examples.log`,
`source-scan.log`, `dependency-audit.log` and `validation-summary.log`.


### Payload-bounded binary count parsing (19 November 2026 Sydney)

`BoundedBinaryCountMachine.lean` and `BoundedBinaryCount.lean` close the
oversized-count obstacle for the original binary field format. On **every raw
Boolean word**, `output_success_iff` and `output_nil_iff` characterize success
exactly: a canonical framed natural `n`, followed by a payload of at least `n`
bits. Success emits `n` unary marks, a delimiter, and the unchanged payload;
malformed prefixes and numerically oversized counts emit the empty word.
`output_length_le` bounds the complete result by `2L+1` in original input bits.
The suffix is retained without interpreting it as a valid record.

The seven-stack finite TM2 reads the validated count most-significant bit first
and evaluates it by Horner steps. It builds a budget from the payload and
consumes budget before allocating unary count marks. `loop_run` covers both
success and overflow; `round_overflow` charges disposal of unread binary digits,
the partial count, budget and temporary stacks. `Machine.outputsInTime` gives
`10*(M+1)^2` actual transitions in the complete intermediate word length `M`,
including frame disposal, reversal, budget construction, output and full
cleanup/reset. `computableInPolyTime` and `outputsInTime` compose this machine
with the existing total natural-prefix parser, proving polynomial time on
**all original binary words**. The generic composition charges its transfers;
no tight degree for that composed polynomial is claimed. There is no runtime
premise, unbounded control register or expansion of an unchecked numeric value.

`rowCount_accepted` and `columnCount_accepted` show that genuine regression
dimensions pass this bound. Column dimensions require positive row count,
matching the thesis; no convention for arbitrary zero-row column dimensions is
claimed. `dataCount_output` yields exactly `r*(d+1)` marks for genuine encoded
data, and `certificateCount_output` yields exactly `d` for a genuine certificate.
These are preservation theorems for valid records, **not** checks of the
relationships between independently supplied headers on arbitrary records.

Thesis comparison: a completed bounded-count component of the binary-rational
verifier in `prop:regression-np-complete`, at unchanged thesis commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`. Agenda/addendum SHA-256 values remain
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` and
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
No mathematical discrepancy or thesis edit was needed. No SAT-counter
hypothesis is used. Full record traversal, dimensional/count compatibility,
fraction-field assembly into `RationalRegressionInternal.encoding`, and final
checker composition remain open. Whole-verifier runtime, NP membership and the
binary-rational hardness bridge therefore remain open; the later counting,
transfer, sampling and application milestones are unchanged.

Validation: warning-free targeted module build; full
`lake build PhdThesisLean DiscreteMetricRegression` passes (9,356 jobs).
Independent type/axiom audit checks all 74 new explicit public declarations
plus seven prior certificate/checker/hardness endpoints: 68 reports use only
`propext`, `Classical.choice`, `Quot.sound` (or subsets), and 13 are axiom-free.
The full build has 1,534 standard-only and 42 axiom-free reports. No new-module
warnings. All 226 project/adapter Lean sources pass the prohibited-token scan;
all ten pinned dependency revisions and tracked sources are clean. Toolchain,
configuration and adapters are unchanged. Actual execution evidence and final
validation details are recorded in `AUTOMATION_LOG.md` and the dated projectless
`work/` directory; failed intermediate diagnostics are excluded.

Execution validation: all 8,191 raw Boolean words through length 12 pass both
actual machines against an independently enumerated prefix/count oracle;
5,697 are accepted. Another 27 boundary/large-count and five malformed cases
pass, for 8,223 input cases (16,446 concrete machine executions), plus four
kernel-checked paired traces. Tests check output, step limits, control reset,
all private-stack cleanup, and peak unary budget/count/temporary storage at
most payload length. Cases include count zero, empty payload, exact and one-past
capacity, powers of two and counts `2^128` and `2^1024`. The tests execute the
two concrete stages; generic composed-machine transfers are covered by the
universal composition proof, not an executable test of its noncomputable witness.


### Total counted rational-list parser (20 November 2026 Sydney)

`RationalCountedFields.lean`, `RationalCountedFieldsMachine.lean` and
`RationalCountedList.lean` close counted fraction traversal in the original
binary format. `parseFields_iff` characterizes success on arbitrary payloads:
exactly the declared number of valid stored-fraction prefixes, with their
original bits and untouched suffix. Signs, canonical magnitude frames, positive
denominators, zero numerators, unreduced fractions, repeated fields and empty
lists are covered. The output delimits each fraction and the end of the list.
A suffix is deliberately retained; its validity or emptiness is not asserted.

The concrete five-stack finite TM2 loads the already bounded unary count,
consumes one mark per fraction, validates every field, retains all fraction bits,
and copies the suffix. `step_cfg` identifies each abstract transition with one
actual machine step. The decreasing potential is
`12*remaining + 4*input.length + 2*frameWidth + saved.length + phaseWeight`.
`run` includes early failure, disposal of the remaining count, frame counter,
input and partial output, and full state reset. `Machine.outputsInTime` bounds
the complete traversal by `13M+6` actual transitions in intermediate word
length `M`, including loading, delimiters and final reversal. The empty failure
marker from the count stage is also handled with complete cleanup.

`RationalCountedList.computableInPolyTime` composes this machine with the
completed bounded binary-count parser and charges the generic machine
transfers. `outputsInTime` evaluates the resulting polynomial at original raw
input length `L`; no arithmetic-cost premise or tight polynomial degree is
claimed. `output_success_iff` and `output_nil_iff` characterize the accepted
language on **every raw Boolean word** as
`encodeNat xs.length ++ xs.flatMap Fraction.encode ++ suffix`.
Malformed or oversized counts and malformed/truncated required fields reject.
No capacity premise remains: every valid fraction contributes a payload bit.
`output_length_le` gives `2L+1`. `output_encodeRats_append` identifies the exact
original rational data/certificate serialization, retaining every bit, field
order, multiplicity and subsequent section.

Thesis comparison: this closes counted-list traversal in the binary-rational
verifier ingredient of `complexity-regimes/eth-addendum.tex`,
`prop:regression-np-complete`, at unchanged thesis commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`. Agenda/addendum SHA-256 values remain
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` and
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
There is no discrepancy or thesis correction. Semantic attainment and
polynomial witness size remain complete. Whole-record dimension/count
compatibility, row assembly, final input exhaustion and composition with
`RationalRegressionInternal` remain open. Thus whole-verifier runtime, NP
membership and the binary-rational hardness bridge remain pending. Later
counting circuits, conditional transfers, sampling and applications remain
pending; no external SAT-counter hypothesis was used.

Validation: targeted build has no new-module warnings; full
`lake build PhdThesisLean DiscreteMetricRegression` passes (9,360 jobs).
Independent type/axiom audit covers all 75 new explicit public declarations
plus seven existing certificate/checker/hardness endpoints: 49 use only
`propext`, `Classical.choice`, `Quot.sound` or subsets, and 33 are axiom-free.
Full-build reports: 1,544 standard-only and 42 axiom-free; 555 existing warnings,
none in these new modules. Four small complete three-stage executions are
kernel-checked. An independent bit-splitting decoder checks all 32,767 raw
binary words through length 14 (16,750 accepted), plus 1,047 constructed and
boundary cases: 33,814 cases and 101,442 concrete machine executions in total.
Every execution checks the step limit, exact output, reset and all private
stacks. Cases include zero/multiple fields, arbitrary suffixes, signs,
unreduced and repeated fractions, 129-bit numerators, 1,000-bit suffixes,
100-field lists, truncated frames/fields, negative zero, zero denominator and
oversized binary counts. The tests execute the three concrete stages; the
noncomputable composed witness's transfer costs follow from the universal
composition proof. All 230 project/adapter Lean files pass the prohibited-token
scan; all ten dependency pins and tracked sources are clean. Successful logs,
audit/example sources and validation scripts are retained in the 20 November
projectless `work/` directory. Failed diagnostics are excluded.

Next: validate the relationships among `r`, `d`, the actual data-list count
`r*(d+1)` and certificate count `d`; partition data into response/coefficient
rows, retain the threshold, enforce complete input consumption, and produce the
existing internal checker encoding. Reuse the completed counted-list parser
and internal arithmetic checker. Upstream Smith growth work was preserved;
no dependency, adapter, toolchain, sibling, thesis or schedule changes.
The 13 November human-literature checkpoint was read; no fresh external search
or external artifact audit is claimed.


### 21 November 2026: rectangular data validation and row partitioning

`RationalRectangularFields.lean`, `RationalRectangularFieldsMachine.lean` and
`RationalRectangular.lean` close the data-shape and row-separation obligation.
For every pair of runtime unary dimensions and every tagged raw payload,
`output_success_iff` characterizes success by exactly `r` nonempty-response rows
with exactly `d` nonempty coefficient fields each, a list terminator, and an
unchanged Boolean suffix. For previously parsed valid fraction fields,
`output_fields_success_iff`/`output_fields_nil_iff` reduce this condition exactly
to the actual field count being `r*(d+1)`. Both too few and too many fields reject.
The fields need not be normalized; signs, zeros, unreduced values, order and
multiplicity remain literal. Empty row/column dimensions are supported.

The concrete six-stack finite TM2 stores both dimensions on unary stacks.
It consumes a row mark, separates the response, moves a column mark to a
restoration stack for each coefficient, and restores those marks before the
next row. It checks the data-list end and retains the suffix. Failure clears
every count, input and partial-output stack; successful exit reverses the saved
output and resets control. `step_cfg` proves one actual machine transition per
abstract transition. A decreasing potential proves total execution, including
malformed payloads. `Machine.outputsInTime` bounds all steps, including header
loading, by `4rd+21r+3d+4M+10`, where `M` is the parsed payload length.
`computableInPolyTime` gives `32(L+1)²` in complete stage input length `L`.
`output_length_le` bounds output by `M`.

`rowsWire_fractionRows` identifies the emitted rows with the existing internal
observation encoding under a fixed alphabet renaming. `output_original_data`
connects this to the original rational data-list serialization and the exact
output of `RationalCountedList`, with arbitrary suffix retained.
`originalDataOutputsInTime` bounds the actual stage by `4S²+32S+14` in original
combined input/certificate bits `S`, using positive row count to charge the
column dimension. This bound does not include constructing the combined stage
input, the preceding parser calls or their routing/transfers.

Thesis correspondence: a completed machine component of the binary-verifier
sentence in `complexity-regimes/eth-addendum.tex`, `prop:regression-np-complete`,
at unchanged thesis commit `3ed947f5c3f82710ab2e253d235e604e3a9e97de`.
Agenda/addendum hashes remain
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` and
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
The component's empty-shape allowance is stronger than the thesis dimensions;
its intermediate-input contract makes it only partial progress toward the
whole verifier. No mathematical discrepancy or thesis correction was needed.

Still open: original binary header/section routing into these stages,
certificate length `d`, threshold parsing and retention, complete input
exhaustion, internal-source assembly and final checker composition. Semantic
existence and certificate size remain complete; whole-verifier runtime,
NP membership/completeness and the checked binary-rational hardness bridge
remain pending. Counting circuits, conditional transfers, sampling and the
three applications remain pending. No external SAT-counter hypothesis is used.

Validation: targeted and full `lake build PhdThesisLean DiscreteMetricRegression`
builds pass (9,364 full-build jobs). Independent type/axiom audit covers all
101 new explicit public declarations and eight existing parser, witness,
checker and hardness endpoints: 67 standard-only reports and 42 axiom-free.
Full build: 1,557 standard-only reports, 42 axiom-free and 551 existing warnings;
there are no new-module warnings. Five complete machine traces are kernel-checked.
An independent decoder checks 17,488 dimension/raw-payload cases (all three-symbol
payloads through length six, both dimensions zero through three; 406 accepted).
Another 225 rational-list cases execute the three preceding concrete parser
stages and this machine (900 executions), with five additional large/truncated
or malformed cases. Total: 18,393 concrete stage executions, plus the five
kernel traces. Every new-stage execution checks its time bound, exact output,
control reset and all private stacks. Cases include too few/many fields,
zero dimensions, signed/unreduced/repeated fractions, 129-bit numerators,
1,000-cell fields, suffix delimiters and rejection after partial rows.
These staged tests do not assert that the missing original-record routing has
been implemented.

All 234 project/adapter Lean sources pass the prohibited-token scan; all ten
pinned dependencies have matching commits and clean tracked sources. Diff
checks pass. Successful logs, independent audit and executable examples are
in the 21 November projectless `work/` directory (`rectangle-build.log`,
`full-build.log`, `RectangularAudit.lean`, `final-axiom-audit.log`,
`RectangularExamples.lean`, `examples.log`, source/dependency audit logs and
`validation-summary.log`). Failed intermediate diagnostics are excluded.
Upstream Smith-minor obstruction work was fast-forwarded and preserved.
The latest recorded human-literature checkpoint (13 November) was read; no
fresh literature search or external artifact audit is claimed. No thesis,
sibling, dependency, adapter, toolchain or automation-schedule changes.


### 22 November 2026: original threshold/certificate suffix validation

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

### 23 November 2026: original binary dimension and data-parser composition

`RationalDimensionRouting.lean` and `RationalRecordPrefix.lean` close the
original binary header-reading and counted-data parsing obligation. The input
is an arbitrary Boolean word, with no typed dimensions or prepared suffix.
The new router retains the bounded count's terminating delimiter: zero has
`[none]`, while a failed header has an empty component. A concrete three-stack
finite TM2 computes this split in at most `2L+2` transitions, including reversal,
reset and private-stack cleanup. `splitCount_eq_iff` checks canonical binary
count decoding and the payload-capacity bound. The capacity check happens
before unary expansion, including for enormous malformed dimensions.

`RationalRecordPrefix.computableInPolyTime` composes both bounded dimension
parsers, both delimiter routers, counted rational-list validation and the
pair-preserving machines. The complete machine time is polynomial in original
binary length and includes all composition transfers; no arithmetic-cost
hypothesis is supplied. `outputsInTime` covers every raw word.
`complete_iff` states exactly when all three stage outputs carry success
markers: two canonical payload-bounded dimensions followed by the declared
number of valid stored fractions, with an arbitrary retained raw suffix.
This is a characterization of parsing markers, not a final acceptance bit.
Unreduced fractions, signs, zeros, order, multiplicity and suffix bits are
preserved. Zero dimensions remain distinguishable from failure.

`output_length_le` bounds the entire tagged output by `8L+7`.
`output_original_append` identifies original rational data with an arbitrary
suffix following the threshold, for positive row count. `output_original`
identifies the result exactly as `(countWord r,countWord d,parsedData A y B β)`.
`originalOutputsInTime` executes that entire prefix pipeline in `P(S)`, where
`S` is the actual combined original input/certificate bit length. The positive
row premise only ensures valid column dimensions pass the payload bound; it
matches the thesis and still permits zero columns, arbitrary rank, repeated
rows and conflicting responses. The total raw-word runtime has no such premise.

The remaining assembly must convert this tagged triple into the rectangular
stage's physical input while retaining `d`, preserve rows during the completed
suffix call, attach the resulting certificate/threshold pair and propagate
failure markers. These conversion/copying/reordering costs are not covered by
this prefix endpoint. The prefix does not check `r*(d+1)` agreement, validate
its retained threshold/certificate suffix, or enforce exhaustion. Those checks
already have separate machines, but their composition with this prefix and the
internal arithmetic checker remains open. Whole-verifier runtime, NP membership,
the checked binary-rational hardness bridge and NP-completeness remain open.
The later counting circuits, conditional transfers, sampling and applications
are also pending; no external SAT-counter hypothesis is used.

Compared with the binary-verifier ingredient of `prop:regression-np-complete`
in the thesis at `3ed947f5c3f82710ab2e253d235e604e3a9e97de`. Agenda/addendum
SHA-256 remain `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`
and `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
No discrepancy or mathematical correction was needed. The latest recorded
human-literature checkpoint is 13 November (ten days old); it was read, but no
fresh literature search or external artifact audit is claimed.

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


### 24 November 2026: original binary data validation with retained dimension

`RationalRectangleAssembly.lean` and `RationalRecordData.lean` connect the original
binary record to the rectangular validator. The composed machine reads both
binary dimensions, validates the counted rational list, checks the actual field
count against `r*(d+1)`, and partitions responses and coefficients into the
existing internal row encoding. It preserves the column count for subsequent
certificate validation and retains every raw suffix bit.

`output_success_iff` and `output_nil_iff` characterize success and rejection on
all raw binary words: both canonical dimensions satisfy their payload bounds,
every declared fraction is valid, and the actual data count equals `r*(d+1)`.
`output_of_incomplete` proves that any failed prefix component rejects. A valid
zero dimension retains its terminator; it cannot be confused with an absent
header. The raw threshold/certificate suffix is not validated by this endpoint.

The new four-stack finite TM2 checks the retained row and column delimiters,
copies column marks onto a separate stack, and assembles the physical rectangular
input. Its potential is `4*input.length + saved.length + count + phaseWeight`.
`Machine.step_cfg` checks each abstract transition against the actual machine;
`Machine.outputsInTime` bounds every path by `4L+10`, including failed partial
headers, full cleanup, reversal and state reset. Failure assembles two empty
unary headers with an invalid empty data payload; the rectangular stage rejects
that payload. Runtime counters are stacks; the control and register types are
finite.

`RationalRecordData.computableInPolyTime` includes the original binary parsers,
new assembly, dimension copying/preservation, rectangular validation, and all
machine transfers. `outputsInTime` covers every raw word. `output_length_le`
bounds the entire result, including retained unary `d`, by `8L+7`.
`output_original_append` and `output_original` identify the exact original
rational record's observation rows, dimension and suffix. `originalOutputsInTime`
executes the complete pipeline within its proved polynomial evaluated at the
original combined input/certificate bit length. Positive row count is needed
only for this original-record correspondence, matching the thesis; zero columns,
rank deficiency, repeated/conflicting rows, signs and unreduced stored fractions
remain supported. No arithmetic-operation cost hypothesis is introduced.

Next: split the row/data-end/suffix output into physical inputs for the completed
`RationalCertificateTail` machine, retaining the rows and expected `d`; guard the
empty rectangular failure case; attach the validated certificate/threshold pair
to the rows; compose `RationalRegressionInternal`. These suffix routing,
preservation, assembly and checker transfers remain unproved. The individual
suffix parser already checks certificate count and final exhaustion. Do not
repeat original dimension decoding, counted-data parsing, rectangle assembly,
column-count copying or rectangular validation. Whole-verifier runtime, NP
membership, the checked binary-rational hardness bridge and NP-completeness
remain open. Semantic attainment and polynomial witness size are complete.
Later linear counting circuits, conditional transfers, sampling and applications
remain pending. No external SAT-counter hypothesis is used.

Thesis comparison: this is a completed machine component of the binary-verifier
sentence in `complexity-regimes/eth-addendum.tex`, `prop:regression-np-complete`,
at unchanged thesis commit `3ed947f5c3f82710ab2e253d235e604e3a9e97de`.
Agenda/addendum SHA-256 remain
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` and
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
No discrepancy or mathematical correction is required. The latest recorded
human-literature checkpoint is 13 November (eleven days old); it was read, and
no fresh external search or external artifact audit is claimed.

Validation: targeted build and full `lake build PhdThesisLean DiscreteMetricRegression`
pass (9,372 full-build jobs). Independent type/axiom audit covers all 61 new
explicit public declarations and nine prior parser, checker, certificate and
hardness endpoints: 50 standard-only and 20 axiom-free reports. Full-build
reports are 1,593 standard-only and 42 axiom-free, with 551 existing warnings
and none in the new modules. Five complete staged traces are kernel-checked.
Independent binary and delimiter oracles agree on 8,191 raw records through
length 12 (90,101 actual stage executions; 1,409 accepted rectangles),
684 constructed/boundary records (7,524 executions), and all 66,430 words over
the nine-symbol assembly alphabet through length five. Total: 164,055 actual
concrete stage executions, checking exact outputs, transition budgets, reset
and private-stack cleanup. Cases include missing/partial headers, zero
dimensions, counts `2^128` and `2^1024`, rectangular mismatches, signed and
unreduced fractions, repeated values, 129-bit numerators, 100 fields and a
1,000-bit retained suffix. These staged executions do not simulate the generic
noncomputable composition transfers; those are covered by the universal
machine-composition proof.

All 242 project/adapter Lean sources pass the prohibited-token scan; all ten
pinned dependency checkouts have clean tracked sources. Diff checks pass.
Successful evidence is retained in the 24 November projectless `work/`
directory: `data-build.log`, `full-build.log`, `RecordDataAudit.lean`,
`final-axiom-audit.log`, `RecordDataExamples.lean`, `examples.log`,
`RectangleAssemblyExamples.lean`, `assembly-examples.log`, source/dependency
audits and `validation-summary.log`. Failed intermediate diagnostics are
excluded. Started clean at `5c7afe4`, fast-forwarded upstream `5b45cd6` and
preserved its Smith sweep multiplier-width results. No sibling, thesis,
dependency, adapter, toolchain or automation-schedule changes.

### 25 November 2026: total original-record parser with retained arithmetic inputs

`RationalRecordRouting`, `RationalRecordValidation` and `RationalRecordParser`
close original-record parsing and validation in one composed finite TM2. The
input is the original Boolean input-plus-certificate word, with no prepared
unary dimensions, parsed fields, retained rows or supplied suffix.

The new four-stack router stably separates the validated observation cells from
the dimension/suffix input in `2L+3` transitions. It retains `dataEnd` with the
rows, distinguishing valid empty data from failed data parsing. The completed
suffix machine then runs with the retained runtime column count while the rows
are preserved by the proved pair adapter. The final three-stack guard scans
both output components and either returns the entire payload or clears it,
using `2M+2` transitions. Every pass empties its private stacks and resets its
control state; the composed polynomial includes all preceding parsers, row
partitioning, preservation, reversal, guard execution and transfers.

`RationalRecordValidation.validated_iff`, together with
`RationalRecordParser.output_success_iff` and `output_nil_iff`, characterizes
success on **every raw Boolean word**: two canonical payload-bounded binary
dimensions, a counted list of valid stored fractions of length `r*(d+1)`, a
valid threshold fraction, and a counted certificate of exactly `d` valid
fractions, with complete exhaustion. Failed dimensions/data, shape or
certificate-count disagreement, malformed fields and any trailing symbols yield
empty final output. An empty certificate and zero dimensions are supported.
No fraction normalization occurs: stored signs, zeros, unreduced values, row
order and repeated fields are retained.

`computableInPolyTime` and `outputsInTime` execute this total parser in an
actual polynomial in the original raw bit length. `output_length_le` gives
`16L+14` output symbols. `output_original` identifies the exact internal
observation-row encoding (under the existing alphabet map, followed by the
data-end marker) and certificate/threshold pair.
`originalOutputsInTime` executes that correspondence at `P(totalBits A y B β)`.
Positive row count is required only for the original rational-record size and
correspondence theorem, matching the thesis; zero columns are allowed.

This completes the input-parser obligation, **not** the loss verifier or NP
membership. The remaining connection must prove that every successful parsed
payload supplies a `RationalRegressionInternal.Compatible` source, reorder and
relabel the stored words into `RationalRegressionInternal.encoding`, branch
empty parser output to `false`, and execute the internal checker with all
transfers charged. Original parsing, row preservation during suffix validation,
certificate-count agreement, complete exhaustion and joint rejection are no
longer open. After composition, join the short-witness theorem to NP membership
and prove the binary-rational encoding bridge from the existing hardness
language. Later unique-extension linear counting circuits, conditional
algorithm transfers, sampling and applications remain pending.

Correspondence: this is a proved machine component of the binary-verifier
sentence in `complexity-regimes/eth-addendum.tex`,
`prop:regression-np-complete`, at thesis commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`. The agenda and addendum remain
unchanged, with SHA-256 respectively
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` and
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
There is no mathematical discrepancy or thesis edit. Semantic attainment and
certificate size remain separately complete; the full verifier, NP membership
and NP-completeness remain unproved. No external SAT-counter hypothesis is used.

Started clean at `5787ca2`; fetched and fast-forwarded `3564e07`, retaining
upstream Smith first-turn bounds. The latest recorded human-literature review
is still the 13 November checkpoint (twelve days old); it was read, with no
fresh external search or independent external-artifact replay claimed. No
sibling repository, thesis, dependency, adapter, toolchain or schedule changed.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,375 full-build jobs). The independent type/axiom
audit checks all 79 new explicit public declarations plus nine earlier
certificate, machine and hardness endpoints: 67 standard-only and 21 axiom-free
reports. Full-build reports are 1,608 standard-only and 42 axiom-free, with 555
existing warnings and none in the new modules. All 245 project/adapter Lean
sources pass the comment/string-aware prohibited-token scan. All ten pinned
dependencies have the expected commit and clean tracked sources; configuration,
adapters and toolchain are unchanged.

Six kernel-checked staged traces and 224,698 actual concrete stage executions
pass independent binary/delimiter oracles, exact output, proved time bounds,
state reset and every private-stack cleanup check: 8,191 raw records through
length 12 across nineteen stages (155,629 executions; five accepted); 873
constructed/malformed/boundary records (16,587 executions; 62 accepted); 11,111
arbitrary ten-symbol router inputs; and 41,371 arbitrary fourteen-symbol guard
inputs. Cases include zero dimensions/certificates, mismatched rectangular and
certificate counts, noncanonical/invalid/truncated fields, negative and
unreduced fractions, repeated rows, 129-bit numerators, dimensions/counts
`2^128` and `2^1024`, 100 certificate entries and 1,000 trailing bits. Generic
noncomputable pair/composition transfers are justified by the universal Lean
proof, not by these staged executions.

Successful evidence is retained at
`/Users/gregb/Documents/Codex/2026-11-25/advance-the-formal-proof-programme-for/work/`
(`parser-build.log`, `full-build.log`, `clean-commit-build.log`,
`RecordParserAudit.lean`, `final-axiom-audit.log`, `RecordParserExamples.lean`,
`examples.log`, source/dependency audits and `validation-summary.log`). Failed
intermediate diagnostics are excluded. The full build is repeated from the
clean committed checkout before publication.


### 26 November 2026: complete polynomial-time binary rational-loss verifier

`RationalRecordSource`, `RationalRecordAssembly` and `RationalBinaryVerifier`
close the whole original-bit verifier obligation. The prime is fixed; row and
column counts, every rational field, and the certificate are runtime data.
No preparsed source, evaluated loss, or arithmetic-cost hypothesis is supplied.

`RationalRecordSource.exists_rows` groups stored fractions into rectangular
rows without normalization. `exists_source` proves that **every successful raw
parse** supplies a `RationalRegressionInternal.Compatible` source and preserves
its exact fraction encodings. It is not restricted to serializations obtained
from a typed rational matrix. `exists_source_iff` also proves the converse.

The five-stack `RationalRecordAssembly.Machine` physically relabels and reorders
certificate, observation rows and threshold. It removes the data-end marker,
clears all private stacks, and resets finite control in at most `2L+5` actual
TM2 transitions. Empty parser output produces the seven-symbol encoding of an
empty source with threshold -1. `check_rejected` proves that the existing
arithmetic checker returns false on this source. `assemble_wire` identifies
the successful output exactly with `RationalRegressionInternal.encoding`;
`source_encode` covers success and rejection. The semantic decoder in `source`
is only an identification of the machine output: it is not an uncharged
executable preprocessing step.

`RationalBinaryVerifier.computableInPolyTime` and `outputsInTime` give one
finite machine with polynomial clock `P` for **every raw Boolean word**, from
original binary parsing through residual arithmetic, fixed-prime norms,
summation and comparison. Every generic composition transfer is included.
`source_length_le` bounds the intermediate arithmetic source by `16L+21`.
`check_invalid` returns false on every record rejected by the exact parser
language. `check_true_iff` permits acceptance only through a compatible parsed
source whose exact arithmetic check succeeds. `check_stored_values` identifies
that check with the sum of rational p-adic residual norms even for unreduced
stored fractions and empty shapes.

For the thesis's original rational record, `check_correct` proves the exact
threshold equivalence and `originalOutputsInTime` gives `P(totalBits A y B β)`.
Positive row count is required only for original-record correspondence, matching
the thesis; zero columns are also supported. Rank deficiency, repeated or
conflicting observations, signs and zero residuals are retained. The polynomial
`shortTime` and `shortOriginalOutputsInTime` substitute the proved certificate
bound to give `P(12L³+10L+1)` in original **instance** bits. The existing size
bound and complete verifier are joined by `threshold_iff_short_verifier`.
No tight degree or practical runtime claim is made.

Correspondence: the actual binary-verifier sentence of
`complexity-regimes/eth-addendum.tex`, `prop:regression-np-complete`, at thesis
commit `3ed947f5c3f82710ab2e253d235e604e3a9e97de`. The agenda/addendum hashes remain
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` /
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
No discrepancy or thesis correction. Semantic existence, certificate size and
whole-verifier runtime are now separately complete. **NP membership and
NP-completeness remain open**: instantiate the library's NP language/encoding,
prove soundness for arbitrary certificate words attached to a fixed valid
instance (including unreduced fractions), charge pair packing, and prove the
reduction from the existing integral-row/natural-threshold hardness language,
including the affine case. Counting circuits, conditional transfers, sampling
and applications remain pending. No external SAT-counter hypothesis is used.

Validation: full `lake build PhdThesisLean DiscreteMetricRegression` passes
(9,378 jobs), with a clean-commit rebuild required before final handoff.
Independent type/axiom audit checks all 66 new public declarations and nine
prior certificate/machine/hardness endpoints: 65 standard-only reports and ten
axiom-free. Full-build reports are 1,627 standard-only and 42 axiom-free, with
555 existing warnings and none in these three modules. All 248 project/adapter
sources pass the prohibited-token scan; all ten dependency pins and tracked
sources are clean. Toolchain, manifest and Lake configuration are unchanged.

Fifteen kernel-checked examples cover six actual staged executions, three
malformed-word rejection contracts, and six semantic checks at primes 2 and 3
with inconsistent repeated zero-design rows, positive/zero/negative thresholds,
unreduced fractions and zero columns. Independent oracle checks pass 222,651
concrete stage executions: 8,191 raw words through length 12 over 20 stages
(163,820 executions), 873 constructed/malformed/boundary records (17,460), and
41,371 arbitrary fourteen-symbol assembly inputs. Tests check output, time,
control reset and every private stack; boundaries include huge binary counts,
129-bit numerators, 100 certificate entries and trailing data. These tests run
the concrete parsing/assembly stages; the full composed arithmetic verifier and
generic transfers are justified by the universal proofs, not a simulation claim.
Failed intermediate diagnostics are excluded from validation evidence.

Started clean at `18eb3ce`, fetched and fast-forwarded `5754c52`, preserving the
Smith pivot-credit result. Read the 13 November literature checkpoint and the
Smith plan's record of the supplied 21 November review / 22 November Ji v2
source check. Those are reused dated records, not a fresh external search or
artifact replay. No sibling repository, thesis, dependency, adapter, toolchain
or automation schedule changed. Successful evidence is retained under the
26 November projectless `work/` directory.

### 27 November 2026: ordinary binary rational regression belongs to NP

`RationalCertificateSoundness` and `RationalRegressionNP` close the ordinary
NP-membership clause of `prop:regression-np-complete`. The new endpoint is
`RationalRegressionNP.inNP p : (RationalRegressionNP.problem p).InNP` for
each fixed prime. This uses the pinned `LeanNPHardness.EncodedLanguage.InNP`
definition, whose verifier must be sound for every Boolean certificate word,
complete with a polynomial certificate bound, and realized by a finite TM2
in polynomial encoded-pair length. No machine-cost hypothesis is supplied.

The new soundness proof first fixes the original matrix, responses and
threshold. `validation_original_append` shows those rows survive an arbitrary
suffix; `validated_iff` says that suffix must be exactly the binary-counted
list of d stored fractions, with no trailing symbols. `parser_stored` retains
these literal fractions. `stored_correct` and `check_certificate` identify
their rational values with a coefficient vector of the original instance.
`sound` therefore has no certificate syntax, length or coprimality premise.
Unreduced fractions, signs, zero numerators, zero columns, arbitrary rank and
repeated/conflicting observations are covered; the row count is positive.

The encoded instance type is the subtype of canonical original binary words
having a positive-row rational representation. Its encoding is the literal
word; the subtype's classical decoder is a semantic encoding inverse and is
not invoked by the machine or used to justify a time bound. This is a typed
encoded-language NP theorem. It does not separately define membership for
malformed standalone instance words. Certificates remain arbitrary Boolean
strings, as the NP definition requires. `accepts_original_iff` proves exact
threshold correspondence for **every** original rational instance, so the
acceptance predicate does not depend on a selected representation or a
certificate-size restriction.

`packComputableInPolyTime` executes physical tag removal using the existing
finite cell-map machine, including reversal, order restoration and cleanup,
in `2S+2` transitions. `pair_length` identifies S with the instance length
plus the certificate length. `computableInPolyTime` composes this pass and
its transfer with the whole original-bit verifier. `complete` supplies a
certificate of at most `12L³+9L+1` bits in the **original instance** length L.
`polytimeVerifier` assembles these checked fields; `inNP` projects the class
membership. The complete verifier's polynomial is formal, with no tight
degree or practical-runtime assertion.

Statement comparison: thesis remains clean at
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`; agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
The thesis assumes r,d ≥ 1; the new theorem assumes only r > 0, and specializes
to it. `RationalWitnesses.loss_eq_thesis` checks the residual sign convention.
There is no discrepancy or mathematical thesis correction.

Semantic existence, certificate size, whole-verifier runtime and **ordinary
NP membership** are now separately complete. Affine NP membership in original
input bits, and a polynomial-time reduction into this binary-rational language,
remain open. The existing hardness language uses signed unit-term rows and
natural thresholds; its binary variable indices can be exponentially larger
than their bit lengths. A dense conversion cannot use the maximum label as
its width without compaction. Either prove label compaction, or start from
`FixedPrimeMaxCutMachine.encodedUnaryRegression_NPHard` and charge a dense
conversion from its unary-index size. Handle empty row lists explicitly.
Then compose hardness and NP membership, and address the affine version.
The linear unique-extension circuits, conditional counting transfers,
sampling and applications remain pending. No external SAT-counter assumption
is used by this increment.

Validation: targeted build and `lake build PhdThesisLean DiscreteMetricRegression`
pass (9,381 full-build jobs). An independent file checks all 29 new explicit
public declarations and nine earlier endpoints/classes: all 38 axiom reports
use only `propext`, `Classical.choice` and `Quot.sound`. The full build has
1,644 standard-only and 42 axiom-free reports; its 555 warnings are in existing
modules, with none in the new modules. All 251 project/adapter Lean sources
pass the comment/string-aware prohibited-token scan; all ten dependency pins
match and their tracked sources are clean. Fourteen kernel examples pass:
unreduced certificates at primes 2 and 3, missing/wrong certificate counts,
trailing bits, zero denominators, negative-zero syntax, class correspondence,
rejection at a negative threshold for every certificate, and two actual
pair-tag-removal traces including reset/private-stack cleanup. The full
composed machine remains justified by its universal proof.

Started clean at `62cbb42`, fetched and fast-forwarded `7b29c1e`, preserving
the Smith target-exposure result. Read the 13 November literature checkpoint
(now fourteen days old) and the Smith plan's record of the 21 November review
and 22 November source check. These are reused dated findings, not a fresh
search or external artifact audit. Previous verifier CI `45696012803` and
Smith CI `45877451559` are now confirmed successful. No sibling, thesis,
dependency, adapter, toolchain or schedule changes. Successful evidence is
retained in the 27 November projectless `work/` directory (`full-build.log`,
`RegressionNPAudit.lean`, `final-axiom-audit.log`, `CertificateExamples.lean`,
`examples.log`, source/dependency audits). Failed intermediate diagnostics
are excluded from verification evidence.

### 28 November 2026 — affine NP membership in original binary input bits

`RationalAffineNP.inNP` closes affine membership in the pinned
`EncodedLanguage.InNP` class. The input is the original canonical binary
matrix/response/threshold word, with positive row count; zero columns are
allowed. Certificates are arbitrary Boolean words. `accepts_original_iff`
identifies acceptance with the existence of a rational intercept c and vector β
such that `∑ i, padicNorm p (y i - ((A *ᵥ β) i + c)) ≤ B`. This is the affine
NP-membership clause of `complexity-regimes/eth-addendum.tex`,
`prop:regression-np-complete`, at each fixed prime. The subtype represents valid
instances; no separate malformed-standalone-instance language is claimed.

`RationalAffineData.Machine.outputsInTime` proves an actual three-stack finite
TM2 pass. It adds one retained column-count mark, and emits the literal binary
fraction one after each response, before the original coefficients. On every
stage word of length M its output has at most 9M+1 symbols and execution takes
at most 10M+4 transitions, including reversal, state reset and private-stack
cleanup. `original_append` proves exact equality with the ordinary parser's
data output on the unit-column design, for every original instance and every
suffix. Threshold and certificate bits survive unchanged. The unit column is
first, with the intercept first in the certificate; this ordering is equivalent
to the thesis's appended column of ones.

`sourceComputableInPolyTime` composes physical pair-tag removal, all original
binary dimension/data parsing, insertion, suffix routing, count/exhaustion
validation, failure guarding and source assembly. `computableInPolyTime` then
executes the whole residual/norm/sum/comparison machine. The classical matrix
presentation in `data` only identifies the semantic function. `source_encode`
and `verify_original` prove its agreement with the executed original-bit
pipeline; that choice is not an executed decoder or a runtime premise.
Arbitrary-certificate soundness follows through the existing ordinary verifier,
including unreduced fractions. No syntax or certificate-length hypothesis is
required by `sound_original` or `sound`.

`complete` supplies a certificate of at most `28(L+1)³+9(L+1)+1` bits in the
original instance length L, using the existing affine minimizer theorem.
`outputsInTime` gives the whole machine's polynomial clock in instance plus
certificate length. `shortOutputsInTime` substitutes the certificate bound,
equivalently giving `P(28(L+1)³+10(L+1))` in original instance bits. No tight
polynomial degree or practical-runtime assertion is made. Semantic attainment,
certificate size, whole machine runtime, ordinary NP membership and affine NP
membership are separately complete. Both dense binary-rational hardness
bridges and hence NP-completeness remain open. Start from the already hard
unary-index languages or prove compact relabeling before dense expansion;
handle empty row lists and preserve the affine intercept-pinning rows. The
linear counting circuit, conditional transfers, sampling and applications
remain pending. This increment uses no external SAT-counter hypothesis.

Thesis comparison: unchanged clean commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`; agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
The thesis assumes r,d≥1; the new theorem allows d=0 and specializes to it.
No mathematical discrepancy or thesis edit was needed.

Validation: targeted build and `lake build PhdThesisLean DiscreteMetricRegression`
pass (9,383 jobs). Independent import/type/axiom audit covers all 72 new explicit
public declarations plus nine prior endpoints/classes: 72 reports use only
`propext`, `Classical.choice`, `Quot.sound`, and nine are axiom-free. Full build:
1,661 standard-only and 42 axiom-free reports; 555 existing warnings, none in
the new modules. All 253 project/adapter Lean sources pass the comment/string-aware
prohibited-token scan; all ten dependency pins and tracked sources are clean.
Thirteen kernel examples pass: unreduced intercepts at primes 2 and 3,
missing/wrong counts, trailing bits, zero denominator, negative zero, class
correspondence, all-certificate rejection at negative thresholds, and three
actual machine traces. A further 11,231 concrete insertion-machine executions
pass independent output oracles, runtime, reset and all private-stack checks:
11,111 arbitrary ten-symbol stage words through length four and 120 original
records with zero columns, signed rational data, repeated/conflicting rows and
arbitrary suffixes including 1,000 trailing bits. The complete composed machine
and generic transfers rely on their universal proofs, not these simulations.

Started clean at `a54acd9`, fetched/fast-forwarded `411b408`, and preserved its
Smith first-cross multiplier result. Reused the 13 November literature review
(now fifteen days old) and the Smith plan's dated record of the 21 November
review/22 November source check. No fresh literature search or external artifact
replay is asserted. Previous NP CI `45891437579` and Smith CI `46054670303` are
confirmed successful. No sibling, thesis, dependency, adapter, toolchain or
schedule changes. Successful evidence is retained in the 28 November projectless
`work/` directory: `full-build.log`, `AffineNPAudit.lean`,
`final-axiom-audit.log`, `AffineExamples.lean`, `examples-final2.log`,
`machine-examples.log`, and source/dependency audits. Failed intermediate
diagnostics are excluded from verification evidence.

### 29 November 2026: exact sparse-to-dense hardness conversion and output size

`RationalDenseReduction.lean` closes the semantic and encoded-size obligations
of the remaining hardness bridge. For an instance x of the existing unary-index
integral-row language, let L be its actual encoded length (over its four-symbol
alphabet), including the final natural-threshold clause. The conversion has
exactly L dense columns. `label_lt_source`, `source_bounds` and `entry_bound`
charge coordinate labels, row count, threshold and signed integer entries to L.
No expansion of arbitrarily large binary labels is assumed polynomial.

`ordinary_loss` proves exact ordinary loss preservation under coordinate
restriction; `restrict_extend` provides the inverse witness translation.
`affine_loss` proves exact affine loss preservation for every nonempty row list,
retaining the original intercept. Every original row and its multiplicity is
retained, including the zero rows used by the existing affine hardness proof.
Only an empty row list is replaced by one zero row. This preserves ordinary
loss. In the affine case it preserves threshold acceptance because the source
threshold is natural and the zero intercept realizes loss zero; it does **not**
preserve loss at every nonzero intercept.

The endpoints `ordinary_correct` and `affine_correct` prove acceptance
biconditionals from `PadicRegressionLanguage.encodedUnaryRegression p` and
`encodedUnaryAffineRegression p` to the exact `RationalRegressionNP.problem p`
and `RationalAffineNP.problem p` languages, at every fixed prime. Both use the
same prime-independent `convert`. Its output always has positive rows and
columns. Signed/repeated/cancelling terms and repeated/conflicting observations
are permitted; all rational coefficients produced here are integral.

`convert_length` proves the **actual complete binary output word** has length
at most `2L³+9L²+13L+8`. Both dimensions, every dense zero, signed numerators,
denominators, framing, list count, threshold and empty-source padding are
included. There are at most L(L+1) data fields; each rational integer field has
at most 2L+5 bits, with the counted-list overhead included separately.
This is a size theorem, **not a machine runtime theorem**. Next construct
`TM2ComputableInPolyTime PadicRegressionLanguage.unaryEncoding
RationalRegressionNP.encoding RationalDenseReduction.convert`, charging all
scans, counters, signed accumulation and binary serialization. That one machine
will compose both existing unary hardness results with the already complete
NP memberships. Neither dense-language NP-hardness nor NP-completeness is yet
claimed. Later counting circuits, conditional transfers, sampling and compiler
applications remain open; no external SAT-counter hypothesis was used.

Thesis correspondence: this is a completed part of the hardness-composition
step of `complexity-regimes/eth-addendum.tex`, `prop:regression-np-complete`,
using the prior `thm:fixed-prime-hardness` and `cor:affine-hardness` languages.
The full proposition remains partial until machine serialization is proved.
The thesis remains clean at `3ed947f5c3f82710ab2e253d235e604e3a9e97de`;
agenda SHA-256 `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`
and addendum SHA-256
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6` are unchanged.
No mathematical discrepancy or thesis correction was needed.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,384 jobs). Independent import/type/axiom audit
of all 37 new explicit public declarations and seven earlier endpoints yields
40 reports using only `propext`, `Classical.choice`, `Quot.sound`, and four
axiom-free reports. Full build: 1,664 standard-only and 42 axiom-free reports,
551 existing warnings and none in the new module. All 254 project/adapter Lean
sources pass the comment/string-aware prohibited-token scan; all ten dependency
pins and tracked sources are unchanged and clean. Thirteen kernel examples
and 5,683 executable conversions pass: independent positive/negative occurrence
counts, rational residual evaluation and full binary-output oracles, plus the
size bound. Cases include empty/repeated rows, cancelling terms, label 1,000
and threshold 1,024. These are data-conversion evaluations, **not TM2 runs**.

Started clean at `a602e52`; fetched origin and confirmed no incoming change.
Previous affine NP CI `46064547699` passed. Reused the repository's 13 November
literature checkpoint (now sixteen days old) and the Smith plan's dated
21 November review/22 November source-check record. Those concern a different
Smith obligation; no new relevant literature search or artifact replay is
asserted. No sibling, thesis, dependency, adapter, toolchain or schedule change.
Successful evidence is in the 29 November projectless `work/` directory:
`dense-build.log`, `full-build.log`, `DenseAudit.lean`, `final-axiom-audit.log`,
`DenseExamples.lean`, `examples-final2.log`, `source-scan.log`,
`dependency-audit.log` and `validation-summary.log`. Failed intermediate
elaborations are excluded from verification evidence.

### 30 November 2026: executed sparse coefficient and binary rational field

`RationalDenseCoefficient` and `RationalDenseCoefficientBinary` close the
coefficient-computation and per-field serialization obligations inside the
remaining dense hardness bridge. The input is the actual four-symbol word
`Unary.encode [[positive k], row]`, with a runtime unary coordinate k and one
source row. The final output is exactly
`RationalWitnessEncoding.encodeRat (RationalDenseReduction.rowEntry row k : ℚ)`.
It includes the canonical sign, framed binary magnitude and denominator one.
Coordinate zero supplies the response; positive coordinates supply the design.

`Machine.run` checks a finite six-stack TM2 execution. It compares each label
with k by consuming/restoring query marks, counts matching positive and negative
occurrences separately, cancels their counts, and emits the canonical signed
unary result. `Machine.time_le` bounds the complete execution by 3S transitions
in the actual query word length S. `counts_value` identifies the result with the
previous dense coefficient definition. Empty rows, absent coordinates, k=0,
repeated literals and cancellation are included. There is no fixed-coordinate
or bounded-label premise; large queries are charged to their unary length.

The second finite machine executes sign extraction, mark collection, the pinned
unary-to-framed-binary routine, denominator emission and output restoration.
`serializer_exits` and `outputsInTime` prove its complete output and a quadratic
clock. `coefficientOutputsInTime` composes both machines with the physical
transfer of the signed unary result, proving the explicit bound
`100(S+1)²+7S+4`. `computableInPolyTime` packages that exact clock. The proofs
end in canonical halting configurations with reset control and empty private
stacks. No unit-cost arithmetic or decoding oracle is used for these runs.

`query_length` bounds S by 2L+2 for a padded source row and coordinate k≤L,
where L is the complete original unary instance length. This is a query-size
bound, not an executed query generator. The open obligation remains
`TM2ComputableInPolyTime PadicRegressionLanguage.unaryEncoding
RationalRegressionNP.encoding RationalDenseReduction.convert`:
physically retain/copy rows, generate and traverse queries for coordinates 0..L,
assemble their fields in response-first order, and emit dimensions, counted-list
framing and threshold. Preserve the existing empty-input treatment and affine
intercept-pinning rows. The new component does not yet establish either dense
NP-hardness theorem or NP-completeness. Both NP memberships remain complete;
later linear counting circuits, conditional transfers, sampling and compiler
applications remain open. No external SAT-counter hypothesis is used here.

Thesis correspondence: a completed machine component of the hardness-composition
step in `complexity-regimes/eth-addendum.tex`, `prop:regression-np-complete`.
The thesis remains clean at `3ed947f5c3f82710ab2e253d235e604e3a9e97de`;
agenda SHA-256 `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`
and addendum SHA-256
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6` are unchanged.
The exact field agrees with the prior conversion for arbitrary signed source
rows. No discrepancy or mathematical thesis edit was needed.

Validation: targeted builds and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,386 jobs). Independent import/type/axiom audit
covers all 68 new explicit definitions/theorems/abbreviations and seven earlier
endpoints: 58 reports use only `propext`, `Classical.choice`, `Quot.sound`, and
17 are axiom-free. The full build has 1,676 standard-only and 42 axiom-free
reports, with 551 existing warnings and none in the new modules. All 256
project/adapter sources pass the prohibited-token scan; all ten dependency pins
and tracked sources are unchanged and clean.

Sixteen kernel-checked examples cover ten actual scanner executions, five
binary-field oracle equalities and the composed machine's exact type. Further
execution checks pass 32,773 complete scans and 523 complete binary serializer
runs against independent occurrence-count and binary-framing oracles. Scans
check exact transition counts, reset control and every stack; serializer checks
verify its clock, halting control and all fifteen stacks (state reset follows
from the universal proof). Boundaries include unary label 1,000, 1,000 repeated
terms, complete cancellation and signed magnitudes through 4,096. These execute
the two concrete component machines; the composed transfer is justified by its
universal proof. Failed intermediate diagnostics are excluded from evidence.

Started clean at `5f2f6ce`, fetched and fast-forwarded `05bdee8`, preserving the
two-row Smith numerator result. Previous coefficient-size CI `46186553429` and
Smith CI `46298193113` passed. Reused the 13 November literature checkpoint
(now seventeen days old) and the Smith plan's dated 21/22 November review/source
record. No newer weekly report was present there; no fresh search or external
artifact replay is asserted. No sibling, thesis, dependency, adapter, toolchain
or schedule change. Successful evidence is in the 30 November projectless
`work/`: `full-build.log`, `CoefficientAudit.lean`, `final-axiom-audit.log`,
`CoefficientExamples.lean`, `examples.log` and source/dependency audit logs.

### 1 December 2026: executed complete sparse-to-dense row conversion

`RationalDenseQueries`, `RationalDenseTraversal` and `RationalDenseRow` close
query generation and complete coefficient traversal for one runtime-dimension
row of the remaining dense hardness bridge. The input is the existing word
`Unary.encode [[positive d], row]`, where d is supplied in unary. The output
is exactly the canonical binary rational fields for the response, then all d
design coefficients, including absent coordinates and coefficients that cancel.

`RationalDenseQueries.Machine.all_run` proves the execution of a finite five-stack
query generator. It reads the row once, copies/restores it for every coordinate,
descends through the physical dimension counter and prepends each query so that
the final stream has increasing coordinates 0..d. `Machine.outputsInTime`
charges all copies, restoration, framing and cleanup in `10(S+1)²` transitions,
where S is the actual input word length. `queries_wire_length` separately bounds
the generated stream by `(S+1)²` symbols. The codec has a checked round trip.

`RationalDenseTraversal.body_run` lifts every transition of the existing
coefficient machine while retaining the unread queries and reversed output.
`iteration_cycle` charges loading, coefficient computation and collection.
`run_bounded` then proves the complete traversal and final output reversal;
it does not infer runtime from a sum of standalone arithmetic estimates.
Every result is appended without an extra delimiter, giving the original
binary rational field format. The empty query list is supported as well.

`RationalDenseRow.outputsInTime` and `computableInPolyTime` compose those actual
machines, including their physical transfer, with the explicit cubic clock
`200(S+1)³`. `bits_eq` proves exact response-first order and `bits_dense_row`
proves literal equality with a row of `RationalDenseReduction.convert`.
`sourceRowOutputsInTime` substitutes the existing query bound to obtain
`200(2L+3)³` in complete original unary instance length L, **provided the
row/dimension input has already been prepared**. No preparation cost is hidden
in that corollary. Dimension zero, empty rows, missing coordinates, repeated
and opposite literals, signs and zero coefficients are included. These
machines are independent of the prime.

The whole original-instance conversion remains open. It must count L, preserve
all source rows and the final threshold, prepare each row/dimension input,
traverse the row list, and serialize both dimensions, the data count and the
rational threshold. Reuse the complete row converter rather than repeating its
queries or coefficient traversal. Preserve all zero rows in a nonempty affine
source; the previous one-zero-row treatment of empty sources remains required.
Both NP memberships are complete, but the dense NP-hardness and NP-completeness
claims are still pending. Later linear counting circuits, conditional counting
transfers, sampling and applications remain open. No external SAT-counter
hypothesis is used by this increment.

Thesis correspondence: this is a completed machine component of the
hardness-composition step in `complexity-regimes/eth-addendum.tex`,
`prop:regression-np-complete`, not a completion of that proposition. Checked
against unchanged thesis commit `3ed947f5c3f82710ab2e253d235e604e3a9e97de`.
Agenda SHA-256 remains
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`;
addendum SHA-256 remains
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
Exact row serialization agrees with the existing semantic conversion. No
mathematical discrepancy or thesis correction was needed.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,389 jobs). Independent type/axiom audit of
all 87 new explicit declarations and seven prior endpoints gives 81 reports
using only `propext`, `Classical.choice`, `Quot.sound`, and 13 axiom-free reports.
The full build gives 1,689 standard-only and 42 axiom-free reports, with 551
existing warnings and none in the new modules. All 259 project/adapter sources
pass the prohibited-token scan; all ten dependency pins and tracked sources
remain unchanged and clean.

Ten kernel examples and two universal endpoint examples pass. Independent
oracles check 5,272 complete query-generator runs, including output order,
transition bound, reset control and all five stacks, and 5,272 semantic dense-row
binary words. Boundaries include d=0, d=100, unary labels 1,000, 1,000 repeated
terms and complete cancellation. The composed coefficient traversal is supported
by its universal run proof, not by those concrete generator/serialization tests.
Failed intermediate diagnostics are excluded from validation evidence.

Started clean at `3516ea5`, fetched and fast-forwarded `e95af3b`, preserving the
second Smith pivot charge work. Both exact-commit predecessor CI runs passed.
No sibling, thesis, dependency, adapter, toolchain or schedule changes. This run
used local pinned declarations; no new literature search or external SAT artifact
compatibility check is claimed. Successful evidence is in the 1 December
projectless `work/`: `dense-row-build.log`, `full-build.log`, `DenseRowAudit.lean`,
`final-axiom-audit.log`, `DenseRowExamples.lean`, `examples-checked.log`,
`source-scan.log`, `dependency-audit.log` and `validation-summary.json`.


### 2 December 2026: executed original-source row preparation

`RationalDenseSource` closes preparation of all row inputs directly from the
original unary-index regression instance. `Machine.outputsInTime` and
`computableInPolyTime` prove that a finite seven-stack TM2 machine computes
`prepared x` in at most `10(L+1)²` actual transitions, where L is the full
original source word length, including its final natural-threshold clause.
No prepared dimension, decoded list, counter or row is supplied as a premise.

The machine scans and reverses the original word while counting L, separates
the final threshold, and visits the data rows in reverse order while prepending
complete queries. `Machine.rows_run` proves that the emitted queries retain
exact original row order and multiplicity. It copies and restores the physical
L counter for each row and counts the rows. Only an empty row list receives one
empty row. Existing zero rows, including affine intercept-pinning rows, remain
in place. Signed literals, repeated labels, cancellations, empty individual
rows, zero threshold and arbitrarily large unary labels are permitted.

The output is literally `header r L T ++ fields (rowQueries L (paddedRows rows))`
over the five-symbol alphabet `Option Unary.Sym`. The first three fields are
unary row count, dimension and threshold, each delimited by `none`. Subsequent
fields are the exact `Unary.encode [[positive L], row]` inputs expected by the
existing `RationalDenseRow` machine, mapped into `some` and delimited by `none`.
`prepared_query_bound` charges every such input by 2L+2 symbols;
`prepared_length` bounds the complete intermediate word by `5(L+1)²` symbols.
The run proof includes all scanning, copying, restoration, header emission,
state reset and private-stack cleanup. Its polynomial runtime is proved by
actual transitions, separately from this intermediate output-size bound.

This completes original-source preparation, not the entire hardness bridge.
The remaining controller must retain the three headers, execute the existing
row converter on each query, concatenate the binary fields, compute/serialize
the r*(L+1) data count and emit both binary dimensions and the rational threshold.
It must charge all loading, collection, arithmetic, serialization and physical
composition transfers. The semantic conversion and final output-size theorem
remain those of `RationalDenseReduction`; the new word is an internal machine
representation, not a replacement for the thesis binary input encoding.
Both NP memberships remain complete; dense NP-hardness and NP-completeness
remain pending. Counting circuits, conditional transfers, sampling and compiler
applications remain open. No external SAT-counter hypothesis is used here.

Thesis correspondence: a completed machine component of the hardness-composition
step of `complexity-regimes/eth-addendum.tex`, `prop:regression-np-complete`.
The proposition as a whole remains Partial. The thesis is unchanged and clean at
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`; agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`
and addendum SHA-256
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`
remain unchanged. Exact source and row-query encodings agree with the previously
proved conversion, including its separate empty-source affine acceptance
argument. No mathematical discrepancy or thesis correction was needed.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,390 jobs). Independent type/axiom audit of all
34 new explicit declarations and seven prior endpoints gives 37 reports using
only `propext`, `Classical.choice`, `Quot.sound`, and four axiom-free reports.
The full build gives 1,697 standard-only and 42 axiom-free reports, with 555
existing warnings and none in the new module. All 260 project/adapter sources
pass the comment/string-aware prohibited-token scan. All ten dependency pins
and tracked sources remain unchanged and clean.

Seven kernel examples, a universal endpoint example and a configuration
snapshot identity pass. A further 7,579 complete machine executions match
independent input/output, exact-transition-count, state-reset, all-seven-stack
and output-size oracles. Boundaries include threshold 1,024, unary labels 1,000,
1,000 repeated terms, cancelling terms and 1,000 empty data rows. The test driver
materializes each finite stack after every transition; `snapshot_eq` proves
this preserves the configuration. This avoids interpreter closure chains in
large tests without changing the machine or its formal runtime. Failed earlier
elaborations and the original interpreter-overflow run are excluded from
validation evidence; its diagnostic log is retained compressed.

Started clean at `04e1428`, fetched and fast-forwarded `07de661`, preserving the
nondividing Smith-pivot work. Both exact-commit predecessor CI runs passed.
No sibling, thesis, dependency, adapter, toolchain or schedule changes. This run
used current local pinned declarations; no fresh literature search or external
SAT-artifact compatibility check is claimed. Successful evidence is in the
2 December projectless `work/`: `source-build-final.log`, `full-build.log`,
`DenseSourceAudit.lean`, `final-axiom-audit.log`, `DenseSourceExamples.lean`,
`examples-success.log`, source/dependency audits and `validation-summary.json`.

### 3 December 2026: executed all-row dense data conversion

`RationalDenseRows` executes every prepared sparse row through the existing
`RationalDenseRow` machine, preserving three unary source headers and all
unread queries. `body_run` proves simulation of every embedded transition;
`iteration_cycle` includes physical query loading and binary output collection.
`headers_run` proves the complete traversal, including header retention,
final output reversal, reset control and empty private stacks. Its generic
clock for q rows of word length at most S is
`(q+1)*(200(S+1)^3+2S+14(S+1)^2+4)+2(r+d+T+3)`.
The header values need not agree with the row list for this generic theorem.

`RationalDenseData.outputsInTime` and `computableInPolyTime` compose that
traversal with the original-source preparation machine. They read the actual
`PadicRegressionLanguage.unaryEncoding` word and run in at most
`6000(L+1)^4` TM2 transitions in its original length L. This charges source
scanning, physical composition transfer, all row calls, their input loading,
output collection, retained headers and the final reversal. The bound is a
machine execution theorem, with no arithmetic-cost premise.

The output is `unaryHeader r ++ unaryHeader L ++ unaryHeader T ++ binaryData`.
Each unary header is n true bits followed by false. `output_eq` identifies
binaryData literally with
`(inputEntries (design x) (targets x)).flatMap encodeRat`, the original dense
conversion's response-first canonical rational fields. Original row order,
repeated rows, zero rows, absent coefficients and cancelling signed literals
are preserved. Only an empty source row list receives one zero row, as in the
previous acceptance proof. The machine is independent of the fixed prime and
serves the ordinary and affine bridges.

This closes all-row execution and its composition from the original input.
The remaining bridge obligation is to assemble the final binary record:
serialize r and L, compute/serialize r*(L+1), retain the data stream and append
the canonical rational threshold T/1, charging all transfers and serialization.
Then prove the complete `RationalDenseReduction.convert` machine theorem and
compose both hardness reductions with the already checked NP memberships.
Both NP memberships remain complete; dense NP-hardness and NP-completeness
remain pending. Counting circuits, conditional transfers, sampling and the
three applications remain open. No external SAT-counter hypothesis is used.

Thesis comparison: this is the encoding-machine component of the hardness
composition in `prop:regression-np-complete`; the full proposition remains
Partial. The clean thesis checkout remains at
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`. Agenda and addendum hashes remain
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` and
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
No mathematical discrepancy or thesis correction was needed.

Started clean at `3936380`, fetched and fast-forwarded `d8b5f30`, preserving
upstream Smith work. The predecessor and upstream exact-commit Lean CI runs
46737647292 and 46948410256 passed. Reused the local 13 November literature
checkpoint; it is twenty days old. No fresh literature search or external
artifact compatibility audit is claimed. Dependencies, adapters, toolchain,
sibling repositories and automation schedules are unchanged.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,392 jobs). An independent type/axiom audit of
all 45 public explicit declarations plus six prior endpoints yields 48 reports
using only `propext`, `Classical.choice`, `Quot.sound` and three axiom-free
reports; private simulation proofs are checked transitively. Full-build reports
are 1,709 standard-only and 42 axiom-free. There are 551 inherited warnings and
none in the new modules. All 262 project/adapter Lean files pass the prohibited
token scan; all ten dependency pins and tracked sources are clean.

Seven kernel examples, two universal endpoint examples and 7,577 semantic
output-word comparisons against independent length, padding, signed-occurrence
and framing oracles pass. Boundaries include threshold 1,024, label 1,000,
1,000 repeated literals, cancellation and 1,000 empty rows. These concrete tests
check serialization, not simulation of the composed machine. Its universal run
proof supplies the actual execution evidence. Successful build, audit, examples,
source scan and dependency evidence are in the 3 December projectless `work/`;
failed intermediate diagnostics are excluded.


### 4 December 2026: binary rational NP-completeness completed

`RationalDenseAssembly` consumes the three unary Boolean headers produced by
`RationalDenseData`. It physically copies and restores counters, computes
r*(d+1), emits framed binary r,d and entry count, retains every data bit, and
appends the canonical rational threshold T/1. `multiply_exits` proves the
executed unary multiplication and `assembler_exits` accounts for all phases,
including output restoration and empty private stacks. `outputsInTime` bounds
this complete assembler by `300(r+d+T+2)^4+4z` transitions for z data bits.
The input and output use the same Boolean stack; all intermediate stacks are
finite-alphabet work storage. There is no unit-cost arithmetic premise.

`RationalRegressionComplete.record_eq` proves literal equality with
`RationalRegressionNP.encoding.encode (RationalDenseReduction.convert x)`.
`outputsInTime` and `computableInPolyTime` compose the original-source machine
with assembly and charge the physical transfer, obtaining `50000(L+1)^4`
TM2 transitions in the original unary-index input length L. This clock includes
original scanning, padding, every row computation, query loading, collection,
header arithmetic, rational framing and output reversal. The prime-independent
bridge preserves all rows of a nonempty source, including affine pinning zeros;
the established separate empty-source acceptance proof still applies.

`ordinary_NPHard` and `affine_NPHard` compose the existing fixed-prime hardness
reductions. `ordinary_NPComplete` and `affine_NPComplete` then combine these with
the previously checked NP memberships. Those broader languages allow zero
columns. To establish the thesis's restriction directly, `RationalPositiveComplete`
restricts the instance subtype to records with r,d ≥ 1 while retaining exactly
the same bits. `restrictedVerifier` reuses the existing machines and certificate
bounds without changing any input word or introducing decoder costs.
`convertPositive` proves that the hardness bridge always lands in this subtype.
Its two NP-completeness endpoints therefore cover the exact thesis dimensions;
`ordinary_accepts` and `affine_accepts` give the literal matrix statements.

Together with the earlier semantic attainment and polynomial witness-size
proofs, this completes `complexity-regimes/eth-addendum.tex`,
`prop:regression-np-complete`, for every fixed prime. The original positive-row
condition, arbitrary rational thresholds, deficient designs and repeated or
inconsistent observations are preserved. No external SAT counter or new axiom
is used. This does not establish any ETH refutation or the subsequent conditional
counting/optimisation/sampling results. Next is the counting-preserving 3-CNF
encoding with unique extensions and a proved linear balanced population-count
circuit bound; then explicit-hypothesis algorithm transfers and applications.

Thesis comparison: the checkout remains clean at
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`, agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
No mathematical discrepancy or thesis correction was needed. Earlier dated
entries retain their historical Partial/Pending assessments; the current table
and this entry supersede those assessments for rational NP-completeness.

Validation: full `lake build PhdThesisLean DiscreteMetricRegression` passes
(9,395 jobs). An independent type/axiom audit covers all 61 new explicit
declarations and six prior witness/membership/hardness endpoints: all 67 use
only `propext`, `Classical.choice` and `Quot.sound`. Full-build reports are
1,724 standard-only and 42 axiom-free; 551 inherited warnings, none in the new
modules. All 265 project/adapter Lean sources pass the prohibited-token scan;
all ten dependency pins and tracked sources remain unchanged and clean.

Seven kernel examples and three universal runtime/NP-completeness examples
pass. Independent source-length, occurrence-count, padding and binary-framing
oracles check 7,577 complete target records, including large labels, thresholds,
repetition, cancellation and zero rows. Another 195 complete assembler machine
executions check the independent output, transition bound and every private
stack; cases include zero dimensions, d=32 and T=128. The test driver has a
kernel-proved configuration snapshot identity. The larger composed reduction
is justified by its universal execution proof, not by simulation of all its
embedded machines. Failed intermediate diagnostics are excluded.

Started clean at `a1fa22e`, fetched and fast-forwarded `f846849`, preserving
upstream Smith work. Both exact predecessor/upstream CI runs passed. Reused
the 13 November local literature checkpoint (21 days old); no new literature
search or external SAT artifact compatibility audit is claimed. Sibling
repositories, dependencies, adapters, toolchain and schedules are unchanged.
Evidence is in the 4 December projectless `work/`: `full-build.log`,
`CompleteAudit.lean`, `final-axiom-audit.log`, `CompleteExamples.lean`,
`examples.log`, `AssemblyExecutions.lean`, `assembly-executions.log`, source
and dependency audits, and `validation-summary.json`.


### 5 December 2026: counting-preserving circuit-to-3-CNF encoding

`CountingCircuitCNF` closes the unique-extension and circuit-to-CNF size
obligation in the proof of `prop:sparse-compiled-subexp`. The circuit syntax
permits only previously available input wires, adding exactly one fresh wire
per gate. Binary gates have arbitrary Boolean truth tables; constants also
work with no input variables. For every binary input pair the compiler emits
the clause excluding the wrong output. A constant gate emits four identical
three-literal clauses fixing its output. Repeated literals are permitted by
the width-at-most-three SAT convention used in the addendum.

`Circuit.satisfies_iff_eval` identifies every model of the gate clauses with
the deterministic circuit extension of its original input assignment.
`unique_extension` proves existence and uniqueness for every input, and
`acceptingEquiv` supplies inverse maps between accepted input assignments and
models after adding a true-output unit clause. Thus `count_accepting` and
`count_indexed` preserve exact assignment counts, including unused inputs,
repeated gate inputs and constant operations. No unconstrained padding
variables are introduced. The older `CNFNormalisation.normalise` has only a
satisfiability guarantee and is not used for this counting step.

`Circuit.parsimonious_encoding` combines the exact variable count n+g, exact
clause count 4g+1, width at most three and exact accepted-input count, where g
is the number of circuit gates. `indexed` renumbers wires by a finite bijection
to consecutive `Fin` identifiers. That renumbering uses `Fintype.equivFin` and
is noncomputable; this is a finite encoding/size theorem, not a serialization
machine or a construction-runtime result. The clause lists and their Boolean
checker are executable before this optional renumbering.

The full threshold encoding is still open: construct bounded-domain validity
and bounded-arity predicate circuits, a balanced population-count circuit
with a proved linear gate bound, and the threshold comparator. Prove their
composition computes the actual finite-domain objective with g=O(n+m).
Then supply a concrete binary compiler and charge its construction, and the
conditional optimisation/counting/recovery algorithms, on a compatible
machine model. Sampling and the three applications remain pending. No
external SAT-counter hypothesis or ETH-refutation claim is used here.

Thesis comparison: this proves the gate-equivalence/unique-extension step of
`complexity-regimes/eth-addendum.tex`, `prop:sparse-compiled-subexp`, with an
explicit exact size bound for a supplied circuit. It does not prove that the
needed threshold circuit exists with linear size. The thesis is clean and
unchanged at `3ed947f5c3f82710ab2e253d235e604e3a9e97de`; agenda/addendum SHA-256
remain `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768` and
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
No discrepancy or thesis correction was needed.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,396 jobs). Independent type/axiom audit covers all 36
new explicit definitions/theorems plus the two positive-dimension rational
NP-completeness endpoints: 27 reports use only `propext`, `Classical.choice`,
`Quot.sound`, and 11 are axiom-free. All 266 project/adapter Lean sources pass
the comment/string-aware prohibited-token scan; all ten dependency pins and
tracked sources remain unchanged and clean. Two new-module warnings are the
mathlib module-import advisories; there are no proof/linter warnings.

Nine kernel examples and a universal empty-input counting example pass.
Independent Python truth-table evaluation checks the actual emitted clause
lists of 512 three-gate circuits on all 32,768 complete assignments, checking
semantic acceptance, unique extensions, counts, variable numbers and widths.
These include every binary truth table, repeated inputs, unsatisfiable and
constant-output compositions. Separate kernel cases cover constants with no
inputs and an input-only circuit. The universal Lean theorems, rather than
these finite examples, establish the general result.

Started clean at `4d9fcad`, fetched and fast-forwarded `03a4fc3`, preserving
upstream Smith changes. Both exact predecessor/upstream CI runs passed.
Sibling repositories, thesis, dependencies, adapters, toolchain and schedules
are unchanged. The local 13 November literature checkpoint remains historical;
no new external literature or SAT artifact compatibility audit is claimed.
Evidence is in the 5 December projectless `work/`: `cnf-build.log`,
`full-build.log`, `CountingAudit.lean`, `final-axiom-audit.log`,
`CountingExamples.lean`, `examples.log`, `circuits.jsonl`, `check_circuits.py`,
`oracle.log`, and source/dependency audits. Failed intermediate diagnostics
are excluded from validation evidence.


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


### 7 December 2026: counting-preserving population thresholds

`PopulationThreshold` constructs a Boolean threshold comparator and composes
it with the balanced population counter. `step_correct` proves the numeric
invariant for the low-to-high scan: a false carry asks for strict comparison
of the remaining high bits. Each supplied bit adds one binary gate. A true
constant handles a threshold with nonzero bits above the supplied word;
there is no truncation of such thresholds. `atMost_correct` gives exact
comparison of an arbitrary little-endian word with any natural threshold,
using at most its width plus two gates.

`threshold_correct` proves that the composed output is true exactly when the
sum of the listed cost bits is at most t. `population_length` verifies the
counter's logarithmic output width. `threshold_gates` bounds the actual
composed circuit by 23m+5 gates for m cost occurrences. The bound is uniform
in t; it is a syntactic size bound, not a machine-time claim about reading t.
Empty lists, zero thresholds, thresholds above the entire range, repeated
cost wires and unused original inputs are retained.

`threshold_satisfies` identifies the actual accepting CNF models with circuit
evaluation and the sum inequality. `threshold_unique_extension` proves
existence and uniqueness for each accepted input. `threshold_count` proves
exact equality between the number of indexed CNF models and the number of
cost-bounded original Boolean assignments. `threshold_cnf` combines this
with at most n+23m+5 variables and 92m+21 clauses, all of width at most three,
where n is the number of Boolean input wires. No cost occurrence is deduplicated.

This closes the threshold-comparison and population-threshold encoding step
of `complexity-regimes/eth-addendum.tex`, `prop:sparse-compiled-subexp`.
The full proposition remains Partial: these are supplied Boolean cost wires,
not yet the finite-domain validity and bounded-arity predicate circuits.
Those circuits and their composition remain next. Concrete binary numbering,
serialization and compiler machine time are still absent; the indexed CNF
uses the existing noncomputable finite bijection. The explicit-counter
optimisation/counting/recovery time and space transfers, sampling and three
applications remain open. No external SAT-counter hypothesis is used here;
no compatibility check or ETH-refutation claim is made.

Thesis comparison: the thesis is clean and unchanged at
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`, with agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`
and addendum SHA-256
`25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
The comparator closes the sum-at-most-t step following the balanced adder
paragraph; the CNF theorem supplies unique extensions and exact counts for
that circuit. No mathematical discrepancy or thesis correction was needed.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,398 jobs). Independent type/axiom audit of
all 19 new explicit declarations and two positive-dimension rational
NP-completeness endpoints gives 18 standard-only and three axiom-free reports.
The only standard axioms are `propext`, `Classical.choice` and `Quot.sound`.
Full-build reports are 1,729 standard-only and 42 axiom-free; all 553 warnings
are inherited, with none in the new module. All 268 project/adapter Lean
sources pass the prohibited-token scan. All ten dependency pins and tracked
sources remain unchanged and clean.

Ten concrete kernel examples and two universal endpoint examples pass.
Independent Python checks 260 actual emitted circuits on 11,721 complete
input assignments. It checks 733,407 gate extensions against their actual
CNF blocks and counts 7,145 accepted extensions, agreeing with independent
numeric sum/comparison and assignment-count oracles. It also checks gate and
clause bounds, widths, chronological indices and output-unit constraints.
Cases include zero inputs, lengths 0–8, every binary word up to width six,
thresholds on both sides of each range, threshold 1,024, unused inputs and
sixteen repeated occurrences of one input. The universal Lean proofs establish
the general result; tests do not supply a construction-runtime theorem.

Started clean at `21e6f75`, fetched and fast-forwarded `c216297`, preserving
upstream Smith work. Exact predecessor/upstream Lean CI runs 47565132265 and
47686030656 passed. Read the historical 13 November literature checkpoint
(24 days old); no fresh literature search or external artifact audit is
claimed. Thesis, sibling repositories, dependencies, adapters, toolchain and
schedules are unchanged. Evidence is in the 7 December projectless `work/`:
`target-build.log`, `full-build.log`, `ThresholdAudit.lean`,
`final-axiom-audit.log`, `ThresholdExamples.lean`, `circuits.jsonl`,
`check_thresholds.py`, `oracle.log`, source/dependency audits and
`validation-summary.json`. Failed intermediate diagnostics are excluded.

### 8 December 2026: local predicate circuits and finite code domains

`LocalPredicateCircuit` constructs the missing local Boolean circuits using
Shannon expansion. `compile_correct` proves the truth-table semantics on the
actual supplied wire list, including repeated wires. `compile_gates` proves
exactly 4*2^k−3 gates for k inputs: constant leaves and three-gate selectors
are all charged. `batch_correct` preserves every predicate occurrence and
`batch_gates` charges at most 4*2^k gates per predicate of arity at most k.
`objective_cnf` composes these outputs with the balanced population threshold.
These are actual circuits and clauses, not assumed interfaces or operation counts.

`domain_correct` identifies validity with membership in an explicitly listed
fixed-width code domain. `constrained_correct` composes all validity predicates
and cost predicates; the former must all hold and the cost sum must be at most t.
`constrained_unique_extension` proves that each accepted Boolean input has
exactly one accepting gate extension. Empty domains reject every assignment;
repeated entries in a domain list do not create multiplicity. Empty lists of
variables or costs, zero-width codes, repeated cost occurrences and unused input
wires remain covered.

`assignmentEquiv` gives an explicit bijection from valid Boolean assignments
to a product of code-value domains, retaining the threshold restriction.
`domains_cnf` therefore proves exact assignment counts and width at most three
with at most

- nb + (4*2^K+23)(n+m)+11 variables;
- 4((4*2^K+23)(n+m)+11)+1 clauses,

where n is the number of domains, b their code width, m the number of cost
occurrences, k the Boolean cost-predicate arity bound and K=max(b,k).
For fixed b,k these are O(n+m). All padding/gate variables are constrained.

Correspondence: this completes the local truth-table construction and its
composition with domain guards and the sum threshold in the proof of
`complexity-regimes/eth-addendum.tex`, `prop:sparse-compiled-subexp`, for
supplied fixed-width code domains. The theorem remains **Partial**. The explicit
representation bridge from the thesis's listed rational domains with union
size at most q to injective b-bit codes, and from predicates on at most a
coordinates to Boolean tables on at most ab bits, remains to be supplied.
The result does not yet construct that bridge from the original rational input.
The finite indexed CNF still uses `Fintype.equivFin`; concrete binary numbering,
serialization and a machine construction-time proof remain open. Conditional
counter-based optimisation, optimum counts, recovery, time/space transfers,
sampling and the three applications remain open. No SAT-counter hypothesis
was used, and no external artifact compatibility or ETH-refutation claim is made.

The thesis remains clean at `3ed947f5c3f82710ab2e253d235e604e3a9e97de`, agenda
SHA-256 `9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
There is no mathematical discrepancy requiring a thesis correction.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,400 jobs). Independent type/axiom audit covers
all 40 new explicit declarations and two prior positive-dimension rational
NP-completeness endpoints: 31 standard-only and 11 axiom-free reports.
The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
Full-build reports are 1,736 standard-only and 42 axiom-free; 553 inherited
warnings, none from the new module. All 270 project/adapter Lean sources pass
the prohibited-token scan; all ten dependency pins/tracked sources are unchanged
and clean. Eight kernel examples include four universal endpoints and four
concrete cases. Independent Python evaluation checks 986 actual emitted circuits
on 11,348 complete inputs, 592,916 unique gate extensions and 4,810 accepted
extensions against truth-table, code-domain membership and set-valued assignment
count oracles. Every Boolean table through arity three, repeated input wires,
unused inputs, empty domains, duplicate code entries, repeated cost inputs and
thresholds through 1,024 are included. Failed intermediate diagnostics are
excluded from validation evidence.

Started clean at `1a720d1`, fetched and fast-forwarded `d944bb7`, preserving
upstream Smith work. Exact predecessor CI 47697128992 passed; no separate CI
run for fetched `d944bb7` was found. The full local build includes that work.
Read the historical 13 November literature checkpoint; no fresh external search
or counter-compatibility audit is claimed. Thesis, sibling repositories,
dependencies, adapters, toolchain and schedules are unchanged. Evidence is in
the 8 December projectless `work/`: `target-build.log`, `full-build.log`,
`LocalAudit.lean`, `final-axiom-audit.log`, `LocalExamples.lean`, `circuits.jsonl`,
`check_local.py`, `oracle.log`, source/dependency audits and `validation-summary.json`.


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


### 10 December 2026: executable circuit numbering and canonical binary CNF

`CircuitBinaryCNF` closes the concrete output-representation obligation for
`prop:sparse-compiled-subexp`. `numbering` recursively extends a supplied input
bijection, assigns each fresh gate the next index, and preserves all original
input indices (`numbering_input`). It is executable and does not use
`Fintype.equivFin`. `numberedEquiv` and `numbered_count` preserve the accepting
assignment bijection and count, including unused input variables.

`Formula.encode` serializes the declared variable count, clause count, each
clause length, literal signs and variable identifiers as a self-delimiting
binary word. The variable-count header preserves unused variables, so a formula
with no clauses still has the correct number of models. `decode_encode` and
`decode_eq_some_iff` prove exact round trips and canonical acceptance; the parser
rejects out-of-range identifiers, trailing bits and noncanonical natural frames.
Empty formulas, empty clauses and zero variable counts are retained.

`encode_length` charges the complete word. For N declared variables and M
clauses of width at most three, the length is at most
2 size(N) + 2 size(M) + 2 + M(6 size(N)+13).
`rational_binary_cnf` applies the actual executable row-major input numbering
and codec to the rational-domain threshold circuit. It retains exactly the
original rational assignment count, at most nq+H variables, at most 4H+1
width-three clauses, and the corresponding explicit binary-length bound,
where H=(4*2^max(q,aq)+23)(n+m)+11. No domain or predicate occurrence is changed.

This is a proved representation and output-size result, not a construction-time
result. The full proposition remains **Partial**. The next obligation is explicit
input/truth-table serialization and a finite-machine compiler proof charging
parsing, rational comparisons, code construction, finite table access and clause
emission. The current supplied `Cost.table` function is not an encoded machine
input. The old noncomputable indexed CNF remains available but is not used to
compute the new output. Counter-based optimisation, optimum counts, recovery,
time/space transfers, sampling and the three applications remain open. No external
counter assumption or ETH-refutation verification is claimed.

Thesis comparison: unchanged clean commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`, agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
The explicit binary output supplies the representation needed by the conditional
counter transfer; linear variables/clauses and exact counts agree with the thesis.
No mathematical discrepancy or thesis correction was needed.

Validation: targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,404 jobs). The separate type/axiom audit covers
all 32 new explicit declarations and the two positive-dimension rational
NP-completeness endpoints: 32 standard-only and two axiom-free reports.
Only `propext`, `Classical.choice` and `Quot.sound` occur. Full-build reports
are 1,748 standard-only and 42 axiom-free; 553 inherited warnings and none
from the final new source. All 274 project/adapter Lean sources pass the
prohibited-token scan; all ten dependency pins/tracked sources remain unchanged
and clean. Initial failed elaborations are excluded from validation evidence.

Twelve kernel-checked examples include three universal endpoints and nine
concrete cases, including empty formulas/clauses, unused variables, trailing
bits and an out-of-range literal. Independent Python checks 175 actual emitted
binary formulas (10,672,115 bits), 2,770 complete inputs, 1,032,513 unique gate
extensions and 162 accepted extensions. An independent canonical binary parser
recovers exactly the emitted clauses and declared variable count. The direct
rational-domain/count oracle, all wire ranges, clause widths and bit-length
bounds agree. Universal Lean proofs establish the general result.

Started clean at `fe125c9`, fetched and fast-forwarded `562e6d8`, preserving
upstream Smith work. Exact predecessor/upstream CI runs 48153786059 and
48382261666 passed. Read the historical 13 November literature checkpoint
(27 days old); no fresh literature search or external-counter compatibility
audit is claimed. Thesis, siblings, dependencies, adapters, toolchain and
schedules are unchanged. Evidence is in the 10 December projectless `work/`:
`target-build.log`, `full-build.log`, `BinaryAudit.lean`, `final-axiom-audit.log`,
`BinaryExamples.lean`, `circuits.jsonl`, `check_binary.py`, `oracle.log`,
source/dependency audits and `validation-summary.json`.


### 11 December 2026: finite predicate tables and binary compiler input

`FiniteObjectiveInput` closes the explicit-input representation obligation for
`complexity-regimes/eth-addendum.tex`, `prop:sparse-compiled-subexp`.
`Predicate` stores an ordered coordinate list and an explicit list of true
rational tuples. Membership gives its truth value. Duplicate table rows do not
multiply assignments; repeated coordinate and predicate occurrences remain.
Rows with the wrong arity or values outside the domains cannot affect valid
assignments. They are allowed input data, not additional choices.

`tabulate_correct` and `tabulate_cost` prove that a supplied mathematical
predicate can be replaced by its table on the finite palette without changing
any value or summed cost on the original domain product. `tabulate_count`
preserves all threshold counts. `tuples_length` gives exactly q^k candidate
rows for a palette of length q and arity k; `tabulate_rows_bound` gives the
uniform bound (q+1)^a when k≤a, including q=0. This is a finite representation
bridge, not a runtime assertion for evaluating arbitrary Lean functions.
The actual compiler input supplies the finite tables directly.

`Input.encode` serializes domain lists, coordinate indices, all true tuples,
the rational offset C and the natural threshold t. The domain-list count is
the variable count; indices are range-checked against it. All list frames and
indices are binary, and rational signs/numerators/denominators are retained.
`decode_encode`, `decode_eq_some_iff` and `encode_injective` prove exact
canonical parsing. Trailing data, noncanonical natural/rational spellings and
out-of-range coordinates are rejected. Empty domains, zero variables, zero-arity
predicates and arbitrary natural thresholds are covered.

`compile` is now a function from finite binary words to finite binary words.
`compile_correct` composes input decoding, the finite-table interpretation,
the existing rational-domain circuit and the canonical CNF output. It proves
exactly as many models as original assignments with objective ≤C+t, with the
same O(n+m) variable/clause bounds for fixed q,a and clauses of width at most
three. The complete input length is charged by `input_length` and
`predicate_length`; `input_counts_le` proves n+m≤L for the actual input word
length L, even with empty domain lists. `compile_output_length` bounds the
actual emitted word by (6K²+17K+2)(L+1)², where
K=q+4(4*2^max(q,aq)+23)+45.

The full thesis proposition remains **Partial**. These are proved executable
representations, semantics and input/output size bounds. They do not prove
compiler machine runtime. The next obligation is a finite-machine realization
charging parsing, rational comparisons, palette/code construction, finite table
lookup and clause emission on this encoding. The current Lean functions do not
supply that bound. Explicit-counter optimisation, optimal counts, recovery and
time/space transfers, then sampling and the three applications, remain open.
No SAT-counter assumption was used, no external artifact compatibility was
audited, and no ETH-refutation verification is claimed.

Thesis comparison: unchanged clean commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`, agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
Explicit true-tuple tables represent every bounded-coordinate predicate on the
listed domains. The offset and threshold comparison match the thesis exactly.
No mathematical discrepancy or thesis correction was needed.

Validation: the targeted build and full `lake build PhdThesisLean
DiscreteMetricRegression` pass (9,405 jobs). A separate type/axiom audit covers
all 39 new explicit declarations and the two positive-dimension rational
NP-completeness endpoints: 37 standard-only and four axiom-free reports.
Only `propext`, `Classical.choice` and `Quot.sound` occur. Full-build reports
are 1,749 standard-only and 42 axiom-free; 553 warnings are inherited, with none
from the new module. All 275 project/adapter Lean sources pass the prohibited-
token scan; all ten dependency pins/tracked sources remain unchanged and clean.
Failed intermediate elaborations are excluded from validation evidence.

Started clean at `e538ffc`, fetched and fast-forwarded `6886597`, preserving
upstream Smith work. Exact predecessor/upstream CI runs 48476642757 and
48620089016 passed. Read the historical 13 November literature checkpoint
(28 days old); no fresh literature search or external-counter compatibility
audit is claimed. Thesis, siblings, dependencies, adapters, toolchain and
schedules are unchanged. Evidence is in the 11 December projectless `work/`:
`target-build.log`, `full-build.log`, `InputAudit.lean`, `final-axiom-audit.log`,
`InputExamples.lean`, `MalformedExamples.lean`, `circuits.jsonl`, `check_input.py`,
`oracle.log`, source/dependency audits and `validation-summary.json`.

Eleven kernel-checked examples and separate malformed-input executions pass.
The latter reject every proper prefix of the selected input, a trailing bit,
a noncanonical rational, an out-of-range coordinate and a zero denominator.
Independent Python parses both input and output for 174 emitted formulas
(43,779 input bits and 10,617,342 output bits). It checks 2,763 complete Boolean
inputs, 1,031,344 unique gate extensions and 163 accepted extensions against
direct rational-domain and finite-table enumeration. Actual clause widths,
wire ranges, linear size, input count charges and both output-length bounds
agree. Cases include duplicate domains/table rows, repeated coordinates and
predicates, irrelevant/wrong-arity table rows, empty domains, zero variables,
zero-arity predicates, negative/nonintegral rationals, padding and threshold
1,024. These tests supplement the universal Lean proofs; they do not supply
compiler machine runtime.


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

### 17 December 2026: one binary-input tuple machine

`FiniteTupleBinary.outputsInTime` closes the original-input composition
obligation for the fixed-arity coordinate-access component of
`complexity-regimes/eth-addendum.tex`, `prop:sparse-compiled-subexp`.
For each fixed k, one finite TM2 starts with k binary natural prefixes followed
by the original counted rational assignment and halts with exactly the canonical
`encodeRats` word for the selected tuple. Binary parsing, bounded unary index
construction, pair preservation, source routing, repeated traversal, all
intermediate transfers, count framing and cleanup are included. Coordinates can
repeat and appear in any order. Zero arity, empty assignments (at zero arity),
negative and nonintegral values are covered. `selected_guard` discharges the
parser's extra end marker: it never becomes a selected domain value.

Let L be the original binary word length, M=(k+1)(2L+1), and P_k the already
checked preparation machine's time polynomial. The complete execution takes
at most P_k(L)+8(kM+1)^2+3M^2+12M+4kM+13 transitions. The added traversal/framing
overhead is quadratic in L for fixed k. `wordsOutputsInTime` uses the sharper
selected-storage bound kM instead of M² and supports empty word fields, which
is needed for the end marker. `output_length` bounds the complete canonical
output by 3kM+1 bits. The execution theorem uses `TM2OutputsInTime`, whose
halted configuration includes reset control and empty private stacks.

This is an actual machine composition theorem on valid fixed-arity inputs.
**The arity is still a fixed program parameter, and the binary word starts after
the coordinate-list count header.** Dispatch from that header, extraction from
the nested objective record, arbitrary-index rejection, canonical validation,
complete query/table storage, palette/code construction and clause emission
remain open. The theorem does not give a whole-input rejection contract or a
single polynomial uniform in unbounded k. The complete compiler, conditional
counter time/space transfers, sampling and applications remain open. Rational
NP-completeness remains complete. No external SAT-counter assumption or
compatibility claim is used, and no ETH-refutation verification is claimed.

Thesis comparison: unchanged clean commit
`3ed947f5c3f82710ab2e253d235e604e3a9e97de`, agenda SHA-256
`9a1de32f9ee6c359fd92447f4492671f8a7dbbaac90b665b611223408a3b3768`,
addendum SHA-256 `25fa65a1b097da0b35a83074b9d4515d9a84aac7d4ea74dd45f267edee77b3c6`.
This supplies fixed-arity binary coordinate access used by explicit predicates;
it is a partial ingredient of the proposition and needs no thesis correction.
Started clean at `a21572e`, fetched and fast-forwarded `58931e9`, preserving the
Smith pivot-width obstruction. Exact predecessor CI 49639113881 passed. Read
the historical 13 November literature checkpoint and the later scope notes in
the Smith plan; these are historical records, not a fresh literature search or
external-counter audit. Thesis, siblings, dependency pins, adapters, toolchain
and automation schedules are unchanged.

Validation: targeted and full `lake build PhdThesisLean DiscreteMetricRegression`
pass (9,413 jobs); the new module is warning-free. Separate type/axiom audit
covers all six explicit new declarations and both existing positive-dimension
rational NP-completeness endpoints. All eight reports use only `propext`,
`Classical.choice` and `Quot.sound`. Full-build reports comprise 1,782
standard-only and 42 axiom-free reports; 559 warnings are inherited. All 283
project/adapter sources pass the prohibited-token scan. All ten dependency pins
and tracked dependency sources remain unchanged and clean.

Three kernel-checked complete-machine examples pass. Six further kernel
reductions execute the entire composed machine from original binary bits,
including every parser, for 11,237 transitions in total (77, 257, 803, 1,139,
3,857 and 5,104 steps). Independent Python re-encoding checks all six exact
canonical outputs, input-stack exhaustion and output-size bounds. Cases cover
empty and nonempty assignments at zero arity, zero, negative and fractional
values, repeated and reordered coordinates. These reductions execute the whole
machine, unlike the previous preparation tests that started from parser-function
outputs. The universal theorem, rather than these finite cases, proves the
polynomial runtime and canonical cleanup of all private stacks. Failed
intermediate elaborations are excluded from final validation evidence.

Evidence: the 17 December projectless `work/`, including `target-build.log`,
`full-build.log`, `BinaryTupleAudit.lean`, `final-axiom-audit.log`,
`BinaryTupleExamples.lean`, `machine-executions.log`, `check_executions.py`,
`oracle.log`, source/dependency audits and `validation-summary.json`.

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

On 29 December 2026, `SmithOutsideMinor.cross_scaledTail_gain` sharpened the
two-row cleared-pass estimate to a product of individual target-to-gcd
quotients at actual mixed visits. The polynomial prefix-growth witness and
the uniform encoded machine for `thm:max-polytime` remain open.
