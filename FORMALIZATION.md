# Manuscript and formal evidence

[Results](RESULTS.md) · [Claim register](#claims) · [Hypotheses](lean/ASSUMPTIONS.md) · [Builds](lean/BUILDS.md) · [Open problems](STATUS.md)

Among 191 numbered items, the coverage counts are **4 exact, 78 partial, 8 conditional, 101 uncovered**. An exact match covers the numbered mathematical assertion under its stated hypotheses. Partial means a subresult or restricted case. Conditional means that a further input is required. Uncovered means no checked theorem assigned. A calculation or a written argument has its own status.

The 144 [claims](claims.json) link to [items](items.json) in 188 pairs. Use the component and full name together in [declarations](declarations.json). Of 1,576 audited names, 967 are theorem entries. This includes helpers. 876 names have no assigned claim and contribute no separate coverage. Reused names, tests and axiom reports add no manuscript results.

L1 denotes a proof in the declared model, L2 an implication under additional inputs, L3 a written argument and L4 an external calculation or proposed enclosure. The status beside each claim records what was achieved. OPEN denotes an outstanding target. A predicate states an assumption without establishing it. Follow successor links for the later threshold proofs.

[1](#note-1) · [2](#note-2) · [3](#note-3) · [4](#note-4) · [5](#note-5) · [6](#note-6) · [7](#note-7) · [8](#note-8) · [9](#note-9) · [10](#note-10) · [11](#note-11) · [12](#note-12) · [13](#note-13) · [14](#note-14) · [15](#note-15)

## Note 1

[Identical count laws and a sharp edge discrepancy](RESULTS.md#note-1) · [Top](#manuscript-and-formal-evidence)

<a id="item-1-1"></a>

### Item 1.1

[1.1](RESULTS.md#item-1-1) · **exact** · [Note p. 1](pdf/01.pdf#page=1) · [Volume p. 2](pdf/volume.pdf#page=2) · [TeX L22](notes/01.tex#L22)

All binary words over a commutative ring with equal traces and determinants. The cycle specialization has at least two cells and real activities.

Selected theorem · [MatchingEdgeResponse.trace_word_swap](lean/counts/MatchingEdgeResponse/TraceWord.lean#L61)

[counts-01](#counts-01) · [counts-02](#counts-02)

<a id="item-1-2"></a>

### Item 1.2

[1.2](RESULTS.md#item-1-2) · **partial** · [Note p. 1](pdf/01.pdf#page=1) · [Volume p. 2](pdf/volume.pdf#page=2) · [TeX L34](notes/01.tex#L34)

The fixed assignments, equal size law and gap 934/3763 are proved. The risk theorem uses an integrable estimator with a common random input. Passing from independent count samples to that representation is a written step.

Selected theorem · [MatchingEdgeResponse.Example.exact_gap](lean/counts/MatchingEdgeResponse/Exact.lean#L72)

[counts-03](#counts-03) · [counts-04](#counts-04) · [counts-10](#counts-10)

Separate calculations · [check.py](check.py)

<a id="item-1-3"></a>

### Item 1.3

[1.3](RESULTS.md#item-1-3) · **partial** · [Note p. 2](pdf/01.pdf#page=2) · [Volume p. 3](pdf/volume.pdf#page=3) · [TeX L63](notes/01.tex#L63)

Lean gives non-strict slope and affine comparisons. The strict versions use a separate exclusion of equality.

[counts-05](#counts-05)

<a id="item-1-4"></a>

### Item 1.4

[1.4](RESULTS.md#item-1-4) · **exact** · [Note p. 2](pdf/01.pdf#page=2) · [Volume p. 3](pdf/volume.pdf#page=3) · [TeX L86](notes/01.tex#L86)

For every admissible finite graph and every edge the absolute difference is strictly below J. Approach to J belongs to 1.5.

Selected theorem · [MatchingEdgeResponse.Graph.strict_edge_bound](lean/counts/MatchingEdgeResponse/UpperBound.lean#L66)

[counts-05](#counts-05) · [counts-11](#counts-11)

<a id="item-1-5"></a>

### Item 1.5

[1.5](RESULTS.md#item-1-5) · **conditional** · [Note p. 3](pdf/01.pdf#page=3) · [Volume p. 4](pdf/volume.pdf#page=4) · [TeX L128](notes/01.tex#L128)

Marked and density convergence at fixed positive levels are inputs. Exclusion of equality is unconditional.

[counts-06](#counts-06) · [counts-07](#counts-07) · [counts-08](#counts-08) · [counts-09](#counts-09) · [counts-11](#counts-11) · [counts-12](#counts-12)

## Note 2

[When a strengthening bond loses occupancy](RESULTS.md#note-2) · [Top](#manuscript-and-formal-evidence)

<a id="item-2-1"></a>

### Item 2.1

[2.1](RESULTS.md#item-2-1) · **partial** · [Note p. 1](pdf/02.pdf#page=1) · [Volume p. 5](pdf/volume.pdf#page=5) · [TeX L4](notes/02.tex#L4)

The general box, open faces and simultaneous feasibility need additional proof.

[reversal-01](#reversal-01) · [reversal-02](#reversal-02)

<a id="item-2-2"></a>

### Item 2.2

[2.2](RESULTS.md#item-2-2) · **uncovered** · [Note p. 1](pdf/02.pdf#page=1) · [Volume p. 5](pdf/volume.pdf#page=5) · [TeX L20](notes/02.tex#L20)

No checked theorem assigned to this item.

<a id="item-2-3"></a>

### Item 2.3

[2.3](RESULTS.md#item-2-3) · **exact** · [Note p. 2](pdf/02.pdf#page=2) · [Volume p. 6](pdf/volume.pdf#page=6) · [TeX L37](notes/02.tex#L37)

A simple graph and positive gains give both directions of the range test, free or fixed initial occupancy. This includes the singleton case.

Selected theorem · [PHYS437.BridgeReversal.fixedMarginalRange](lean/reversal/BridgeReversal/Interval.lean#L33)

[reversal-01](#reversal-01) · [reversal-04](#reversal-04) · [reversal-06](#reversal-06) · [reversal-11](#reversal-11) · [reversal-14](#reversal-14)

<a id="item-2-4"></a>

### Item 2.4

[2.4](RESULTS.md#item-2-4) · **partial** · [Note p. 2](pdf/02.pdf#page=2) · [Volume p. 6](pdf/volume.pdf#page=6) · [TeX L55](notes/02.tex#L55)

Count caps and molecule caps require their own argument.

[reversal-03](#reversal-03)

<a id="item-2-5"></a>

### Item 2.5

[2.5](RESULTS.md#item-2-5) · **exact** · [Note p. 3](pdf/02.pdf#page=3) · [Volume p. 7](pdf/volume.pdf#page=7) · [TeX L66](notes/02.tex#L66)

On a simple graph with all gains above one the equivalence quantifies over a single shared positive starting assignment for all three signs.

Selected theorem · [PHYS437.BridgeReversal.jointFeasibility](lean/reversal/BridgeReversal/Feasibility.lean#L36)

[reversal-02](#reversal-02) · [reversal-05](#reversal-05)

Separate calculations · [check.py](check.py)

<a id="item-2-6"></a>

### Item 2.6

[2.6](RESULTS.md#item-2-6) · **uncovered** · [Note p. 3](pdf/02.pdf#page=3) · [Volume p. 7](pdf/volume.pdf#page=7) · [TeX L78](notes/02.tex#L78)

No checked theorem assigned to this item.

<a id="item-2-7"></a>

### Item 2.7

[2.7](RESULTS.md#item-2-7) · **uncovered** · [Note p. 3](pdf/02.pdf#page=3) · [Volume p. 7](pdf/volume.pdf#page=7) · [TeX L88](notes/02.tex#L88)

No checked theorem assigned to this item.

<a id="item-2-8"></a>

### Item 2.8

[2.8](RESULTS.md#item-2-8) · **partial** · [Note p. 4](pdf/02.pdf#page=4) · [Volume p. 8](pdf/volume.pdf#page=8) · [TeX L105](notes/02.tex#L105)

The path gives approach only. The general upper bound and nonattainment remain on paper.

[reversal-15](#reversal-15)

## Note 3

[Partner redistribution on finite networks](RESULTS.md#note-3) · [Top](#manuscript-and-formal-evidence)

<a id="item-3-1"></a>

### Item 3.1

[3.1](RESULTS.md#item-3-1) · **uncovered** · [Note p. 1](pdf/03.pdf#page=1) · [Volume p. 9](pdf/volume.pdf#page=9) · [TeX L11](notes/03.tex#L11)

No checked theorem assigned to this item.

Separate calculations · [check.py](check.py)

<a id="item-3-2"></a>

### Item 3.2

[3.2](RESULTS.md#item-3-2) · **uncovered** · [Note p. 1](pdf/03.pdf#page=1) · [Volume p. 9](pdf/volume.pdf#page=9) · [TeX L27](notes/03.tex#L27)

No checked theorem assigned to this item.

<a id="item-3-3"></a>

### Item 3.3

[3.3](RESULTS.md#item-3-3) · **uncovered** · [Note p. 2](pdf/03.pdf#page=2) · [Volume p. 10](pdf/volume.pdf#page=10) · [TeX L52](notes/03.tex#L52)

No checked theorem assigned to this item.

<a id="item-3-4"></a>

### Item 3.4

[3.4](RESULTS.md#item-3-4) · **uncovered** · [Note p. 2](pdf/03.pdf#page=2) · [Volume p. 10](pdf/volume.pdf#page=10) · [TeX L84](notes/03.tex#L84)

No checked theorem assigned to this item.

<a id="item-3-5"></a>

### Item 3.5

[3.5](RESULTS.md#item-3-5) · **uncovered** · [Note p. 3](pdf/03.pdf#page=3) · [Volume p. 11](pdf/volume.pdf#page=11) · [TeX L107](notes/03.tex#L107)

No checked theorem assigned to this item.

Separate calculations · [ring_bound.py](ring_bound.py) · [comparisons.py](comparisons.py)

<a id="item-3-6"></a>

### Item 3.6

[3.6](RESULTS.md#item-3-6) · **uncovered** · [Note p. 4](pdf/03.pdf#page=4) · [Volume p. 12](pdf/volume.pdf#page=12) · [TeX L138](notes/03.tex#L138)

No checked theorem assigned to this item.

<a id="item-3-7"></a>

### Item 3.7

[3.7](RESULTS.md#item-3-7) · **uncovered** · [Note p. 5](pdf/03.pdf#page=5) · [Volume p. 13](pdf/volume.pdf#page=13) · [TeX L169](notes/03.tex#L169)

No checked theorem assigned to this item.

## Note 4

[Optimal partner patterns on a cycle](RESULTS.md#note-4) · [Top](#manuscript-and-formal-evidence)

<a id="item-4-1"></a>

### Item 4.1

[4.1](RESULTS.md#item-4-1) · **partial** · [Note p. 1](pdf/04.pdf#page=1) · [Volume p. 14](pdf/volume.pdf#page=14) · [TeX L11](notes/04.tex#L11)

The affine TV identity and periodic law do not give the spectral limit or converse realization.

[rings-01](#rings-01) · [rings-02](#rings-02) · [rings-03](#rings-03)

<a id="item-4-2"></a>

### Item 4.2

[4.2](RESULTS.md#item-4-2) · **uncovered** · [Note p. 2](pdf/04.pdf#page=2) · [Volume p. 15](pdf/volume.pdf#page=15) · [TeX L64](notes/04.tex#L64)

No checked theorem assigned to this item.

Separate calculations · [corners.py](certificates/corners.py)

<a id="item-4-3"></a>

### Item 4.3

[4.3](RESULTS.md#item-4-3) · **partial** · [Note p. 3](pdf/04.pdf#page=3) · [Volume p. 16](pdf/volume.pdf#page=16) · [TeX L103](notes/04.tex#L103)

The boundary equation alone does not classify optimal inputs.

[rings-04](#rings-04)

<a id="item-4-4"></a>

### Item 4.4

[4.4](RESULTS.md#item-4-4) · **uncovered** · [Note p. 3](pdf/04.pdf#page=3) · [Volume p. 16](pdf/volume.pdf#page=16) · [TeX L127](notes/04.tex#L127)

No checked theorem assigned to this item.

<a id="item-4-5"></a>

### Item 4.5

[4.5](RESULTS.md#item-4-5) · **partial** · [Note p. 5](pdf/04.pdf#page=5) · [Volume p. 18](pdf/volume.pdf#page=18) · [TeX L175](notes/04.tex#L175)

Zero changes must first be derived from optimality.

[rings-05](#rings-05)

<a id="item-4-6"></a>

### Item 4.6

[4.6](RESULTS.md#item-4-6) · **uncovered** · [Note p. 5](pdf/04.pdf#page=5) · [Volume p. 18](pdf/volume.pdf#page=18) · [TeX L188](notes/04.tex#L188)

No checked theorem assigned to this item.

<a id="item-4-7"></a>

### Item 4.7

[4.7](RESULTS.md#item-4-7) · **partial** · [Note p. 6](pdf/04.pdf#page=6) · [Volume p. 19](pdf/volume.pdf#page=19) · [TeX L240](notes/04.tex#L240)

Derive the model recurrence and strict loss per unequal join, including sparse defects.

[rings-06](#rings-06)

<a id="item-4-8"></a>

### Item 4.8

[4.8](RESULTS.md#item-4-8) · **partial** · [Note p. 7](pdf/04.pdf#page=7) · [Volume p. 20](pdf/volume.pdf#page=20) · [TeX L292](notes/04.tex#L292)

Widths and global competition need the full remainder estimate.

[rings-07](#rings-07) · [rings-08](#rings-08)

<a id="item-4-9"></a>

### Item 4.9

[4.9](RESULTS.md#item-4-9) · **uncovered** · [Note p. 8](pdf/04.pdf#page=8) · [Volume p. 21](pdf/volume.pdf#page=21) · [TeX L329](notes/04.tex#L329)

No checked theorem assigned to this item.

Separate calculations · [corners.py](certificates/corners.py)

<a id="item-4-10"></a>

### Item 4.10

[4.10](RESULTS.md#item-4-10) · **partial** · [Note p. 9](pdf/04.pdf#page=9) · [Volume p. 22](pdf/volume.pdf#page=22) · [TeX L354](notes/04.tex#L354)

Individual crossings have existence brackets. Uniqueness and exclusions require more.

[rays-01](#rays-01) · [rays-02](#rays-02) · [rays-03](#rays-03) · [rays-05](#rays-05) · [rays-06](#rays-06)

Separate calculations · [scalar.py](certificates/scalar.py)

<a id="item-4-11"></a>

### Item 4.11

[4.11](RESULTS.md#item-4-11) · **uncovered** · [Note p. 9](pdf/04.pdf#page=9) · [Volume p. 22](pdf/volume.pdf#page=22) · [TeX L370](notes/04.tex#L370)

No checked theorem assigned to this item.

Separate calculations · [rectangles.py](certificates/rectangles.py)

<a id="item-4-12"></a>

### Item 4.12

[4.12](RESULTS.md#item-4-12) · **partial** · [Note p. 10](pdf/04.pdf#page=10) · [Volume p. 23](pdf/volume.pdf#page=23) · [TeX L401](notes/04.tex#L401)

The pure comparisons leave other spacings, noncomplementary, mixed and variable-scale competitors. See the separate finite certificate.

[rings-08](#rings-08) · [rays-04](#rays-04)

Separate calculations · [eight.py](certificates/eight.py)

<a id="item-4-13"></a>

### Item 4.13

[4.13](RESULTS.md#item-4-13) · **uncovered** · [Note p. 11](pdf/04.pdf#page=11) · [Volume p. 24](pdf/volume.pdf#page=24) · [TeX L418](notes/04.tex#L418)

No checked theorem assigned to this item.

Separate calculations · [interfaces.mjs](certificates/interfaces.mjs)

<a id="item-4-14"></a>

### Item 4.14

[4.14](RESULTS.md#item-4-14) · **partial** · [Note p. 11](pdf/04.pdf#page=11) · [Volume p. 24](pdf/volume.pdf#page=24) · [TeX L436](notes/04.tex#L436)

Interval splitting does not construct global potentials or certify the proposed broad cover.

[rays-05](#rays-05) · [rays-06](#rays-06)

Separate calculations · [bounds.py](certificates/bounds.py)

## Note 5

[Pair data, observed labels and cancellation](RESULTS.md#note-5) · [Top](#manuscript-and-formal-evidence)

<a id="item-5-1"></a>

### Item 5.1

[5.1](RESULTS.md#item-5-1) · **partial** · [Note p. 1](pdf/05.pdf#page=1) · [Volume p. 26](pdf/volume.pdf#page=26) · [TeX L9](notes/05.tex#L9)

The finite lag, size-law and TV statements are checked in the cycle encoding. The passage to abstract graph automorphisms and all admissibility conventions is written separately.

Selected theorem · [PHYS437.HiddenStructure.scoreInterval](lean/hidden/HiddenStructure.lean#L674)

[hidden-01](#hidden-01) · [hidden-02](#hidden-02) · [hidden-03](#hidden-03) · [hidden-04](#hidden-04)

Separate calculations · [homometry.py](certificates/homometry.py)

<a id="item-5-2"></a>

### Item 5.2

[5.2](RESULTS.md#item-5-2) · **uncovered** · [Note p. 1](pdf/05.pdf#page=1) · [Volume p. 26](pdf/volume.pdf#page=26) · [TeX L35](notes/05.tex#L35)

No checked theorem assigned to this item.

Separate calculations · [twelve.py](certificates/twelve.py)

<a id="item-5-3"></a>

### Item 5.3

[5.3](RESULTS.md#item-5-3) · **partial** · [Note p. 2](pdf/05.pdf#page=2) · [Volume p. 27](pdf/volume.pdf#page=27) · [TeX L71](notes/05.tex#L71)

The algebraic observation identity leaves the infinite chain and width analysis.

[hidden-05](#hidden-05)

<a id="item-5-4"></a>

### Item 5.4

[5.4](RESULTS.md#item-5-4) · **uncovered** · [Note p. 4](pdf/05.pdf#page=4) · [Volume p. 29](pdf/volume.pdf#page=29) · [TeX L122](notes/05.tex#L122)

No checked theorem assigned to this item.

Separate calculations · [homometry.py](certificates/homometry.py)

<a id="item-5-5"></a>

### Item 5.5

[5.5](RESULTS.md#item-5-5) · **partial** · [Note p. 4](pdf/05.pdf#page=4) · [Volume p. 29](pdf/volume.pdf#page=29) · [TeX L133](notes/05.tex#L133)

One distance does not give the summed detector or global selection.

[hidden-05](#hidden-05)

<a id="item-5-6"></a>

### Item 5.6

[5.6](RESULTS.md#item-5-6) · **partial** · [Note p. 5](pdf/05.pdf#page=5) · [Volume p. 30](pdf/volume.pdf#page=30) · [TeX L171](notes/05.tex#L171)

The root derivatives cover only part of the marked reconstruction.

[transverse-01](#transverse-01)

<a id="item-5-7"></a>

### Item 5.7

[5.7](RESULTS.md#item-5-7) · **partial** · [Note p. 6](pdf/05.pdf#page=6) · [Volume p. 31](pdf/volume.pdf#page=31) · [TeX L187](notes/05.tex#L187)

Local table algebra leaves label normalization and finite and periodic comparisons.

[hidden-06](#hidden-06) · [transverse-06](#transverse-06)

Separate calculations · [ports.py](certificates/ports.py)

<a id="item-5-8"></a>

### Item 5.8

[5.8](RESULTS.md#item-5-8) · **partial** · [Note p. 6](pdf/05.pdf#page=6) · [Volume p. 31](pdf/volume.pdf#page=31) · [TeX L215](notes/05.tex#L215)

Full physical labels, interface estimates and global widths remain.

[hidden-06](#hidden-06)

<a id="item-5-9"></a>

### Item 5.9

[5.9](RESULTS.md#item-5-9) · **uncovered** · [Note p. 8](pdf/05.pdf#page=8) · [Volume p. 33](pdf/volume.pdf#page=33) · [TeX L295](notes/05.tex#L295)

No checked theorem assigned to this item.

<a id="item-5-10"></a>

### Item 5.10

[5.10](RESULTS.md#item-5-10) · **uncovered** · [Note p. 9](pdf/05.pdf#page=9) · [Volume p. 34](pdf/volume.pdf#page=34) · [TeX L302](notes/05.tex#L302)

No checked theorem assigned to this item.

<a id="item-5-11"></a>

### Item 5.11

[5.11](RESULTS.md#item-5-11) · **uncovered** · [Note p. 10](pdf/05.pdf#page=10) · [Volume p. 35](pdf/volume.pdf#page=35) · [TeX L319](notes/05.tex#L319)

No checked theorem assigned to this item.

<a id="item-5-12"></a>

### Item 5.12

[5.12](RESULTS.md#item-5-12) · **partial** · [Note p. 10](pdf/05.pdf#page=10) · [Volume p. 35](pdf/volume.pdf#page=35) · [TeX L342](notes/05.tex#L342)

A finite bond identity does not give tangency or global winners.

[hidden-07](#hidden-07)

Separate calculations · [tangent.py](certificates/tangent.py)

<a id="item-5-13"></a>

### Item 5.13

[5.13](RESULTS.md#item-5-13) · **partial** · [Note p. 12](pdf/05.pdf#page=12) · [Volume p. 37](pdf/volume.pdf#page=37) · [TeX L410](notes/05.tex#L410)

Uniform power control, remote margins and the stationary limit are written steps.

[transverse-02](#transverse-02)

Separate calculations · [bounds.py](certificates/bounds.py)

<a id="item-5-14"></a>

### Item 5.14

[5.14](RESULTS.md#item-5-14) · **partial** · [Note p. 13](pdf/05.pdf#page=13) · [Volume p. 38](pdf/volume.pdf#page=38) · [TeX L454](notes/05.tex#L454)

Wall displacement, weak-coupling signs and selection require the graph estimates.

[transverse-01](#transverse-01)

Separate calculations · [bounds.py](certificates/bounds.py)

<a id="item-5-15"></a>

### Item 5.15

[5.15](RESULTS.md#item-5-15) · **uncovered** · [Note p. 15](pdf/05.pdf#page=15) · [Volume p. 40](pdf/volume.pdf#page=40) · [TeX L513](notes/05.tex#L513)

No checked theorem assigned to this item.

<a id="item-5-16"></a>

### Item 5.16

[5.16](RESULTS.md#item-5-16) · **partial** · [Note p. 16](pdf/05.pdf#page=16) · [Volume p. 41](pdf/volume.pdf#page=41) · [TeX L536](notes/05.tex#L536)

The observation identity does not imply physical rigidity or parity rates.

[transverse-03](#transverse-03)

<a id="item-5-17"></a>

### Item 5.17

[5.17](RESULTS.md#item-5-17) · **partial** · [Note p. 18](pdf/05.pdf#page=18) · [Volume p. 43](pdf/volume.pdf#page=43) · [TeX L624](notes/05.tex#L624)

Actual six-vertex realization and its limiting analysis are separate.

[transverse-03](#transverse-03)

<a id="item-5-18"></a>

### Item 5.18

[5.18](RESULTS.md#item-5-18) · **uncovered** · [Note p. 19](pdf/05.pdf#page=19) · [Volume p. 44](pdf/volume.pdf#page=44) · [TeX L652](notes/05.tex#L652)

No checked theorem assigned to this item.

<a id="item-5-19"></a>

### Item 5.19

[5.19](RESULTS.md#item-5-19) · **partial** · [Note p. 19](pdf/05.pdf#page=19) · [Volume p. 44](pdf/volume.pdf#page=44) · [TeX L659](notes/05.tex#L659)

The seven-cycle reduction needs the spectral expansions, outside gaps and physical scale estimates.

[transverse-04](#transverse-04)

<a id="item-5-20"></a>

### Item 5.20

[5.20](RESULTS.md#item-5-20) · **partial** · [Note p. 21](pdf/05.pdf#page=21) · [Volume p. 46](pdf/volume.pdf#page=46) · [TeX L721](notes/05.tex#L721)

Reference slopes do not give a tuned graph or a global interval.

[transverse-05](#transverse-05)

Separate calculations · [walljets.py](certificates/walljets.py)

<a id="item-5-21"></a>

### Item 5.21

[5.21](RESULTS.md#item-5-21) · **uncovered** · [Note p. 25](pdf/05.pdf#page=25) · [Volume p. 50](pdf/volume.pdf#page=50) · [TeX L825](notes/05.tex#L825)

No checked theorem assigned to this item.

<a id="item-5-22"></a>

### Item 5.22

[5.22](RESULTS.md#item-5-22) · **uncovered** · [Note p. 25](pdf/05.pdf#page=25) · [Volume p. 50](pdf/volume.pdf#page=50) · [TeX L836](notes/05.tex#L836)

No checked theorem assigned to this item.

<a id="item-5-23"></a>

### Item 5.23

[5.23](RESULTS.md#item-5-23) · **partial** · [Note p. 26](pdf/05.pdf#page=26) · [Volume p. 51](pdf/volume.pdf#page=51) · [TeX L851](notes/05.tex#L851)

Higher-order cancellation and physical selection do not follow from finite coefficients.

[transverse-05](#transverse-05)

## Note 6

[Parity rates on periodic matching strips](RESULTS.md#note-6) · [Top](#manuscript-and-formal-evidence)

<a id="item-6-1"></a>

### Item 6.1

[6.1](RESULTS.md#item-6-1) · **partial** · [Note p. 1](pdf/06.pdf#page=1) · [Volume p. 52](pdf/volume.pdf#page=52) · [TeX L12](notes/06.tex#L12)

The finite product identity leaves contraction and stationary comparison.

[stability-02](#stability-02)

<a id="item-6-2"></a>

### Item 6.2

[6.2](RESULTS.md#item-6-2) · **uncovered** · [Note p. 2](pdf/06.pdf#page=2) · [Volume p. 53](pdf/volume.pdf#page=53) · [TeX L41](notes/06.tex#L41)

No checked theorem assigned to this item.

<a id="item-6-3"></a>

### Item 6.3

[6.3](RESULTS.md#item-6-3) · **partial** · [Note p. 2](pdf/06.pdf#page=2) · [Volume p. 53](pdf/volume.pdf#page=53) · [TeX L69](notes/06.tex#L69)

Four graph tables and selected fast centres cover a subset of the seven constructions.

[stability-01](#stability-01) · [stability-02](#stability-02) · [stability-03](#stability-03)

Separate calculations · [strips.py](certificates/strips.py)

<a id="item-6-4"></a>

### Item 6.4

[6.4](RESULTS.md#item-6-4) · **partial** · [Note p. 4](pdf/06.pdf#page=4) · [Volume p. 55](pdf/volume.pdf#page=55) · [TeX L145](notes/06.tex#L145)

The bare contrast does not prove the physical score reduction, global selection or width asymptotics.

[rates-04](#rates-04) · [stability-04](#stability-04) · [stability-05](#stability-05)

<a id="item-6-5"></a>

### Item 6.5

[6.5](RESULTS.md#item-6-5) · **uncovered** · [Note p. 6](pdf/06.pdf#page=6) · [Volume p. 57](pdf/volume.pdf#page=57) · [TeX L220](notes/06.tex#L220)

No checked theorem assigned to this item.

<a id="item-6-6"></a>

### Item 6.6

[6.6](RESULTS.md#item-6-6) · **uncovered** · [Note p. 6](pdf/06.pdf#page=6) · [Volume p. 57](pdf/volume.pdf#page=57) · [TeX L231](notes/06.tex#L231)

No checked theorem assigned to this item.

<a id="item-6-7"></a>

### Item 6.7

[6.7](RESULTS.md#item-6-7) · **uncovered** · [Note p. 7](pdf/06.pdf#page=7) · [Volume p. 58](pdf/volume.pdf#page=58) · [TeX L252](notes/06.tex#L252)

No checked theorem assigned to this item.

<a id="item-6-8"></a>

### Item 6.8

[6.8](RESULTS.md#item-6-8) · **partial** · [Note p. 7](pdf/06.pdf#page=7) · [Volume p. 58](pdf/volume.pdf#page=58) · [TeX L259](notes/06.tex#L259)

Both failure and stability estimates must be established for the actual optimized predicates.

[stability-06](#stability-06)

<a id="item-6-9"></a>

### Item 6.9

[6.9](RESULTS.md#item-6-9) · **partial** · [Note p. 8](pdf/06.pdf#page=8) · [Volume p. 59](pdf/volume.pdf#page=59) · [TeX L304](notes/06.tex#L304)

The selector and ideal loss table leave connected realization, joint retuning and stationary competitors.

Selected theorem · [PHYS437.PrescribedRates.retained_cancellation](lean/rates/PrescribedRates.lean#L258)

[rates-01](#rates-01) · [rates-02](#rates-02) · [rates-03](#rates-03) · [rates-04](#rates-04) · [rates-05](#rates-05)

<a id="item-6-10"></a>

### Item 6.10

[6.10](RESULTS.md#item-6-10) · **uncovered** · [Note p. 13](pdf/06.pdf#page=13) · [Volume p. 64](pdf/volume.pdf#page=64) · [TeX L444](notes/06.tex#L444)

No checked theorem assigned to this item.

<a id="item-6-11"></a>

### Item 6.11

[6.11](RESULTS.md#item-6-11) · **partial** · [Note p. 13](pdf/06.pdf#page=13) · [Volume p. 64](pdf/volume.pdf#page=64) · [TeX L455](notes/06.tex#L455)

Only particular cancellations are checked. The strengthened realization remains open.

[rates-05](#rates-05) · [rates-06](#rates-06)

<a id="item-6-12"></a>

### Item 6.12

[6.12](RESULTS.md#item-6-12) · **partial** · [Note p. 14](pdf/06.pdf#page=14) · [Volume p. 65](pdf/volume.pdf#page=65) · [TeX L473](notes/06.tex#L473)

The contact formula leaves simultaneous physical tuning.

[rates-06](#rates-06)

<a id="item-6-13"></a>

### Item 6.13

[6.13](RESULTS.md#item-6-13) · **uncovered** · [Note p. 14](pdf/06.pdf#page=14) · [Volume p. 65](pdf/volume.pdf#page=65) · [TeX L495](notes/06.tex#L495)

No checked theorem assigned to this item.

<a id="item-6-14"></a>

### Item 6.14

[6.14](RESULTS.md#item-6-14) · **conditional** · [Note p. 15](pdf/06.pdf#page=15) · [Volume p. 66](pdf/volume.pdf#page=66) · [TeX L535](notes/06.tex#L535)

Supply regularity and support from the actual strip.

[obstructions-02](#obstructions-02)

<a id="item-6-15"></a>

### Item 6.15

[6.15](RESULTS.md#item-6-15) · **uncovered** · [Note p. 16](pdf/06.pdf#page=16) · [Volume p. 67](pdf/volume.pdf#page=67) · [TeX L546](notes/06.tex#L546)

No checked theorem assigned to this item.

<a id="item-6-16"></a>

### Item 6.16

[6.16](RESULTS.md#item-6-16) · **partial** · [Note p. 16](pdf/06.pdf#page=16) · [Volume p. 67](pdf/volume.pdf#page=67) · [TeX L553](notes/06.tex#L553)

P1 implies L only with the three component inputs. General L and unrestricted P1 through P3 remain open.

[obstructions-01](#obstructions-01) · [obstructions-02](#obstructions-02)

<a id="item-6-17"></a>

### Item 6.17

[6.17](RESULTS.md#item-6-17) · **uncovered** · [Note p. 17](pdf/06.pdf#page=17) · [Volume p. 68](pdf/volume.pdf#page=68) · [TeX L564](notes/06.tex#L564)

No checked theorem assigned to this item.

<a id="item-6-18"></a>

### Item 6.18

[6.18](RESULTS.md#item-6-18) · **partial** · [Note p. 17](pdf/06.pdf#page=17) · [Volume p. 68](pdf/volume.pdf#page=68) · [TeX L584](notes/06.tex#L584)

Derive the direct rows and justify projection for shared components.

[obstructions-03](#obstructions-03) · [obstructions-04](#obstructions-04)

<a id="item-6-19"></a>

### Item 6.19

[6.19](RESULTS.md#item-6-19) · **uncovered** · [Note p. 19](pdf/06.pdf#page=19) · [Volume p. 70](pdf/volume.pdf#page=70) · [TeX L665](notes/06.tex#L665)

No checked theorem assigned to this item.

<a id="item-6-20"></a>

### Item 6.20

[6.20](RESULTS.md#item-6-20) · **uncovered** · [Note p. 20](pdf/06.pdf#page=20) · [Volume p. 71](pdf/volume.pdf#page=71) · [TeX L679](notes/06.tex#L679)

No checked theorem assigned to this item.

<a id="item-6-21"></a>

### Item 6.21

[6.21](RESULTS.md#item-6-21) · **partial** · [Note p. 20](pdf/06.pdf#page=20) · [Volume p. 71](pdf/volume.pdf#page=71) · [TeX L690](notes/06.tex#L690)

The finite exchange identity leaves the conditional limit.

[obstructions-05](#obstructions-05)

<a id="item-6-22"></a>

### Item 6.22

[6.22](RESULTS.md#item-6-22) · **partial** · [Note p. 20](pdf/06.pdf#page=20) · [Volume p. 71](pdf/volume.pdf#page=71) · [TeX L702](notes/06.tex#L702)

The fibre identity leaves analytic elimination and physical sign pairing.

[obstructions-04](#obstructions-04)

<a id="item-6-23"></a>

### Item 6.23

[6.23](RESULTS.md#item-6-23) · **partial** · [Note p. 21](pdf/06.pdf#page=21) · [Volume p. 72](pdf/volume.pdf#page=72) · [TeX L728](notes/06.tex#L728)

The overlap and slope assumptions remain to be obtained from the transfer.

[obstructions-04](#obstructions-04)

<a id="item-6-24"></a>

### Item 6.24

[6.24](RESULTS.md#item-6-24) · **partial** · [Note p. 22](pdf/06.pdf#page=22) · [Volume p. 73](pdf/volume.pdf#page=73) · [TeX L745](notes/06.tex#L745)

Nonzero coefficients and generic rank must be supplied.

[obstructions-05](#obstructions-05)

<a id="item-6-25"></a>

### Item 6.25

[6.25](RESULTS.md#item-6-25) · **partial** · [Note p. 23](pdf/06.pdf#page=23) · [Volume p. 74](pdf/volume.pdf#page=74) · [TeX L775](notes/06.tex#L775)

Good reduction and the nonvanishing denominators still require verification.

[obstructions-06](#obstructions-06)

<a id="item-6-26"></a>

### Item 6.26

[6.26](RESULTS.md#item-6-26) · **uncovered** · [Note p. 23](pdf/06.pdf#page=23) · [Volume p. 74](pdf/volume.pdf#page=74) · [TeX L789](notes/06.tex#L789)

No checked theorem assigned to this item.

<a id="item-6-27"></a>

### Item 6.27

[6.27](RESULTS.md#item-6-27) · **uncovered** · [Note p. 24](pdf/06.pdf#page=24) · [Volume p. 75](pdf/volume.pdf#page=75) · [TeX L818](notes/06.tex#L818)

No checked theorem assigned to this item.

<a id="item-6-28"></a>

### Item 6.28

[6.28](RESULTS.md#item-6-28) · **partial** · [Note p. 25](pdf/06.pdf#page=25) · [Volume p. 76](pdf/volume.pdf#page=76) · [TeX L846](notes/06.tex#L846)

The one-slot computation does not establish the general rank conditions.

[obstructions-07](#obstructions-07)

<a id="item-6-29"></a>

### Item 6.29

[6.29](RESULTS.md#item-6-29) · **partial** · [Note p. 25](pdf/06.pdf#page=25) · [Volume p. 76](pdf/volume.pdf#page=76) · [TeX L866](notes/06.tex#L866)

The fixed-level cancellation excludes neither moving-level terms nor failed reduction.

[obstructions-06](#obstructions-06) · [obstructions-08](#obstructions-08)

<a id="item-6-30"></a>

### Item 6.30

[6.30](RESULTS.md#item-6-30) · **partial** · [Note p. 26](pdf/06.pdf#page=26) · [Volume p. 77](pdf/volume.pdf#page=77) · [TeX L870](notes/06.tex#L870)

General eigenline regularity and repeated-parameter summation remain.

[obstructions-07](#obstructions-07)

<a id="item-6-31"></a>

### Item 6.31

[6.31](RESULTS.md#item-6-31) · **uncovered** · [Note p. 26](pdf/06.pdf#page=26) · [Volume p. 77](pdf/volume.pdf#page=77) · [TeX L894](notes/06.tex#L894)

No checked theorem assigned to this item.

<a id="item-6-32"></a>

### Item 6.32

[6.32](RESULTS.md#item-6-32) · **uncovered** · [Note p. 28](pdf/06.pdf#page=28) · [Volume p. 79](pdf/volume.pdf#page=79) · [TeX L947](notes/06.tex#L947)

No checked theorem assigned to this item.

<a id="item-6-33"></a>

### Item 6.33

[6.33](RESULTS.md#item-6-33) · **uncovered** · [Note p. 29](pdf/06.pdf#page=29) · [Volume p. 80](pdf/volume.pdf#page=80) · [TeX L968](notes/06.tex#L968)

No checked theorem assigned to this item.

## Note 7

[When do crowders favour a two-ended bridge?](RESULTS.md#note-7) · [Top](#manuscript-and-formal-evidence)

<a id="item-7-1"></a>

### Item 7.1

[7.1](RESULTS.md#item-7-1) · **partial** · [Note p. 1](pdf/07.pdf#page=1) · [Volume p. 81](pdf/volume.pdf#page=81) · [TeX L8](notes/07.tex#L8)

The window and volume identities use cosine coordinates. The physical reduction is written.

[contact-03](#contact-03) · [threshold-01](#threshold-01) · [threshold-03](#threshold-03) · [threshold-04](#threshold-04) · [threshold-12](#threshold-12) · [threshold-13](#threshold-13)

<a id="item-7-2"></a>

### Item 7.2

[7.2](RESULTS.md#item-7-2) · **partial** · [Note p. 1](pdf/07.pdf#page=1) · [Volume p. 81](pdf/volume.pdf#page=81) · [TeX L39](notes/07.tex#L39)

The sector algebra assumes the prescribed weights. Derive the geometric inputs separately.

[contact-01](#contact-01)

<a id="item-7-3"></a>

### Item 7.3

[7.3](RESULTS.md#item-7-3) · **partial** · [Note p. 2](pdf/07.pdf#page=2) · [Volume p. 82](pdf/volume.pdf#page=82) · [TeX L52](notes/07.tex#L52)

The sign threshold leaves curve shape and physical parameter estimates.

[contact-01](#contact-01) · [contact-03](#contact-03)

<a id="item-7-4"></a>

### Item 7.4

[7.4](RESULTS.md#item-7-4) · **uncovered** · [Note p. 2](pdf/07.pdf#page=2) · [Volume p. 82](pdf/volume.pdf#page=82) · [TeX L65](notes/07.tex#L65)

No checked theorem assigned to this item.

<a id="item-7-5"></a>

### Item 7.5

[7.5](RESULTS.md#item-7-5) · **uncovered** · [Note p. 2](pdf/07.pdf#page=2) · [Volume p. 82](pdf/volume.pdf#page=82) · [TeX L84](notes/07.tex#L84)

No checked theorem assigned to this item.

<a id="item-7-6"></a>

### Item 7.6

[7.6](RESULTS.md#item-7-6) · **partial** · [Note p. 3](pdf/07.pdf#page=3) · [Volume p. 83](pdf/volume.pdf#page=83) · [TeX L107](notes/07.tex#L107)

The exact threshold below one, sharp infimum and minimizing sequences are outside the checked estimates.

[threshold-02](#threshold-02) · [threshold-03](#threshold-03) · [threshold-04](#threshold-04) · [threshold-05](#threshold-05) · [threshold-06](#threshold-06) · [threshold-07](#threshold-07) · [threshold-08](#threshold-08) · [threshold-09](#threshold-09) · [threshold-10](#threshold-10) · [threshold-11](#threshold-11) · [threshold-12](#threshold-12) · [threshold-13](#threshold-13) · [threshold-14](#threshold-14) · [threshold-15](#threshold-15) · [threshold-16](#threshold-16) · [threshold-17](#threshold-17)

<a id="item-7-7"></a>

### Item 7.7

[7.7](RESULTS.md#item-7-7) · **partial** · [Note p. 4](pdf/07.pdf#page=4) · [Volume p. 84](pdf/volume.pdf#page=84) · [TeX L141](notes/07.tex#L141)

Endpoint approximation does not characterize minimizing sequences or prove the large-size limit.

[threshold-09](#threshold-09) · [threshold-15](#threshold-15) · [threshold-16](#threshold-16)

<a id="item-7-8"></a>

### Item 7.8

[7.8](RESULTS.md#item-7-8) · **conditional** · [Note p. 4](pdf/07.pdf#page=4) · [Volume p. 84](pdf/volume.pdf#page=84) · [TeX L151](notes/07.tex#L151)

Contact H2 assumes the reference volume boxes.

[contact-02](#contact-02)

Separate calculations · [bridge_check.py](certificates/bridge_check.py)

<a id="item-7-9"></a>

### Item 7.9

[7.9](RESULTS.md#item-7-9) · **partial** · [Note p. 4](pdf/07.pdf#page=4) · [Volume p. 84](pdf/volume.pdf#page=84) · [TeX L167](notes/07.tex#L167)

The rare-closure limit assumes contact H1 and numerical coefficient intervals assume H3.

[contact-04](#contact-04) · [contact-05](#contact-05) · [contact-06](#contact-06)

<a id="item-7-10"></a>

### Item 7.10

[7.10](RESULTS.md#item-7-10) · **partial** · [Note p. 5](pdf/07.pdf#page=5) · [Volume p. 85](pdf/volume.pdf#page=85) · [TeX L181](notes/07.tex#L181)

Physical inverse branches and the actual asymptotic coefficients require analysis.

[contact-07](#contact-07)

<a id="item-7-11"></a>

### Item 7.11

[7.11](RESULTS.md#item-7-11) · **conditional** · [Note p. 5](pdf/07.pdf#page=5) · [Volume p. 85](pdf/volume.pdf#page=85) · [TeX L200](notes/07.tex#L200)

Contact H4 assumes coefficient enclosures.

[contact-08](#contact-08)

Separate calculations · [length_check.py](certificates/length_check.py)

<a id="item-7-12"></a>

### Item 7.12

[7.12](RESULTS.md#item-7-12) · **uncovered** · [Note p. 5](pdf/07.pdf#page=5) · [Volume p. 85](pdf/volume.pdf#page=85) · [TeX L207](notes/07.tex#L207)

No checked theorem assigned to this item.

<a id="item-7-13"></a>

### Item 7.13

[7.13](RESULTS.md#item-7-13) · **uncovered** · [Note p. 6](pdf/07.pdf#page=6) · [Volume p. 86](pdf/volume.pdf#page=86) · [TeX L231](notes/07.tex#L231)

No checked theorem assigned to this item.

<a id="item-7-14"></a>

### Item 7.14

[7.14](RESULTS.md#item-7-14) · **uncovered** · [Note p. 6](pdf/07.pdf#page=6) · [Volume p. 86](pdf/volume.pdf#page=86) · [TeX L255](notes/07.tex#L255)

No checked theorem assigned to this item.

<a id="item-7-15"></a>

### Item 7.15

[7.15](RESULTS.md#item-7-15) · **uncovered** · [Note p. 7](pdf/07.pdf#page=7) · [Volume p. 87](pdf/volume.pdf#page=87) · [TeX L270](notes/07.tex#L270)

No checked theorem assigned to this item.

Separate calculations · [spacing_check.py](certificates/spacing_check.py)

<a id="item-7-16"></a>

### Item 7.16

[7.16](RESULTS.md#item-7-16) · **uncovered** · [Note p. 8](pdf/07.pdf#page=8) · [Volume p. 88](pdf/volume.pdf#page=88) · [TeX L295](notes/07.tex#L295)

No checked theorem assigned to this item.

<a id="item-7-17"></a>

### Item 7.17

[7.17](RESULTS.md#item-7-17) · **uncovered** · [Note p. 8](pdf/07.pdf#page=8) · [Volume p. 88](pdf/volume.pdf#page=88) · [TeX L328](notes/07.tex#L328)

No checked theorem assigned to this item.

Separate calculations · [chemical_check.py](certificates/chemical_check.py)

<a id="item-7-18"></a>

### Item 7.18

[7.18](RESULTS.md#item-7-18) · **uncovered** · [Note p. 9](pdf/07.pdf#page=9) · [Volume p. 89](pdf/volume.pdf#page=89) · [TeX L346](notes/07.tex#L346)

No checked theorem assigned to this item.

Separate calculations · [bounds.py](certificates/bounds.py)

<a id="item-7-19"></a>

### Item 7.19

[7.19](RESULTS.md#item-7-19) · **conditional** · [Note p. 10](pdf/07.pdf#page=10) · [Volume p. 90](pdf/volume.pdf#page=90) · [TeX L380](notes/07.tex#L380)

Contact H5 needs the geometric moments for the prescribed geometry.

[contact-09](#contact-09)

<a id="item-7-20"></a>

### Item 7.20

[7.20](RESULTS.md#item-7-20) · **conditional** · [Note p. 10](pdf/07.pdf#page=10) · [Volume p. 90](pdf/volume.pdf#page=90) · [TeX L400](notes/07.tex#L400)

Endpoint percentages require independent enclosures.

[contact-09](#contact-09)

Separate calculations · [length_check.py](certificates/length_check.py) · [bridge_check.py](certificates/bridge_check.py) · [fine.py](certificates/fine.py)

## Note 8

[Linkage, correlated bridges and finite pools](RESULTS.md#note-8) · [Top](#manuscript-and-formal-evidence)

<a id="item-8-1"></a>

### Item 8.1

[8.1](RESULTS.md#item-8-1) · **partial** · [Note p. 1](pdf/08.pdf#page=1) · [Volume p. 92](pdf/volume.pdf#page=92) · [TeX L8](notes/08.tex#L8)

Finite differentiation is checked. Continuous laws require domination and exchange of limits.

[ensemble-01](#ensemble-01) · [ensemble-02](#ensemble-02) · [ensemble-13](#ensemble-13)

<a id="item-8-2"></a>

### Item 8.2

[8.2](RESULTS.md#item-8-2) · **partial** · [Note p. 1](pdf/08.pdf#page=1) · [Volume p. 92](pdf/volume.pdf#page=92) · [TeX L23](notes/08.tex#L23)

The finite identities leave the continuous transparent model.

[ensemble-03](#ensemble-03)

<a id="item-8-3"></a>

### Item 8.3

[8.3](RESULTS.md#item-8-3) · **partial** · [Note p. 2](pdf/08.pdf#page=2) · [Volume p. 93](pdf/volume.pdf#page=93) · [TeX L39](notes/08.tex#L39)

The polynomial reduction assumes the sector coefficients.

[ensemble-04](#ensemble-04) · [ensemble-13](#ensemble-13)

<a id="item-8-4"></a>

### Item 8.4

[8.4](RESULTS.md#item-8-4) · **partial** · [Note p. 2](pdf/08.pdf#page=2) · [Volume p. 93](pdf/volume.pdf#page=93) · [TeX L50](notes/08.tex#L50)

Supply continuous physical factorization and the sector construction.

[pools-01](#pools-01)

<a id="item-8-5"></a>

### Item 8.5

[8.5](RESULTS.md#item-8-5) · **uncovered** · [Note p. 2](pdf/08.pdf#page=2) · [Volume p. 93](pdf/volume.pdf#page=93) · [TeX L65](notes/08.tex#L65)

No checked theorem assigned to this item.

[ensemble-13](#ensemble-13)

<a id="item-8-6"></a>

### Item 8.6

[8.6](RESULTS.md#item-8-6) · **partial** · [Note p. 2](pdf/08.pdf#page=2) · [Volume p. 93](pdf/volume.pdf#page=93) · [TeX L69](notes/08.tex#L69)

The continuous insertion measure and tail bounds remain.

[ensemble-05](#ensemble-05) · [ensemble-06](#ensemble-06) · [ensemble-14](#ensemble-14)

<a id="item-8-7"></a>

### Item 8.7

[8.7](RESULTS.md#item-8-7) · **partial** · [Note p. 3](pdf/08.pdf#page=3) · [Volume p. 94](pdf/volume.pdf#page=94) · [TeX L102](notes/08.tex#L102)

The Gaussian integrals must supply the leading limits and the four uniform log errors.

[pools-01](#pools-01) · [pools-03](#pools-03) · [pools-04](#pools-04) · [pools-05](#pools-05)

<a id="item-8-8"></a>

### Item 8.8

[8.8](RESULTS.md#item-8-8) · **partial** · [Note p. 4](pdf/08.pdf#page=4) · [Volume p. 95](pdf/volume.pdf#page=95) · [TeX L129](notes/08.tex#L129)

The determinant recurrence needs the tridiagonal matrix reduction.

[pools-02](#pools-02)

<a id="item-8-9"></a>

### Item 8.9

[8.9](RESULTS.md#item-8-9) · **conditional** · [Note p. 4](pdf/08.pdf#page=4) · [Volume p. 95](pdf/volume.pdf#page=95) · [TeX L140](notes/08.tex#L140)

Derive strict coefficient order and the uniform asymptotics from the integrals.

[pools-06](#pools-06)

<a id="item-8-10"></a>

### Item 8.10

[8.10](RESULTS.md#item-8-10) · **partial** · [Note p. 4](pdf/08.pdf#page=4) · [Volume p. 95](pdf/volume.pdf#page=95) · [TeX L153](notes/08.tex#L153)

Extend the finite support argument to the continuous measures and verify the kernel order.

[ensemble-10](#ensemble-10) · [ensemble-16](#ensemble-16)

<a id="item-8-11"></a>

### Item 8.11

[8.11](RESULTS.md#item-8-11) · **partial** · [Note p. 4](pdf/08.pdf#page=4) · [Volume p. 95](pdf/volume.pdf#page=95) · [TeX L165](notes/08.tex#L165)

Rank loss alone does not determine singular asymptotics.

[pools-04](#pools-04)

<a id="item-8-12"></a>

### Item 8.12

[8.12](RESULTS.md#item-8-12) · **uncovered** · [Note p. 5](pdf/08.pdf#page=5) · [Volume p. 96](pdf/volume.pdf#page=96) · [TeX L172](notes/08.tex#L172)

No checked theorem assigned to this item.

<a id="item-8-13"></a>

### Item 8.13

[8.13](RESULTS.md#item-8-13) · **partial** · [Note p. 5](pdf/08.pdf#page=5) · [Volume p. 96](pdf/volume.pdf#page=96) · [TeX L181](notes/08.tex#L181)

Check that the common-pool assumptions hold for the intended model.

[pools-07](#pools-07) · [pools-08](#pools-08)

<a id="item-8-14"></a>

### Item 8.14

[8.14](RESULTS.md#item-8-14) · **conditional** · [Note p. 5](pdf/08.pdf#page=5) · [Volume p. 96](pdf/volume.pdf#page=96) · [TeX L192](notes/08.tex#L192)

Pools H1 requires physical clamp enclosures.

[pools-09](#pools-09)

<a id="item-8-15"></a>

### Item 8.15

[8.15](RESULTS.md#item-8-15) · **partial** · [Note p. 5](pdf/08.pdf#page=5) · [Volume p. 96](pdf/volume.pdf#page=96) · [TeX L203](notes/08.tex#L203)

Stocks one and two do not cover all capacities or calibration limits.

[pools-10](#pools-10)

<a id="item-8-16"></a>

### Item 8.16

[8.16](RESULTS.md#item-8-16) · **uncovered** · [Note p. 6](pdf/08.pdf#page=6) · [Volume p. 97](pdf/volume.pdf#page=97) · [TeX L227](notes/08.tex#L227)

No checked theorem assigned to this item.

<a id="item-8-17"></a>

### Item 8.17

[8.17](RESULTS.md#item-8-17) · **uncovered** · [Note p. 6](pdf/08.pdf#page=6) · [Volume p. 97](pdf/volume.pdf#page=97) · [TeX L243](notes/08.tex#L243)

No checked theorem assigned to this item.

Separate calculations · [bounds.py](certificates/bounds.py)

<a id="item-8-18"></a>

### Item 8.18

[8.18](RESULTS.md#item-8-18) · **partial** · [Note p. 7](pdf/08.pdf#page=7) · [Volume p. 98](pdf/volume.pdf#page=98) · [TeX L269](notes/08.tex#L269)

The 5/6 and 6/5 sector identities are checked. Full count-law matching requires the coefficient comparison.

[pools-08](#pools-08)

<a id="item-8-19"></a>

### Item 8.19

[8.19](RESULTS.md#item-8-19) · **partial** · [Note p. 7](pdf/08.pdf#page=7) · [Volume p. 98](pdf/volume.pdf#page=98) · [TeX L275](notes/08.tex#L275)

The cap law and physical pose inequalities in ensemble H1 are additional inputs.

[ensemble-07](#ensemble-07) · [ensemble-08](#ensemble-08) · [ensemble-09](#ensemble-09) · [ensemble-15](#ensemble-15)

<a id="item-8-20"></a>

### Item 8.20

[8.20](RESULTS.md#item-8-20) · **partial** · [Note p. 8](pdf/08.pdf#page=8) · [Volume p. 99](pdf/volume.pdf#page=99) · [TeX L294](notes/08.tex#L294)

Actual conditional moments and all-activity bounds need integration.

[pools-10](#pools-10) · [pools-11](#pools-11)

<a id="item-8-21"></a>

### Item 8.21

[8.21](RESULTS.md#item-8-21) · **uncovered** · [Note p. 8](pdf/08.pdf#page=8) · [Volume p. 99](pdf/volume.pdf#page=99) · [TeX L316](notes/08.tex#L316)

No checked theorem assigned to this item.

Separate calculations · [gaussian_check.py](certificates/gaussian_check.py)

## Note 9

[Three sites and the limits of product weights](RESULTS.md#note-9) · [Top](#manuscript-and-formal-evidence)

<a id="item-9-1"></a>

### Item 9.1

[9.1](RESULTS.md#item-9-1) · **partial** · [Note p. 1](pdf/09.pdf#page=1) · [Volume p. 101](pdf/volume.pdf#page=101) · [TeX L23](notes/09.tex#L23)

Physical geometry and the mask integral reduction remain on paper.

[reversal-07](#reversal-07) · [reversal-12](#reversal-12)

<a id="item-9-2"></a>

### Item 9.2

[9.2](RESULTS.md#item-9-2) · **partial** · [Note p. 2](pdf/09.pdf#page=2) · [Volume p. 102](pdf/volume.pdf#page=102) · [TeX L42](notes/09.tex#L42)

Separate boxes for 60 and 90 degrees. Actual membership and the extra mask controls are outside the proof.

[reversal-07](#reversal-07) · [reversal-08](#reversal-08) · [reversal-09](#reversal-09) · [reversal-12](#reversal-12) · [reversal-13](#reversal-13) · [reversal-16](#reversal-16) · [reversal-17](#reversal-17)

Separate calculations · [pose_boxes.py](pose_boxes.py)

<a id="item-9-3"></a>

### Item 9.3

[9.3](RESULTS.md#item-9-3) · **partial** · [Note p. 3](pdf/09.pdf#page=3) · [Volume p. 103](pdf/volume.pdf#page=103) · [TeX L86](notes/09.tex#L86)

Check the statistical hypotheses of the product representation.

[reversal-10](#reversal-10)

<a id="item-9-4"></a>

### Item 9.4

[9.4](RESULTS.md#item-9-4) · **uncovered** · [Note p. 3](pdf/09.pdf#page=3) · [Volume p. 103](pdf/volume.pdf#page=103) · [TeX L97](notes/09.tex#L97)

No checked theorem assigned to this item.

<a id="item-9-5"></a>

### Item 9.5

[9.5](RESULTS.md#item-9-5) · **partial** · [Note p. 4](pdf/09.pdf#page=4) · [Volume p. 104](pdf/volume.pdf#page=104) · [TeX L102](notes/09.tex#L102)

The physical void expansion, uniform integration and finite-loading consequences are separate.

[ensemble-11](#ensemble-11) · [ensemble-12](#ensemble-12) · [ensemble-16](#ensemble-16)

## Note 10

[Connected bodies, shielding and fixed-count clustering](RESULTS.md#note-10) · [Top](#manuscript-and-formal-evidence)

<a id="item-10-1"></a>

### Item 10.1

[10.1](RESULTS.md#item-10-1) · **partial** · [Note p. 1](pdf/10.pdf#page=1) · [Volume p. 105](pdf/volume.pdf#page=105) · [TeX L4](notes/10.tex#L4)

The positive-volume tapered equality construction remains.

[geometry-01](#geometry-01) · [geometry-02](#geometry-02) · [geometry-03](#geometry-03) · [geometry-04](#geometry-04)

<a id="item-10-2"></a>

### Item 10.2

[10.2](RESULTS.md#item-10-2) · **uncovered** · [Note p. 1](pdf/10.pdf#page=1) · [Volume p. 105](pdf/volume.pdf#page=105) · [TeX L31](notes/10.tex#L31)

No checked theorem assigned to this item.

<a id="item-10-3"></a>

### Item 10.3

[10.3](RESULTS.md#item-10-3) · **partial** · [Note p. 2](pdf/10.pdf#page=2) · [Volume p. 106](pdf/volume.pdf#page=106) · [TeX L46](notes/10.tex#L46)

The tetrahedral maximum and its uniqueness remain.

[geometry-02](#geometry-02) · [geometry-05](#geometry-05)

<a id="item-10-4"></a>

### Item 10.4

[10.4](RESULTS.md#item-10-4) · **partial** · [Note p. 2](pdf/10.pdf#page=2) · [Volume p. 106](pdf/volume.pdf#page=106) · [TeX L56](notes/10.tex#L56)

The tetrahedral integral and lower threshold endpoint remain.

[geometry-06](#geometry-06)

Separate calculations · [geometry_check.py](geometry_check.py)

<a id="item-10-5"></a>

### Item 10.5

[10.5](RESULTS.md#item-10-5) · **partial** · [Note p. 3](pdf/10.pdf#page=3) · [Volume p. 107](pdf/volume.pdf#page=107) · [TeX L86](notes/10.tex#L86)

The physical kernel and H1 values are external to the finite enumeration.

[clusters-08](#clusters-08) · [clusters-09](#clusters-09)

Separate calculations · [geometry_check.py](geometry_check.py)

<a id="item-10-6"></a>

### Item 10.6

[10.6](RESULTS.md#item-10-6) · **partial** · [Note p. 4](pdf/10.pdf#page=4) · [Volume p. 108](pdf/volume.pdf#page=108) · [TeX L103](notes/10.tex#L103)

Geometric integrals, continuity and endpoint boxes require separate estimates.

[clusters-01](#clusters-01) · [clusters-02](#clusters-02) · [clusters-03](#clusters-03)

<a id="item-10-7"></a>

### Item 10.7

[10.7](RESULTS.md#item-10-7) · **partial** · [Note p. 4](pdf/10.pdf#page=4) · [Volume p. 108](pdf/volume.pdf#page=108) · [TeX L122](notes/10.tex#L122)

Actual pose moments have to be supplied.

[clusters-05](#clusters-05)

<a id="item-10-8"></a>

### Item 10.8

[10.8](RESULTS.md#item-10-8) · **partial** · [Note p. 4](pdf/10.pdf#page=4) · [Volume p. 108](pdf/volume.pdf#page=108) · [TeX L135](notes/10.tex#L135)

The angular mass and sector integrals require geometric justification.

[clusters-07](#clusters-07)

## Note 11

[Capture scales and numerical comparisons](RESULTS.md#note-11) · [Top](#manuscript-and-formal-evidence)

<a id="item-11-1"></a>

### Item 11.1

[11.1](RESULTS.md#item-11-1) · **uncovered** · [Note p. 1](pdf/11.pdf#page=1) · [Volume p. 110](pdf/volume.pdf#page=110) · [TeX L4](notes/11.tex#L4)

No checked theorem assigned to this item.

<a id="item-11-2"></a>

### Item 11.2

[11.2](RESULTS.md#item-11-2) · **uncovered** · [Note p. 1](pdf/11.pdf#page=1) · [Volume p. 110](pdf/volume.pdf#page=110) · [TeX L32](notes/11.tex#L32)

No checked theorem assigned to this item.

<a id="item-11-3"></a>

### Item 11.3

[11.3](RESULTS.md#item-11-3) · **uncovered** · [Note p. 2](pdf/11.pdf#page=2) · [Volume p. 111](pdf/volume.pdf#page=111) · [TeX L39](notes/11.tex#L39)

No checked theorem assigned to this item.

Separate calculations · [comparisons.py](comparisons.py)

<a id="item-11-4"></a>

### Item 11.4

[11.4](RESULTS.md#item-11-4) · **partial** · [Note p. 2](pdf/11.pdf#page=2) · [Volume p. 111](pdf/volume.pdf#page=111) · [TeX L53](notes/11.tex#L53)

The empirical coefficient intervals are inputs. No systematic error guarantee.

[clusters-05](#clusters-05) · [clusters-06](#clusters-06) · [clusters-07](#clusters-07)

Separate calculations · [comparisons.py](comparisons.py)

<a id="item-11-5"></a>

### Item 11.5

[11.5](RESULTS.md#item-11-5) · **partial** · [Note p. 2](pdf/11.pdf#page=2) · [Volume p. 111](pdf/volume.pdf#page=111) · [TeX L77](notes/11.tex#L77)

Arithmetic on rounded values cannot certify the underlying register model.

[clusters-04](#clusters-04)

Separate calculations · [comparisons.py](comparisons.py)

<a id="item-11-6"></a>

### Item 11.6

[11.6](RESULTS.md#item-11-6) · **uncovered** · [Note p. 3](pdf/11.pdf#page=3) · [Volume p. 112](pdf/volume.pdf#page=112) · [TeX L92](notes/11.tex#L92)

No checked theorem assigned to this item.

Separate calculations · [comparisons.py](comparisons.py)

## Note 12

[Tests on the full set of input laws](RESULTS.md#note-12) · [Top](#manuscript-and-formal-evidence)

<a id="item-12-1"></a>

### Item 12.1

[12.1](RESULTS.md#item-12-1) · **uncovered** · [Note p. 1](pdf/12.pdf#page=1) · [Volume p. 113](pdf/volume.pdf#page=113) · [TeX L14](notes/12.tex#L14)

No checked theorem assigned to this item.

<a id="item-12-2"></a>

### Item 12.2

[12.2](RESULTS.md#item-12-2) · **uncovered** · [Note p. 2](pdf/12.pdf#page=2) · [Volume p. 114](pdf/volume.pdf#page=114) · [TeX L43](notes/12.tex#L43)

No checked theorem assigned to this item.

<a id="item-12-3"></a>

### Item 12.3

[12.3](RESULTS.md#item-12-3) · **uncovered** · [Note p. 2](pdf/12.pdf#page=2) · [Volume p. 114](pdf/volume.pdf#page=114) · [TeX L58](notes/12.tex#L58)

No checked theorem assigned to this item.

<a id="item-12-4"></a>

### Item 12.4

[12.4](RESULTS.md#item-12-4) · **uncovered** · [Note p. 3](pdf/12.pdf#page=3) · [Volume p. 115](pdf/volume.pdf#page=115) · [TeX L71](notes/12.tex#L71)

No checked theorem assigned to this item.

<a id="item-12-5"></a>

### Item 12.5

[12.5](RESULTS.md#item-12-5) · **uncovered** · [Note p. 3](pdf/12.pdf#page=3) · [Volume p. 115](pdf/volume.pdf#page=115) · [TeX L80](notes/12.tex#L80)

No checked theorem assigned to this item.

<a id="item-12-6"></a>

### Item 12.6

[12.6](RESULTS.md#item-12-6) · **uncovered** · [Note p. 4](pdf/12.pdf#page=4) · [Volume p. 116](pdf/volume.pdf#page=116) · [TeX L96](notes/12.tex#L96)

No checked theorem assigned to this item.

<a id="item-12-7"></a>

### Item 12.7

[12.7](RESULTS.md#item-12-7) · **uncovered** · [Note p. 5](pdf/12.pdf#page=5) · [Volume p. 117](pdf/volume.pdf#page=117) · [TeX L109](notes/12.tex#L109)

No checked theorem assigned to this item.

<a id="item-12-8"></a>

### Item 12.8

[12.8](RESULTS.md#item-12-8) · **uncovered** · [Note p. 5](pdf/12.pdf#page=5) · [Volume p. 117](pdf/volume.pdf#page=117) · [TeX L120](notes/12.tex#L120)

No checked theorem assigned to this item.

<a id="item-12-9"></a>

### Item 12.9

[12.9](RESULTS.md#item-12-9) · **uncovered** · [Note p. 7](pdf/12.pdf#page=7) · [Volume p. 119](pdf/volume.pdf#page=119) · [TeX L166](notes/12.tex#L166)

No checked theorem assigned to this item.

<a id="item-12-10"></a>

### Item 12.10

[12.10](RESULTS.md#item-12-10) · **uncovered** · [Note p. 7](pdf/12.pdf#page=7) · [Volume p. 119](pdf/volume.pdf#page=119) · [TeX L177](notes/12.tex#L177)

No checked theorem assigned to this item.

<a id="item-12-11"></a>

### Item 12.11

[12.11](RESULTS.md#item-12-11) · **uncovered** · [Note p. 9](pdf/12.pdf#page=9) · [Volume p. 121](pdf/volume.pdf#page=121) · [TeX L224](notes/12.tex#L224)

No checked theorem assigned to this item.

<a id="item-12-12"></a>

### Item 12.12

[12.12](RESULTS.md#item-12-12) · **uncovered** · [Note p. 11](pdf/12.pdf#page=11) · [Volume p. 123](pdf/volume.pdf#page=123) · [TeX L289](notes/12.tex#L289)

No checked theorem assigned to this item.

<a id="item-12-13"></a>

### Item 12.13

[12.13](RESULTS.md#item-12-13) · **uncovered** · [Note p. 11](pdf/12.pdf#page=11) · [Volume p. 123](pdf/volume.pdf#page=123) · [TeX L300](notes/12.tex#L300)

No checked theorem assigned to this item.

<a id="item-12-14"></a>

### Item 12.14

[12.14](RESULTS.md#item-12-14) · **uncovered** · [Note p. 12](pdf/12.pdf#page=12) · [Volume p. 124](pdf/volume.pdf#page=124) · [TeX L307](notes/12.tex#L307)

No checked theorem assigned to this item.

## Note 13

[Matrix tests for optimal matching inputs](RESULTS.md#note-13) · [Top](#manuscript-and-formal-evidence)

<a id="item-13-1"></a>

### Item 13.1

[13.1](RESULTS.md#item-13-1) · **uncovered** · [Note p. 1](pdf/13.pdf#page=1) · [Volume p. 125](pdf/volume.pdf#page=125) · [TeX L15](notes/13.tex#L15)

No checked theorem assigned to this item.

<a id="item-13-2"></a>

### Item 13.2

[13.2](RESULTS.md#item-13-2) · **uncovered** · [Note p. 2](pdf/13.pdf#page=2) · [Volume p. 126](pdf/volume.pdf#page=126) · [TeX L35](notes/13.tex#L35)

No checked theorem assigned to this item.

<a id="item-13-3"></a>

### Item 13.3

[13.3](RESULTS.md#item-13-3) · **uncovered** · [Note p. 2](pdf/13.pdf#page=2) · [Volume p. 126](pdf/volume.pdf#page=126) · [TeX L56](notes/13.tex#L56)

No checked theorem assigned to this item.

<a id="item-13-4"></a>

### Item 13.4

[13.4](RESULTS.md#item-13-4) · **uncovered** · [Note p. 3](pdf/13.pdf#page=3) · [Volume p. 127](pdf/volume.pdf#page=127) · [TeX L84](notes/13.tex#L84)

No checked theorem assigned to this item.

<a id="item-13-5"></a>

### Item 13.5

[13.5](RESULTS.md#item-13-5) · **uncovered** · [Note p. 4](pdf/13.pdf#page=4) · [Volume p. 128](pdf/volume.pdf#page=128) · [TeX L110](notes/13.tex#L110)

No checked theorem assigned to this item.

<a id="item-13-6"></a>

### Item 13.6

[13.6](RESULTS.md#item-13-6) · **uncovered** · [Note p. 4](pdf/13.pdf#page=4) · [Volume p. 128](pdf/volume.pdf#page=128) · [TeX L127](notes/13.tex#L127)

No checked theorem assigned to this item.

<a id="item-13-7"></a>

### Item 13.7

[13.7](RESULTS.md#item-13-7) · **uncovered** · [Note p. 5](pdf/13.pdf#page=5) · [Volume p. 129](pdf/volume.pdf#page=129) · [TeX L152](notes/13.tex#L152)

No checked theorem assigned to this item.

<a id="item-13-8"></a>

### Item 13.8

[13.8](RESULTS.md#item-13-8) · **uncovered** · [Note p. 5](pdf/13.pdf#page=5) · [Volume p. 129](pdf/volume.pdf#page=129) · [TeX L178](notes/13.tex#L178)

No checked theorem assigned to this item.

<a id="item-13-9"></a>

### Item 13.9

[13.9](RESULTS.md#item-13-9) · **uncovered** · [Note p. 6](pdf/13.pdf#page=6) · [Volume p. 130](pdf/volume.pdf#page=130) · [TeX L193](notes/13.tex#L193)

No checked theorem assigned to this item.

<a id="item-13-10"></a>

### Item 13.10

[13.10](RESULTS.md#item-13-10) · **uncovered** · [Note p. 6](pdf/13.pdf#page=6) · [Volume p. 130](pdf/volume.pdf#page=130) · [TeX L212](notes/13.tex#L212)

No checked theorem assigned to this item.

## Note 14

[Perfect matchings and oscillatory wall losses](RESULTS.md#note-14) · [Top](#manuscript-and-formal-evidence)

<a id="item-14-1"></a>

### Item 14.1

[14.1](RESULTS.md#item-14-1) · **uncovered** · [Note p. 1](pdf/14.pdf#page=1) · [Volume p. 132](pdf/volume.pdf#page=132) · [TeX L9](notes/14.tex#L9)

No checked theorem assigned to this item.

<a id="item-14-2"></a>

### Item 14.2

[14.2](RESULTS.md#item-14-2) · **uncovered** · [Note p. 2](pdf/14.pdf#page=2) · [Volume p. 133](pdf/volume.pdf#page=133) · [TeX L24](notes/14.tex#L24)

No checked theorem assigned to this item.

<a id="item-14-3"></a>

### Item 14.3

[14.3](RESULTS.md#item-14-3) · **uncovered** · [Note p. 2](pdf/14.pdf#page=2) · [Volume p. 133](pdf/volume.pdf#page=133) · [TeX L49](notes/14.tex#L49)

No checked theorem assigned to this item.

<a id="item-14-4"></a>

### Item 14.4

[14.4](RESULTS.md#item-14-4) · **uncovered** · [Note p. 3](pdf/14.pdf#page=3) · [Volume p. 134](pdf/volume.pdf#page=134) · [TeX L71](notes/14.tex#L71)

No checked theorem assigned to this item.

<a id="item-14-5"></a>

### Item 14.5

[14.5](RESULTS.md#item-14-5) · **uncovered** · [Note p. 4](pdf/14.pdf#page=4) · [Volume p. 135](pdf/volume.pdf#page=135) · [TeX L82](notes/14.tex#L82)

No checked theorem assigned to this item.

<a id="item-14-6"></a>

### Item 14.6

[14.6](RESULTS.md#item-14-6) · **uncovered** · [Note p. 4](pdf/14.pdf#page=4) · [Volume p. 135](pdf/volume.pdf#page=135) · [TeX L110](notes/14.tex#L110)

No checked theorem assigned to this item.

<a id="item-14-7"></a>

### Item 14.7

[14.7](RESULTS.md#item-14-7) · **uncovered** · [Note p. 5](pdf/14.pdf#page=5) · [Volume p. 136](pdf/volume.pdf#page=136) · [TeX L117](notes/14.tex#L117)

No checked theorem assigned to this item.

<a id="item-14-8"></a>

### Item 14.8

[14.8](RESULTS.md#item-14-8) · **uncovered** · [Note p. 5](pdf/14.pdf#page=5) · [Volume p. 136](pdf/volume.pdf#page=136) · [TeX L126](notes/14.tex#L126)

No checked theorem assigned to this item.

<a id="item-14-9"></a>

### Item 14.9

[14.9](RESULTS.md#item-14-9) · **uncovered** · [Note p. 5](pdf/14.pdf#page=5) · [Volume p. 136](pdf/volume.pdf#page=136) · [TeX L139](notes/14.tex#L139)

No checked theorem assigned to this item.

## Note 15

[Signed responses at a single change of phase](RESULTS.md#note-15) · [Top](#manuscript-and-formal-evidence)

<a id="item-15-1"></a>

### Item 15.1

[15.1](RESULTS.md#item-15-1) · **uncovered** · [Note p. 1](pdf/15.pdf#page=1) · [Volume p. 138](pdf/volume.pdf#page=138) · [TeX L6](notes/15.tex#L6)

No checked theorem assigned to this item.

<a id="item-15-2"></a>

### Item 15.2

[15.2](RESULTS.md#item-15-2) · **uncovered** · [Note p. 1](pdf/15.pdf#page=1) · [Volume p. 138](pdf/volume.pdf#page=138) · [TeX L36](notes/15.tex#L36)

No checked theorem assigned to this item.

<a id="item-15-3"></a>

### Item 15.3

[15.3](RESULTS.md#item-15-3) · **uncovered** · [Note p. 2](pdf/15.pdf#page=2) · [Volume p. 139](pdf/volume.pdf#page=139) · [TeX L74](notes/15.tex#L74)

No checked theorem assigned to this item.

<a id="item-15-4"></a>

### Item 15.4

[15.4](RESULTS.md#item-15-4) · **uncovered** · [Note p. 3](pdf/15.pdf#page=3) · [Volume p. 140](pdf/volume.pdf#page=140) · [TeX L91](notes/15.tex#L91)

No checked theorem assigned to this item.

<a id="item-15-5"></a>

### Item 15.5

[15.5](RESULTS.md#item-15-5) · **uncovered** · [Note p. 4](pdf/15.pdf#page=4) · [Volume p. 141](pdf/volume.pdf#page=141) · [TeX L111](notes/15.tex#L111)

No checked theorem assigned to this item.

<a id="item-15-6"></a>

### Item 15.6

[15.6](RESULTS.md#item-15-6) · **uncovered** · [Note p. 5](pdf/15.pdf#page=5) · [Volume p. 142](pdf/volume.pdf#page=142) · [TeX L123](notes/15.tex#L123)

No checked theorem assigned to this item.

<a id="item-15-7"></a>

### Item 15.7

[15.7](RESULTS.md#item-15-7) · **uncovered** · [Note p. 5](pdf/15.pdf#page=5) · [Volume p. 142](pdf/volume.pdf#page=142) · [TeX L142](notes/15.tex#L142)

No checked theorem assigned to this item.

<a id="item-15-8"></a>

### Item 15.8

[15.8](RESULTS.md#item-15-8) · **uncovered** · [Note p. 6](pdf/15.pdf#page=6) · [Volume p. 143](pdf/volume.pdf#page=143) · [TeX L153](notes/15.tex#L153)

No checked theorem assigned to this item.

## Claims

### counts-01

counts · L1 · CHECKED · sublemma

Trace interchange for every binary word, including the empty word.

[1.1](#item-1-1)

- [MatchingEdgeResponse.word_induction](lean/counts/MatchingEdgeResponse/WordInduction.lean#L8) · theorem
- [MatchingEdgeResponse.trace_word_swap](lean/counts/MatchingEdgeResponse/TraceWord.lean#L61) · theorem
- [MatchingEdgeResponse.trace_cells_swap](lean/counts/MatchingEdgeResponse/TraceWord.lean#L94) · theorem

### counts-02

counts · L1 · CHECKED · sublemma

Cell interchange preserves all coefficients and the normalized size law.

[1.1](#item-1-1)

Inputs · [counts-01](#counts-01)

- [MatchingEdgeResponse.Graph.constant_one](lean/counts/MatchingEdgeResponse/Basic.lean#L78) · theorem
- [MatchingEdgeResponse.Graph.law_eq_iff](lean/counts/MatchingEdgeResponse/Basic.lean#L87) · theorem
- [MatchingEdgeResponse.cycle_connected](lean/counts/MatchingEdgeResponse/Cycle.lean#L41) · theorem
- [MatchingEdgeResponse.cycle_matching](lean/counts/MatchingEdgeResponse/Cycle.lean#L63) · theorem
- [MatchingEdgeResponse.trace_range](lean/counts/MatchingEdgeResponse/Expansion.lean#L59) · theorem
- [MatchingEdgeResponse.cycle_transfer](lean/counts/MatchingEdgeResponse/Cycle.lean#L94) · theorem
- [MatchingEdgeResponse.cycle_cells_swap](lean/counts/MatchingEdgeResponse/Cycle.lean#L138) · theorem
- [MatchingEdgeResponse.cycle_law_swap](lean/counts/MatchingEdgeResponse/Cycle.lean#L145) · theorem

### counts-03

counts · L1 · CHECKED · exact

The 20-edge witness is admissible, with discrepancy 934/3763.

[1.2](#item-1-2)

Exact for the finite witness and its gap. See counts-10 for the separate risk claim.

Inputs · [counts-02](#counts-02)

- [MatchingEdgeResponse.Certificate.coefficients_correct](lean/counts/MatchingEdgeResponse/Certificate.lean#L84) · theorem
- [MatchingEdgeResponse.Example.exact_polynomials](lean/counts/MatchingEdgeResponse/Exact.lean#L17) · theorem
- [MatchingEdgeResponse.Example.exact_sums](lean/counts/MatchingEdgeResponse/Exact.lean#L28) · theorem
- [MatchingEdgeResponse.Example.exact_means](lean/counts/MatchingEdgeResponse/Exact.lean#L36) · theorem
- [MatchingEdgeResponse.Example.exact_marginals](lean/counts/MatchingEdgeResponse/Exact.lean#L60) · theorem
- [MatchingEdgeResponse.Example.exact_gap](lean/counts/MatchingEdgeResponse/Exact.lean#L72) · theorem
- [MatchingEdgeResponse.Example.asymmetric](lean/counts/MatchingEdgeResponse/Witness.lean#L22) · theorem
- [MatchingEdgeResponse.Example.gain_multiset](lean/counts/MatchingEdgeResponse/Witness.lean#L69) · theorem
- [MatchingEdgeResponse.Example.admissible](lean/counts/MatchingEdgeResponse/Witness.lean#L89) · theorem
- [MatchingEdgeResponse.Example.witness](lean/counts/MatchingEdgeResponse/Witness.lean#L118) · theorem

### counts-04

counts · L4 · REPRODUCED · external check

Subset enumeration gives totals 15127 and 4876848 and minimum mismatch four.

[1.2](#item-1-2)

External calculation only. No additional Lean theorem.

No Lean declaration assigned.

### counts-05

counts · L1 · CHECKED · exact

Every admissible marked edge has absolute gap strictly below J.

[1.3](#item-1-3) · [1.4](#item-1-4)

Exact for 1.4. The auxiliary slope comparisons in 1.3 have a narrower formal scope.

- [MatchingEdgeResponse.Graph.Admissible](lean/counts/MatchingEdgeResponse/Admissible.lean#L33) · structure
- [MatchingEdgeResponse.Graph.Budget](lean/counts/MatchingEdgeResponse/Admissible.lean#L18) · def
- [MatchingEdgeResponse.Graph.Gains](lean/counts/MatchingEdgeResponse/Admissible.lean#L22) · def
- [MatchingEdgeResponse.J](lean/counts/MatchingEdgeResponse/Params.lean#L11) · def
- [MatchingEdgeResponse.Graph.mass_eq](lean/counts/MatchingEdgeResponse/Deletion.lean#L42) · theorem
- [MatchingEdgeResponse.Graph.split_vertex](lean/counts/MatchingEdgeResponse/Deletion.lean#L103) · theorem
- [MatchingEdgeResponse.Graph.ratio_eq](lean/counts/MatchingEdgeResponse/Deletion.lean#L140) · theorem
- [MatchingEdgeResponse.Graph.edge_formula](lean/counts/MatchingEdgeResponse/Deletion.lean#L158) · theorem
- [MatchingEdgeResponse.Params.exists_of](lean/counts/MatchingEdgeResponse/Params.lean#L39) · theorem
- [MatchingEdgeResponse.Params.J_eq](lean/counts/MatchingEdgeResponse/Params.lean#L53) · theorem
- [MatchingEdgeResponse.Params.cavity_scalar](lean/counts/MatchingEdgeResponse/Params.lean#L67) · theorem
- [MatchingEdgeResponse.Graph.star_budget](lean/counts/MatchingEdgeResponse/Cavity.lean#L70) · theorem
- [MatchingEdgeResponse.Graph.ratio_bounds](lean/counts/MatchingEdgeResponse/Cavity.lean#L81) · theorem
- [MatchingEdgeResponse.rescale](lean/counts/MatchingEdgeResponse/Arms.lean#L9) · theorem
- [MatchingEdgeResponse.quadratic_nonneg](lean/counts/MatchingEdgeResponse/Quadratic.lean#L45) · theorem
- [MatchingEdgeResponse.normalized_bound](lean/counts/MatchingEdgeResponse/Quadratic.lean#L80) · theorem
- [MatchingEdgeResponse.scalar_bound](lean/counts/MatchingEdgeResponse/Arms.lean#L32) · theorem
- [MatchingEdgeResponse.Graph.Admissible.neighbor](lean/counts/MatchingEdgeResponse/UpperBound.lean#L12) · theorem
- [MatchingEdgeResponse.Graph.Admissible.weight_cap](lean/counts/MatchingEdgeResponse/UpperBound.lean#L38) · theorem
- [MatchingEdgeResponse.Graph.gains_strict](lean/counts/MatchingEdgeResponse/UpperBound.lean#L45) · theorem
- [MatchingEdgeResponse.Graph.edge_directional](lean/counts/MatchingEdgeResponse/UpperBound.lean#L51) · theorem
- [MatchingEdgeResponse.Graph.strict_edge_bound](lean/counts/MatchingEdgeResponse/UpperBound.lean#L66) · theorem

### counts-06

counts · L1 · CHECKED · sublemma

The four-run family meets the finite conditions once the signs hold.

[1.5](#item-1-5)

Marked and density convergence at fixed positive levels are inputs. Exclusion of equality is unconditional.

Inputs · [counts-02](#counts-02)

- [MatchingEdgeResponse.Family.domains](lean/counts/MatchingEdgeResponse/Family.lean#L9) · def
- [MatchingEdgeResponse.Family.treatment](lean/counts/MatchingEdgeResponse/Family.lean#L17) · def
- [MatchingEdgeResponse.Family.family_poly](lean/counts/MatchingEdgeResponse/Family.lean#L89) · theorem
- [MatchingEdgeResponse.Family.family_gainList](lean/counts/MatchingEdgeResponse/Family.lean#L118) · theorem
- [MatchingEdgeResponse.Family.family_levels](lean/counts/MatchingEdgeResponse/Family.lean#L130) · theorem
- [MatchingEdgeResponse.Family.family_budget](lean/counts/MatchingEdgeResponse/Family.lean#L147) · theorem
- [MatchingEdgeResponse.Family.target_level](lean/counts/MatchingEdgeResponse/Family.lean#L154) · theorem
- [MatchingEdgeResponse.Family.nonempty_strict](lean/counts/MatchingEdgeResponse/Family.lean#L161) · theorem
- [MatchingEdgeResponse.Family.family_asymmetric](lean/counts/MatchingEdgeResponse/Walls.lean#L57) · theorem
- [MatchingEdgeResponse.Family.admissible_of_signs](lean/counts/MatchingEdgeResponse/Walls.lean#L118) · theorem

### counts-07

counts · L3 · WRITTEN · no formal coverage

H1 assumes convergence of the edge at 10N for fixed positive levels.

[1.5](#item-1-5)

A predicate definition supplies no proof of the input.

- [MatchingEdgeResponse.Family.marginal](lean/counts/MatchingEdgeResponse/Walls.lean#L110) · def
- [MatchingEdgeResponse.Family.edgeLimit](lean/counts/MatchingEdgeResponse/Margins.lean#L12) · def
- [MatchingEdgeResponse.Family.MarkedConvergence](lean/counts/MatchingEdgeResponse/Sharpness.lean#L28) · def

### counts-08

counts · L3 · WRITTEN · no formal coverage

H2 assumes convergence of the mean divided by 20N at the same levels.

[1.5](#item-1-5)

A predicate definition supplies no proof of the input.

- [MatchingEdgeResponse.Family.density](lean/counts/MatchingEdgeResponse/Walls.lean#L114) · def
- [MatchingEdgeResponse.Family.meanLimit](lean/counts/MatchingEdgeResponse/Margins.lean#L13) · def
- [MatchingEdgeResponse.Family.DensityConvergence](lean/counts/MatchingEdgeResponse/Sharpness.lean#L33) · def

### counts-09

counts · L2 · IMPLICATION_CHECKED · conditional implication

H1 and H2 give one simultaneous witness per tolerance and supremum J.

[1.5](#item-1-5)

Marked and density convergence at fixed positive levels are inputs. Exclusion of equality is unconditional.

Inputs · [counts-07](#counts-07), [counts-08](#counts-08), [counts-06](#counts-06), [counts-12](#counts-12), [counts-05](#counts-05), [counts-11](#counts-11)

- [MatchingEdgeResponse.Family.eventually_admissible](lean/counts/MatchingEdgeResponse/Sharpness.lean#L37) · theorem
- [MatchingEdgeResponse.approximate](lean/counts/MatchingEdgeResponse/Sharpness.lean#L62) · theorem
- [MatchingEdgeResponse.sharpness](lean/counts/MatchingEdgeResponse/Sharpness.lean#L70) · theorem

### counts-10

counts · L1 · CHECKED · sublemma

Minimax absolute risk for the indistinguishable pair is 467/3763.

[1.2](#item-1-2)

The common probability space and integrability are explicit. Constructing the independent count sample process and identifying its law are outside this formal statement.

Inputs · [counts-03](#counts-03)

- [PHYS437.PartnerVariation.histogram_lower_bound](lean/counts/PartnerVariation/Histogram.lean#L29) · theorem
- [PHYS437.PartnerVariation.histogram_minimax](lean/counts/PartnerVariation/Histogram.lean#L86) · theorem
- [MatchingEdgeResponse.Example.same_observation](lean/counts/MatchingEdgeResponse/Information.lean#L12) · theorem
- [MatchingEdgeResponse.Example.absolute_gap](lean/counts/MatchingEdgeResponse/Information.lean#L15) · theorem
- [MatchingEdgeResponse.Example.deterministic_risk](lean/counts/MatchingEdgeResponse/Information.lean#L19) · theorem
- [MatchingEdgeResponse.Example.cycle_minimax](lean/counts/MatchingEdgeResponse/Information.lean#L25) · theorem

### reversal-01

reversal · L1 · CHECKED · sublemma

Finite sector signs and the deletion formula for odds.

[2.1](#item-2-1) · [2.3](#item-2-3)

This row alone supplies a finite calculation. The full joint criterion is in reversal-05 and the range in reversal-06.

- [PHYS437.BridgeReversal.matchingSpec](lean/reversal/BridgeReversal/Graph.lean#L45) · theorem
- [PHYS437.BridgeReversal.matchingUnique](lean/reversal/BridgeReversal/Graph.lean#L63) · theorem
- [PHYS437.BridgeReversal.emptyOnce](lean/reversal/BridgeReversal/Law.lean#L58) · theorem
- [PHYS437.BridgeReversal.graphObservables](lean/reversal/BridgeReversal/Law.lean#L72) · theorem
- [PHYS437.BridgeReversal.aggregateSpec](lean/reversal/BridgeReversal/Law.lean#L23) · theorem
- [PHYS437.BridgeReversal.observables](lean/reversal/BridgeReversal/Observable.lean#L27) · theorem
- [PHYS437.BridgeReversal.partitionDeletion](lean/reversal/BridgeReversal/Graph.lean#L101) · theorem
- [PHYS437.BridgeReversal.markedDeletion](lean/reversal/BridgeReversal/Graph.lean#L106) · theorem
- [PHYS437.BridgeReversal.oddsMultiplier](lean/reversal/BridgeReversal/Algebra.lean#L61) · theorem

### reversal-02

reversal · L1 · CHECKED · special case

A path can gain nonempty probability while its mean decreases.

[2.1](#item-2-1) · [2.5](#item-2-5)

This row alone supplies a finite calculation. The full joint criterion is in reversal-05 and the range in reversal-06.

- [PHYS437.BridgeReversal.lineSimple](lean/reversal/BridgeReversal/Exact.lean#L12) · theorem
- [PHYS437.BridgeReversal.lineStates](lean/reversal/BridgeReversal/Exact.lean#L16) · theorem
- [PHYS437.BridgeReversal.meanCounterexample](lean/reversal/BridgeReversal/Exact.lean#L19) · theorem
- [PHYS437.BridgeReversal.jointReversal](lean/reversal/BridgeReversal/Exact.lean#L26) · theorem

### reversal-03

reversal · L1 · CHECKED · sublemma

Uniform amplification without a count cap, path criterion and odds bounds.

[2.4](#item-2-4)

Count caps and molecule caps require their own argument.

- [PHYS437.BridgeReversal.centerLoss](lean/reversal/BridgeReversal/Algebra.lean#L97) · theorem
- [PHYS437.BridgeReversal.thinBounds](lean/reversal/BridgeReversal/Growth.lean#L28) · theorem
- [PHYS437.BridgeReversal.uniformBounds](lean/reversal/BridgeReversal/Uniform.lean#L36) · theorem
- [PHYS437.BridgeReversal.noPathIncrease](lean/reversal/BridgeReversal/Uniform.lean#L82) · theorem
- [PHYS437.BridgeReversal.positiveExtension](lean/reversal/BridgeReversal/Extension.lean#L49) · theorem
- [PHYS437.BridgeReversal.middleIffPath](lean/reversal/BridgeReversal/Structure.lean#L26) · theorem
- [PHYS437.BridgeReversal.structuralReversal](lean/reversal/BridgeReversal/Structure.lean#L51) · theorem
- [PHYS437.BridgeReversal.realReversal](lean/reversal/BridgeReversal/Instance.lean#L6) · theorem
- [PHYS437.BridgeReversal.chordedExample](lean/reversal/BridgeReversal/Instance.lean#L24) · theorem

### reversal-04

reversal · L1 · CHECKED · sublemma

Alternating components give a positive weighted average and endpoint bounds.

[2.3](#item-2-3)

- [PHYS437.BridgeReversal.poolSpec](lean/reversal/BridgeReversal/Pairs.lean#L46) · theorem
- [PHYS437.BridgeReversal.pairPool](lean/reversal/BridgeReversal/Pairs.lean#L16) · def
- [PHYS437.BridgeReversal.component](lean/reversal/BridgeReversal/Swap.lean#L6) · def
- [PHYS437.BridgeReversal.exchangeTwice](lean/reversal/BridgeReversal/Swap.lean#L36) · theorem
- [PHYS437.BridgeReversal.exchangeMember](lean/reversal/BridgeReversal/Swap.lean#L65) · theorem
- [PHYS437.BridgeReversal.coefficientPos](lean/reversal/BridgeReversal/Average.lean#L41) · theorem
- [PHYS437.BridgeReversal.averageIdentity](lean/reversal/BridgeReversal/Average.lean#L53) · theorem
- [PHYS437.BridgeReversal.throughChain](lean/reversal/BridgeReversal/Candidate.lean#L29) · theorem
- [PHYS437.BridgeReversal.valuesImage](lean/reversal/BridgeReversal/Range.lean#L23) · theorem
- [PHYS437.BridgeReversal.alternatingPath](lean/reversal/BridgeReversal/Alternating.lean#L15) · def
- [PHYS437.BridgeReversal.alternatingCycle](lean/reversal/BridgeReversal/Alternating.lean#L19) · def
- [PHYS437.BridgeReversal.pathOrCycle](lean/reversal/BridgeReversal/Alternating.lean#L71) · theorem
- [PHYS437.BridgeReversal.alternatingBounds](lean/reversal/BridgeReversal/Range.lean#L46) · theorem

### reversal-05

reversal · L1 · CHECKED · exact

For gains above one, a favorable chain gives all three strict signs together.

[2.5](#item-2-5)

Inputs · [reversal-04](#reversal-04)

- [PHYS437.BridgeReversal.favorable](lean/reversal/BridgeReversal/Minimal.lean#L5) · def
- [PHYS437.BridgeReversal.chainShape](lean/reversal/BridgeReversal/Minimal.lean#L43) · theorem
- [PHYS437.BridgeReversal.residualChain](lean/reversal/BridgeReversal/Residual.lean#L7) · theorem
- [PHYS437.BridgeReversal.joint](lean/reversal/BridgeReversal/Joint.lean#L6) · def
- [PHYS437.BridgeReversal.twoColorJoint](lean/reversal/BridgeReversal/Odd.lean#L36) · theorem
- [PHYS437.BridgeReversal.threeSums](lean/reversal/BridgeReversal/Three.lean#L6) · theorem
- [PHYS437.BridgeReversal.accentScale](lean/reversal/BridgeReversal/Three.lean#L52) · theorem
- [PHYS437.BridgeReversal.evenJoint](lean/reversal/BridgeReversal/Even.lean#L5) · theorem
- [PHYS437.BridgeReversal.jointPush](lean/reversal/BridgeReversal/Joint.lean#L44) · theorem
- [PHYS437.BridgeReversal.favorableNonempty](lean/reversal/BridgeReversal/Joint.lean#L35) · theorem
- [PHYS437.BridgeReversal.jointFeasibility](lean/reversal/BridgeReversal/Feasibility.lean#L36) · theorem
- [PHYS437.BridgeReversal.favorableEquivalence](lean/reversal/BridgeReversal/Feasibility.lean#L54) · theorem

### reversal-06

reversal · L1 · CHECKED · exact

Prescribing the initial marginal preserves the entire attainable range.

[2.3](#item-2-3)

Inputs · [reversal-04](#reversal-04)

- [PHYS437.BridgeReversal.uniqueCover](lean/reversal/BridgeReversal/Cover.lean#L17) · theorem
- [PHYS437.BridgeReversal.scaleScore](lean/reversal/BridgeReversal/Focus.lean#L35) · theorem
- [PHYS437.BridgeReversal.scoreVanish](lean/reversal/BridgeReversal/Focus.lean#L60) · theorem
- [PHYS437.BridgeReversal.focusSeparation](lean/reversal/BridgeReversal/Concentrate.lean#L30) · theorem
- [PHYS437.BridgeReversal.between](lean/reversal/BridgeReversal/Retune.lean#L62) · theorem
- [PHYS437.BridgeReversal.retune](lean/reversal/BridgeReversal/Retune.lean#L26) · theorem
- [PHYS437.BridgeReversal.attainable](lean/reversal/BridgeReversal/Interval.lean#L5) · theorem
- [PHYS437.BridgeReversal.fixedMarginalRange](lean/reversal/BridgeReversal/Interval.lean#L33) · theorem

### reversal-07

reversal · L1 · CHECKED · sublemma

Finite enumeration and polynomial tests after clearing positive denominators.

[9.1](#item-9-1) · [9.2](#item-9-2)

Physical geometry and the mask integral reduction remain on paper. Separate boxes for 60 and 90 degrees. Actual membership and the extra mask controls are outside the proof.

- [PHYS437.PoseCompetition.enumerate](lean/reversal/PoseModel.lean#L74) · theorem
- [PHYS437.PoseCompetition.observe_eq](lean/reversal/PoseCompetition.lean#L12) · theorem
- [PHYS437.PoseCompetition.denom](lean/reversal/PoseModel.lean#L86) · theorem
- [PHYS437.PoseCompetition.share_det](lean/reversal/PoseModel.lean#L112) · theorem
- [PHYS437.PoseCompetition.delta](lean/reversal/PoseModel.lean#L117) · theorem
- [PHYS437.PoseCompetition.delta_one](lean/reversal/PoseModel.lean#L136) · theorem
- [PHYS437.PoseCompetition.crossings](lean/reversal/PoseRoots.lean#L17) · theorem
- [PHYS437.PoseCompetition.noCrossings](lean/reversal/PoseRoots.lean#L50) · theorem
- [PHYS437.PoseCompetition.scan](lean/reversal/PoseRoots.lean#L56) · theorem
- [PHYS437.PoseCompetition.threshold](lean/reversal/PoseRoots.lean#L68) · theorem

### reversal-08

reversal · L4 · UNVERIFIED · external check

H1 specifies eight input intervals at 60 degrees.

[9.2](#item-9-2)

A predicate definition supplies no proof of the input.

- [PHYS437.PoseCompetition.H1](lean/reversal/PoseBoxes.lean#L34) · def

### reversal-09

reversal · L2 · IMPLICATION_CHECKED · conditional implication

Reference signs and roots assuming the respective pose boxes.

[9.2](#item-9-2)

Separate boxes for 60 and 90 degrees. Actual membership and the extra mask controls are outside the proof.

Inputs · [reversal-16](#reversal-16), [reversal-17](#reversal-17)

- [PHYS437.PoseCompetition.H1](lean/reversal/PoseBoxes.lean#L34) · def
- [PHYS437.PoseCompetition.H2](lean/reversal/PoseBoxes.lean#L81) · def
- [PHYS437.PoseCompetition.table_witness](lean/reversal/PoseCompetition.lean#L31) · theorem
- [PHYS437.PoseCompetition.reference_sixty](lean/reversal/PoseResponse.lean#L32) · theorem
- [PHYS437.PoseCompetition.reference_ninety](lean/reversal/PoseResponse.lean#L66) · theorem
- [PHYS437.PoseCompetition.reversal_sixty](lean/reversal/PoseCompetition.lean#L16) · theorem
- [PHYS437.PoseCompetition.increase_ninety](lean/reversal/PoseCompetition.lean#L23) · theorem
- [PHYS437.PoseCompetition.critical_sixty](lean/reversal/PoseResponse.lean#L19) · theorem
- [PHYS437.PoseCompetition.critical_ninety](lean/reversal/PoseResponse.lean#L53) · theorem
- [PHYS437.PoseCompetition.simple_sixty](lean/reversal/PoseResponse.lean#L82) · theorem
- [PHYS437.PoseCompetition.scan_sixty](lean/reversal/PoseResponse.lean#L89) · theorem
- [PHYS437.PoseCompetition.scan_ninety](lean/reversal/PoseResponse.lean#L96) · theorem
- [PHYS437.PoseCompetition.growth_sixty](lean/reversal/PoseResponse.lean#L13) · theorem
- [PHYS437.PoseCompetition.growth_ninety](lean/reversal/PoseResponse.lean#L47) · theorem

### reversal-10

reversal · L1 · CHECKED · sublemma

Factorization on compatible sets and a two-error protection bound.

[9.3](#item-9-3)

Check the statistical hypotheses of the product representation.

- [PHYS437.PoseCompetition.factor_iff](lean/reversal/PoseResidual.lean#L8) · theorem
- [PHYS437.PoseCompetition.sector_bound](lean/reversal/PoseResidual.lean#L34) · theorem
- [PHYS437.PoseCompetition.protect](lean/reversal/PoseResidual.lean#L66) · theorem

### reversal-11

reversal · L1 · CHECKED · special case

A four-cycle beats every proper-subset lower bound in a mixed-gain example.

[2.3](#item-2-3)

Related example without an identical numbered statement.

- [PHYS437.BridgeReversal.squareSimple](lean/reversal/BridgeReversal/Square.lean#L18) · theorem
- [PHYS437.BridgeReversal.squareObstruction](lean/reversal/BridgeReversal/Square.lean#L20) · theorem

### reversal-12

reversal · L3 · WRITTEN · no formal coverage

Reduction of geometric pose integrals to the finite table.

[9.1](#item-9-1) · [9.2](#item-9-2)

Physical geometry and the mask integral reduction remain on paper. Separate boxes for 60 and 90 degrees. Actual membership and the extra mask controls are outside the proof.

No Lean declaration assigned.

### reversal-13

reversal · L4 · UNVERIFIED · external check

H2 specifies eight input intervals at 90 degrees.

[9.2](#item-9-2)

A predicate definition supplies no proof of the input.

- [PHYS437.PoseCompetition.H2](lean/reversal/PoseBoxes.lean#L81) · def

### reversal-14

reversal · L1 · CHECKED · sublemma

Singleton range and the existential and universal sign tests.

[2.3](#item-2-3)

Inputs · [reversal-06](#reversal-06)

- [PHYS437.BridgeReversal.allUnit](lean/reversal/BridgeReversal/Trail.lean#L5) · def
- [PHYS437.BridgeReversal.singletonCriterion](lean/reversal/BridgeReversal/Singleton.lean#L70) · theorem
- [PHYS437.BridgeReversal.responseConstant](lean/reversal/BridgeReversal/Constant.lean#L5) · theorem
- [PHYS437.BridgeReversal.signTable](lean/reversal/BridgeReversal/Quantifiers.lean#L5) · def
- [PHYS437.BridgeReversal.bothSigns](lean/reversal/BridgeReversal/Quantifiers.lean#L74) · theorem
- [PHYS437.BridgeReversal.classifiedSigns](lean/reversal/BridgeReversal/Quantifiers.lean#L86) · theorem

### reversal-15

reversal · L1 · CHECKED · special case

A path approaches the budget value with strict admissibility and mean gain.

[2.8](#item-2-8)

The path gives approach only. The general upper bound and nonattainment remain on paper.

- [PHYS437.BridgeReversal.within](lean/reversal/BridgeReversal/Budget.lean#L90) · def
- [PHYS437.BridgeReversal.strictTreatment](lean/reversal/BridgeReversal/Budget.lean#L93) · def
- [PHYS437.BridgeReversal.pathBudgetWitness](lean/reversal/BridgeReversal/Budget.lean#L103) · theorem

### reversal-16

reversal · L2 · IMPLICATION_CHECKED · conditional implication

H1 implies two positive simple crossings and a unique critical multiplier.

[9.2](#item-9-2)

Separate boxes for 60 and 90 degrees. Actual membership and the extra mask controls are outside the proof.

Inputs · [reversal-12](#reversal-12), [reversal-08](#reversal-08), [reversal-07](#reversal-07)

- [PHYS437.PoseCompetition.H1](lean/reversal/PoseBoxes.lean#L34) · def
- [PHYS437.PoseCompetition.bounds_sixty](lean/reversal/PoseBoxes.lean#L59) · theorem
- [PHYS437.PoseCompetition.reference_sixty](lean/reversal/PoseResponse.lean#L32) · theorem
- [PHYS437.PoseCompetition.reversal_sixty](lean/reversal/PoseCompetition.lean#L16) · theorem
- [PHYS437.PoseCompetition.simple_sixty](lean/reversal/PoseResponse.lean#L82) · theorem
- [PHYS437.PoseCompetition.scan_sixty](lean/reversal/PoseResponse.lean#L89) · theorem
- [PHYS437.PoseCompetition.growth_sixty](lean/reversal/PoseResponse.lean#L13) · theorem
- [PHYS437.PoseCompetition.critical_sixty](lean/reversal/PoseResponse.lean#L19) · theorem

### reversal-17

reversal · L2 · IMPLICATION_CHECKED · conditional implication

H2 implies no positive crossing and a unique critical multiplier.

[9.2](#item-9-2)

Separate boxes for 60 and 90 degrees. Actual membership and the extra mask controls are outside the proof.

Inputs · [reversal-12](#reversal-12), [reversal-13](#reversal-13), [reversal-07](#reversal-07)

- [PHYS437.PoseCompetition.H2](lean/reversal/PoseBoxes.lean#L81) · def
- [PHYS437.PoseCompetition.bounds_ninety](lean/reversal/PoseBoxes.lean#L106) · theorem
- [PHYS437.PoseCompetition.reference_ninety](lean/reversal/PoseResponse.lean#L66) · theorem
- [PHYS437.PoseCompetition.increase_ninety](lean/reversal/PoseCompetition.lean#L23) · theorem
- [PHYS437.PoseCompetition.scan_ninety](lean/reversal/PoseResponse.lean#L96) · theorem
- [PHYS437.PoseCompetition.growth_ninety](lean/reversal/PoseResponse.lean#L47) · theorem
- [PHYS437.PoseCompetition.critical_ninety](lean/reversal/PoseResponse.lean#L53) · theorem

### counts-11

counts · L1 · CHECKED · sublemma

The strict inequality excludes attainment of J.

[1.4](#item-1-4) · [1.5](#item-1-5)

Nonattainment is unconditional. Approach needs both limits.

Inputs · [counts-05](#counts-05)

- [MatchingEdgeResponse.attainable](lean/counts/MatchingEdgeResponse/Sharpness.lean#L12) · def
- [MatchingEdgeResponse.attainable_lt](lean/counts/MatchingEdgeResponse/Sharpness.lean#L17) · theorem
- [MatchingEdgeResponse.nonattainment](lean/counts/MatchingEdgeResponse/Sharpness.lean#L21) · theorem

### counts-12

counts · L1 · CHECKED · sublemma

Strict limiting margins permit a one-sided choice of level.

[1.5](#item-1-5)

Marked and density convergence at fixed positive levels are inputs. Exclusion of equality is unconditional.

- [MatchingEdgeResponse.Family.radius](lean/counts/MatchingEdgeResponse/Margins.lean#L11) · def
- [MatchingEdgeResponse.Family.radius_pos](lean/counts/MatchingEdgeResponse/Margins.lean#L15) · theorem
- [MatchingEdgeResponse.Family.strict_limits](lean/counts/MatchingEdgeResponse/Margins.lean#L24) · theorem
- [MatchingEdgeResponse.Family.gap_limit](lean/counts/MatchingEdgeResponse/Margins.lean#L57) · theorem
- [MatchingEdgeResponse.Family.edge_cont](lean/counts/MatchingEdgeResponse/Margins.lean#L68) · theorem
- [MatchingEdgeResponse.Family.choose_level](lean/counts/MatchingEdgeResponse/Margins.lean#L82) · theorem

### ensemble-01

ensemble · L1 · CHECKED · special case

Finite log partition derivatives, mixed covariance and reservoir change.

[8.1](#item-8-1)

Finite differentiation is checked. Continuous laws require domination and exchange of limits.

- [PHYS437.EnsembleIdentities.partition_deriv](lean/ensemble/EnsembleIdentities.lean#L22) · theorem
- [PHYS437.EnsembleIdentities.avg_deriv](lean/ensemble/EnsembleIdentities.lean#L26) · theorem
- [PHYS437.EnsembleIdentities.weight_pos](lean/ensemble/EnsembleIdentities.lean#L50) · theorem
- [PHYS437.EnsembleIdentities.supply_score](lean/ensemble/EnsembleIdentities.lean#L56) · theorem
- [PHYS437.EnsembleIdentities.volume_score](lean/ensemble/EnsembleIdentities.lean#L62) · theorem
- [PHYS437.EnsembleIdentities.logPartition_hasDerivAt](lean/ensemble/EnsembleIdentities.lean#L68) · theorem
- [PHYS437.EnsembleIdentities.logVolume_hasDerivAt](lean/ensemble/EnsembleIdentities.lean#L72) · theorem
- [PHYS437.EnsembleIdentities.maxwell](lean/ensemble/EnsembleIdentities.lean#L76) · theorem
- [PHYS437.EnsembleIdentities.reservoir_shift](lean/ensemble/EnsembleIdentities.lean#L702) · theorem
- [PHYS437.EnsembleIdentities.finite_local_opposite](lean/ensemble/EnsembleIdentities.lean#L272) · theorem

### ensemble-02

ensemble · L1 · CHECKED · special case

Finite supply reweighting and integration of the score along a path.

[8.1](#item-8-1)

Finite differentiation is checked. Continuous laws require domination and exchange of limits.

- [PHYS437.EnsembleIdentities.law_normalized](lean/ensemble/EnsembleIdentities.lean#L90) · theorem
- [PHYS437.EnsembleIdentities.pgf_ratio](lean/ensemble/EnsembleIdentities.lean#L100) · theorem
- [PHYS437.EnsembleIdentities.log_interaction](lean/ensemble/EnsembleIdentities.lean#L113) · theorem
- [PHYS437.EnsembleIdentities.odds_pos](lean/ensemble/EnsembleIdentities.lean#L121) · theorem
- [PHYS437.EnsembleIdentities.supply_deriv](lean/ensemble/EnsembleIdentities.lean#L124) · theorem
- [PHYS437.EnsembleIdentities.supply_pgf](lean/ensemble/EnsembleIdentities.lean#L133) · theorem
- [PHYS437.EnsembleIdentities.path_deriv](lean/ensemble/EnsembleIdentities.lean#L190) · theorem
- [PHYS437.EnsembleIdentities.path_integral](lean/ensemble/EnsembleIdentities.lean#L205) · theorem

### ensemble-03

ensemble · L1 · CHECKED · sublemma

Empty-state cancellation and normalized transparent sectors.

[8.2](#item-8-2)

The finite identities leave the continuous transparent model.

- [PHYS437.EnsembleIdentities.empty_decomposition](lean/ensemble/EnsembleIdentities.lean#L163) · theorem
- [PHYS437.EnsembleIdentities.empty_counterexample](lean/ensemble/EnsembleIdentities.lean#L180) · theorem
- [PHYS437.EnsembleIdentities.transparent_sector](lean/ensemble/EnsembleIdentities.lean#L517) · theorem
- [PHYS437.EnsembleIdentities.transparent_both](lean/ensemble/EnsembleIdentities.lean#L682) · theorem
- [PHYS437.EnsembleIdentities.fixed_spacing](lean/ensemble/EnsembleIdentities.lean#L694) · theorem

### ensemble-04

ensemble · L1 · CHECKED · sublemma

One-molecule sign polynomial including degenerate cases.

[8.3](#item-8-3)

The polynomial reduction assumes the sector coefficients.

- [PHYS437.EnsembleIdentities.dimer_sign](lean/ensemble/EnsembleIdentities.lean#L226) · theorem
- [PHYS437.EnsembleIdentities.affine_roots](lean/ensemble/EnsembleIdentities.lean#L242) · theorem
- [PHYS437.EnsembleIdentities.count_degenerate](lean/ensemble/EnsembleIdentities.lean#L708) · theorem

### ensemble-05

ensemble · L1 · CHECKED · special case

Finite factorial insertion, ratio cancellation and shared-pool reweighting.

[8.6](#item-8-6)

The continuous insertion measure and tail bounds remain.

- [PHYS437.EnsembleIdentities.insertion](lean/ensemble/EnsembleIdentities.lean#L288) · theorem
- [PHYS437.EnsembleIdentities.insertion_contrast](lean/ensemble/EnsembleIdentities.lean#L304) · theorem
- [PHYS437.EnsembleIdentities.log_steps](lean/ensemble/EnsembleIdentities.lean#L310) · theorem
- [PHYS437.EnsembleIdentities.pool_reduction](lean/ensemble/EnsembleIdentities.lean#L731) · theorem

### ensemble-06

ensemble · L1 · CHECKED · sublemma

Dilute derivative with a differentiable tail and a finite hard-site reversal.

[8.6](#item-8-6)

The continuous insertion measure and tail bounds remain.

- [PHYS437.EnsembleIdentities.dilute](lean/ensemble/EnsembleIdentities.lean#L322) · theorem
- [PHYS437.EnsembleIdentities.dilute_contrast](lean/ensemble/EnsembleIdentities.lean#L673) · theorem
- [PHYS437.EnsembleIdentities.hard_reversal](lean/ensemble/EnsembleIdentities.lean#L335) · theorem

### ensemble-07

ensemble · L1 · CHECKED · sublemma

Cap mass 23/24 given the radial law, with chart weights.

[8.19](#item-8-19)

The cap law and physical pose inequalities in ensemble H1 are additional inputs.

- [PHYS437.EnsembleIdentities.collision_fraction](lean/ensemble/EnsembleIdentities.lean#L349) · theorem
- [PHYS437.EnsembleIdentities.pair_specializations](lean/ensemble/EnsembleIdentities.lean#L652) · theorem
- [PHYS437.EnsembleIdentities.pair_odds](lean/ensemble/EnsembleIdentities.lean#L665) · theorem
- [PHYS437.EnsembleIdentities.scan_model](lean/ensemble/EnsembleIdentities.lean#L713) · theorem
- [PHYS437.EnsembleIdentities.partner_cancellation](lean/ensemble/EnsembleIdentities.lean#L721) · theorem
- [PHYS437.EnsembleIdentities.corrected_sign](lean/ensemble/EnsembleIdentities.lean#L724) · theorem

### ensemble-08

ensemble · L1 · CHECKED · sublemma

Classification of two simple positive roots and high-supply limit.

[8.19](#item-8-19)

The cap law and physical pose inequalities in ensemble H1 are additional inputs.

- [PHYS437.EnsembleIdentities.quad_factor](lean/ensemble/EnsembleIdentities.lean#L364) · theorem
- [PHYS437.EnsembleIdentities.quad_class](lean/ensemble/EnsembleIdentities.lean#L372) · theorem
- [PHYS437.EnsembleIdentities.quad_cross](lean/ensemble/EnsembleIdentities.lean#L396) · theorem
- [PHYS437.EnsembleIdentities.registered_bounds](lean/ensemble/EnsembleIdentities.lean#L428) · theorem
- [PHYS437.EnsembleIdentities.scan_limit](lean/ensemble/EnsembleIdentities.lean#L493) · theorem
- [PHYS437.EnsembleIdentities.pose_nonempty](lean/ensemble/EnsembleIdentities.lean#L466) · theorem

### ensemble-09

ensemble · L2 · IMPLICATION_CHECKED · conditional implication

H1 implies exactly two simple roots for the half-weight scan.

[8.19](#item-8-19)

The cap law and physical pose inequalities in ensemble H1 are additional inputs.

Inputs · [ensemble.H1](lean/ASSUMPTIONS.md)

- [PHYS437.EnsembleIdentities.ref_bounds](lean/ensemble/EnsembleIdentities.lean#L450) · theorem
- [PHYS437.EnsembleIdentities.scan_cross](lean/ensemble/EnsembleIdentities.lean#L469) · theorem

### ensemble-10

ensemble · L1 · CHECKED · special case

Strict likelihood-ratio comparison on finite common support.

[8.10](#item-8-10)

Extend the finite support argument to the continuous measures and verify the kernel order.

- [PHYS437.EnsembleIdentities.pair_sum](lean/ensemble/EnsembleIdentities.lean#L540) · theorem
- [PHYS437.EnsembleIdentities.ratio_order](lean/ensemble/EnsembleIdentities.lean#L553) · theorem
- [PHYS437.EnsembleIdentities.likelihood](lean/ensemble/EnsembleIdentities.lean#L580) · theorem
- [PHYS437.EnsembleIdentities.decreasing](lean/ensemble/EnsembleIdentities.lean#L738) · theorem

### ensemble-11

ensemble · L1 · CHECKED · sublemma

Combining three uniform remainders gives the quadratic term and error 3M.

[9.5](#item-9-5)

The physical void expansion, uniform integration and finite-loading consequences are separate.

- [PHYS437.EnsembleIdentities.cubic_sub](lean/ensemble/EnsembleIdentities.lean#L618) · theorem
- [PHYS437.EnsembleIdentities.local_sign](lean/ensemble/EnsembleIdentities.lean#L639) · theorem

### ensemble-12

ensemble · L2 · IMPLICATION_CHECKED · conditional implication

H2 implies the local void expansion.

[9.5](#item-9-5)

The physical void expansion, uniform integration and finite-loading consequences are separate.

Inputs · [ensemble.H2](lean/ASSUMPTIONS.md)

- [PHYS437.EnsembleIdentities.overlap_expansion](lean/ensemble/EnsembleIdentities.lean#L627) · theorem

### ensemble-13

ensemble · L1 · OPEN · no formal coverage

Continuous differentiation and physical realization remain open.

[8.1](#item-8-1) · [8.3](#item-8-3) · [8.5](#item-8-5)

Continuous differentiation and physical realization remain open

No Lean declaration assigned.

### ensemble-14

ensemble · L1 · OPEN · no formal coverage

Continuous insertion and grand partition tails remain open.

[8.6](#item-8-6)

Continuous insertion and grand partition tails remain open

No Lean declaration assigned.

### ensemble-15

ensemble · L1 · OPEN · no formal coverage

Physical cap density and integral enclosures remain open.

[8.19](#item-8-19)

Physical cap density and integral enclosures remain open

No Lean declaration assigned.

### ensemble-16

ensemble · L1 · OPEN · no formal coverage

Continuous kernels, actual void expansions and integrated signs remain open.

[8.10](#item-8-10) · [9.5](#item-9-5)

Continuous kernels, actual void expansions and integrated signs remain open

No Lean declaration assigned.

### contact-01

contact · L1 · CHECKED · sublemma

Four positive partition pairs, neutrality branches and reservoir limit.

[7.2](#item-7-2) · [7.3](#item-7-3)

The sector algebra assumes the prescribed weights. Derive the geometric inputs separately. The sign threshold leaves curve shape and physical parameter estimates.

- [PHYS437.ContactSynergy.mixed_log](lean/contact/ContactSynergy/Clamp.lean#L23) · theorem
- [PHYS437.ContactSynergy.clamp_identity](lean/contact/ContactSynergy/Clamp.lean#L41) · theorem
- [PHYS437.ContactSynergy.neutral_iff](lean/contact/ContactSynergy/Clamp.lean#L62) · theorem
- [PHYS437.ContactSynergy.sensitivity](lean/contact/ContactSynergy/Clamp.lean#L73) · theorem
- [PHYS437.ContactSynergy.saturated_reservoir](lean/contact/ContactSynergy/Clamp.lean#L85) · theorem
- [PHYS437.ContactSynergy.transparent](lean/contact/ContactSynergy/Clamp.lean#L81) · theorem
- [PHYS437.ContactSynergy.split_cost](lean/contact/ContactSynergy/Reference.lean#L11) · theorem

### contact-02

contact · L2 · IMPLICATION_CHECKED · conditional implication

H2 implies reference clamp intervals for q and s equal to two.

[7.8](#item-7-8)

Contact H2 assumes the reference volume boxes.

Inputs · [contact.H2](lean/ASSUMPTIONS.md)

- [PHYS437.ContactSynergy.H2](lean/contact/ContactSynergy/Reference.lean#L33) · def
- [PHYS437.ContactSynergy.reference_box](lean/contact/ContactSynergy/Reference.lean#L39) · theorem

### contact-03

contact · L1 · CHECKED · sublemma

Capture window, endpoint masses and occupancy threshold algebra.

[7.1](#item-7-1) · [7.3](#item-7-3)

The window and volume identities use cosine coordinates. The physical reduction is written. The sign threshold leaves curve shape and physical parameter estimates.

- [PHYS437.ContactSynergy.capture_window](lean/contact/ContactSynergy/Size.lean#L10) · theorem
- [PHYS437.ContactSynergy.no_capture](lean/contact/ContactSynergy/Size.lean#L29) · theorem
- [PHYS437.ContactSynergy.activity_to_occupation](lean/contact/ContactSynergy/Size.lean#L44) · theorem
- [PHYS437.ContactSynergy.occupation_sign](lean/contact/ContactSynergy/Size.lean#L64) · theorem
- [PHYS437.ContactSynergy.endpoints](lean/contact/ContactSynergy/Size.lean#L85) · theorem
- [PHYS437.ContactSynergy.free_plateau](lean/contact/ContactSynergy/Size.lean#L89) · theorem

### contact-04

contact · L1 · CHECKED · sublemma

Closure odds, bridge conditioning and four complement products.

[7.9](#item-7-9)

The rare-closure limit assumes contact H1 and numerical coefficient intervals assume H3.

- [PHYS437.ContactSynergy.closed_bounds](lean/contact/ContactSynergy/Chain.lean#L12) · theorem
- [PHYS437.ContactSynergy.odds_from_probability](lean/contact/ContactSynergy/Chain.lean#L18) · theorem
- [PHYS437.ContactSynergy.bridge_factor](lean/contact/ContactSynergy/Chain.lean#L27) · theorem
- [PHYS437.ContactSynergy.open_complement](lean/contact/ContactSynergy/Chain.lean#L33) · theorem
- [PHYS437.ContactSynergy.normalized_tail](lean/contact/ContactSynergy/Chain.lean#L81) · theorem

### contact-05

contact · L2 · IMPLICATION_CHECKED · conditional implication

H1 implies the long-chain four-sector ratio.

[7.9](#item-7-9)

The rare-closure limit assumes contact H1 and numerical coefficient intervals assume H3.

Inputs · [contact.H1](lean/ASSUMPTIONS.md)

- [PHYS437.ContactSynergy.H1](lean/contact/ContactSynergy/Chain.lean#L53) · def
- [PHYS437.ContactSynergy.scaled_odds](lean/contact/ContactSynergy/Chain.lean#L57) · theorem
- [PHYS437.ContactSynergy.rare_limit](lean/contact/ContactSynergy/Chain.lean#L64) · theorem

### contact-06

contact · L2 · IMPLICATION_CHECKED · conditional implication

H3 implies the radial coefficient intervals.

[7.9](#item-7-9)

The rare-closure limit assumes contact H1 and numerical coefficient intervals assume H3.

Inputs · [contact.H3](lean/ASSUMPTIONS.md)

- [PHYS437.ContactSynergy.H3](lean/contact/ContactSynergy/Checks.lean#L9) · def
- [PHYS437.ContactSynergy.radial_boxes](lean/contact/ContactSynergy/Checks.lean#L14) · theorem

### contact-07

contact · L1 · CHECKED · sublemma

Three length factors and inversion given the probability asymptotics.

[7.10](#item-7-10)

Physical inverse branches and the actual asymptotic coefficients require analysis.

- [PHYS437.ContactSynergy.length_product](lean/contact/ContactSynergy/Lengths.lean#L41) · theorem
- [PHYS437.ContactSynergy.capture_only](lean/contact/ContactSynergy/Lengths.lean#L48) · theorem
- [PHYS437.ContactSynergy.threshold_length](lean/contact/ContactSynergy/Lengths.lean#L55) · theorem
- [PHYS437.ContactSynergy.zero_loading](lean/contact/ContactSynergy/Lengths.lean#L64) · theorem
- [PHYS437.ContactSynergy.matched_branch](lean/contact/ContactSynergy/Lengths.lean#L69) · theorem

### contact-08

contact · L2 · IMPLICATION_CHECKED · conditional implication

H4 implies the interval for the length ratio.

[7.11](#item-7-11)

Contact H4 assumes coefficient enclosures.

Inputs · [contact.H4](lean/ASSUMPTIONS.md)

- [PHYS437.ContactSynergy.H4](lean/contact/ContactSynergy/Checks.lean#L34) · def
- [PHYS437.ContactSynergy.length_box](lean/contact/ContactSynergy/Checks.lean#L38) · theorem

### contact-09

contact · L2 · IMPLICATION_CHECKED · conditional implication

H5 implies concavity and endpoint ordering.

[7.19](#item-7-19) · [7.20](#item-7-20)

Contact H5 needs the geometric moments for the prescribed geometry. Endpoint percentages require independent enclosures.

Inputs · [contact.H5](lean/ASSUMPTIONS.md)

- [PHYS437.ContactSynergy.H5](lean/contact/ContactSynergy/Loading.lean#L14) · def
- [PHYS437.ContactSynergy.gap_zero](lean/contact/ContactSynergy/Loading.lean#L23) · theorem
- [PHYS437.ContactSynergy.gap_ratio](lean/contact/ContactSynergy/Loading.lean#L27) · theorem
- [PHYS437.ContactSynergy.loading_comparison](lean/contact/ContactSynergy/Loading.lean#L35) · theorem
- [PHYS437.ContactSynergy.loading_order](lean/contact/ContactSynergy/Loading.lean#L90) · theorem

### threshold-01

threshold · L1 · CHECKED · sublemma

Capture has positive angular mass exactly on the open window.

[7.1](#item-7-1)

The window and volume identities use cosine coordinates. The physical reduction is written.

- [PHYS437.BridgeThreshold.captured](lean/threshold/BridgeThreshold/Geometry.lean#L17) · def
- [PHYS437.BridgeThreshold.window](lean/threshold/BridgeThreshold/Geometry.lean#L23) · def
- [PHYS437.BridgeThreshold.capture_volume_pos_iff](lean/threshold/BridgeThreshold/Capture.lean#L12) · theorem
- [PHYS437.BridgeThreshold.orient](lean/threshold/BridgeThreshold/Capture.lean#L34) · def
- [PHYS437.BridgeThreshold.orient_prob](lean/threshold/BridgeThreshold/Capture.lean#L36) · theorem
- [PHYS437.BridgeThreshold.orient_capture](lean/threshold/BridgeThreshold/Capture.lean#L43) · theorem
- [PHYS437.BridgeThreshold.two_in](lean/threshold/BridgeThreshold/Capture.lean#L61) · theorem
- [PHYS437.BridgeThreshold.mass_interior](lean/threshold/BridgeThreshold/Weights.lean#L50) · theorem

### threshold-02

threshold · L1 · CHECKED · sublemma

Integrated weights, odds and probabilities for admissible common laws.

[7.6](#item-7-6)

The exact threshold below one, sharp infimum and minimizing sequences are outside the checked estimates.

- [PHYS437.BridgeThreshold.admissible](lean/threshold/BridgeThreshold/Capture.lean#L56) · def
- [PHYS437.BridgeThreshold.legalWeights](lean/threshold/BridgeThreshold/Laws.lean#L9) · def
- [PHYS437.BridgeThreshold.legal_example](lean/threshold/BridgeThreshold/Thermodynamics.lean#L99) · theorem
- [PHYS437.BridgeThreshold.common_end_factor](lean/threshold/BridgeThreshold/Odds.lean#L18) · theorem
- [PHYS437.BridgeThreshold.avg_pos](lean/threshold/BridgeThreshold/Laws.lean#L22) · theorem
- [PHYS437.BridgeThreshold.same_law](lean/threshold/BridgeThreshold/Laws.lean#L33) · theorem
- [PHYS437.BridgeThreshold.ratio_bound](lean/threshold/BridgeThreshold/Laws.lean#L72) · theorem
- [PHYS437.BridgeThreshold.ratio_strict](lean/threshold/BridgeThreshold/Laws.lean#L88) · theorem
- [PHYS437.BridgeThreshold.uncrowded_legal](lean/threshold/BridgeThreshold/Weights.lean#L57) · theorem

### threshold-03

threshold · L2 · IMPLICATION_CHECKED · conditional implication

Initial conditional treatment of the sector integrals.

[7.1](#item-7-1) · [7.6](#item-7-6)

Prior conditional form. Use the successor with the companion coordinate lemmas.

Inputs · [threshold.H1](lean/ASSUMPTIONS.md)

Later proof · [threshold-13](#threshold-13)

- [PHYS437.BridgeThreshold.Bzero](lean/threshold/BridgeThreshold/Weights.lean#L13) · def
- [PHYS437.BridgeThreshold.Nzero](lean/threshold/BridgeThreshold/Weights.lean#L14) · def
- [PHYS437.BridgeThreshold.Bphi](lean/threshold/BridgeThreshold/Weights.lean#L16) · def
- [PHYS437.BridgeThreshold.Nphi](lean/threshold/BridgeThreshold/Weights.lean#L18) · def
- [PHYS437.BridgeThreshold.H1](lean/threshold/BridgeThreshold/Pose.lean#L17) · def
- [PHYS437.BridgeThreshold.sector_measurable](lean/threshold/BridgeThreshold/Weights.lean#L24) · theorem
- [PHYS437.BridgeThreshold.sector_integrable](lean/threshold/BridgeThreshold/Weights.lean#L88) · theorem
- [PHYS437.BridgeThreshold.crowded_legal](lean/threshold/BridgeThreshold/Thermodynamics.lean#L35) · theorem

### threshold-04

threshold · L1 · CHECKED · sublemma

Lens algebra, measurable triple overlap and collinear reduction.

[7.1](#item-7-1) · [7.6](#item-7-6)

The window and volume identities use cosine coordinates. The physical reduction is written. The exact threshold below one, sharp infimum and minimizing sequences are outside the checked estimates.

- [PHYS437.BridgeThreshold.lens](lean/threshold/BridgeThreshold/Lens.lean#L9) · def
- [PHYS437.BridgeThreshold.lens_strict](lean/threshold/BridgeThreshold/Lens.lean#L38) · theorem
- [PHYS437.BridgeThreshold.lens_antitone](lean/threshold/BridgeThreshold/Lens.lean#L54) · theorem
- [PHYS437.BridgeThreshold.far_clearance](lean/threshold/BridgeThreshold/Lens.lean#L80) · theorem
- [PHYS437.BridgeThreshold.distance_bounds](lean/threshold/BridgeThreshold/Pose.lean#L65) · theorem
- [PHYS437.BridgeThreshold.triple](lean/threshold/BridgeThreshold/Overlap.lean#L19) · def
- [PHYS437.BridgeThreshold.triple_measurable](lean/threshold/BridgeThreshold/Overlap.lean#L28) · theorem
- [PHYS437.BridgeThreshold.collinear_triple_eq](lean/threshold/BridgeThreshold/Overlap.lean#L69) · theorem
- [PHYS437.BridgeThreshold.cap_pair_eq](lean/threshold/BridgeThreshold/Overlap.lean#L40) · theorem

### threshold-05

threshold · L2 · IMPLICATION_CHECKED · conditional implication

Initial capture comparison using H2.

[7.6](#item-7-6)

Prior conditional form. Use the successor with the companion coordinate lemmas.

Inputs · [threshold.H2](lean/ASSUMPTIONS.md)

Later proof · [threshold-12](#threshold-12)

- [PHYS437.BridgeThreshold.H2](lean/threshold/BridgeThreshold/Overlap.lean#L25) · def
- [PHYS437.BridgeThreshold.normalized_pair](lean/threshold/BridgeThreshold/Overlap.lean#L49) · theorem
- [PHYS437.BridgeThreshold.triple_H1](lean/threshold/BridgeThreshold/Overlap.lean#L56) · theorem
- [PHYS437.BridgeThreshold.collinear_volume](lean/threshold/BridgeThreshold/Overlap.lean#L82) · theorem
- [PHYS437.BridgeThreshold.pose_strict](lean/threshold/BridgeThreshold/Pose.lean#L94) · theorem
- [PHYS437.BridgeThreshold.sector_strict](lean/threshold/BridgeThreshold/Weights.lean#L116) · theorem
- [PHYS437.BridgeThreshold.bridge_strict](lean/threshold/BridgeThreshold/Thermodynamics.lean#L19) · theorem

### threshold-06

threshold · L1 · CHECKED · sublemma

Contact angular domain, mass 3/4 and nonbridge weight 19/16.

[7.6](#item-7-6)

The exact threshold below one, sharp infimum and minimizing sequences are outside the checked estimates.

- [PHYS437.BridgeThreshold.contact_angles](lean/threshold/BridgeThreshold/Contact.lean#L19) · theorem
- [PHYS437.BridgeThreshold.contact_mass](lean/threshold/BridgeThreshold/Contact.lean#L32) · theorem
- [PHYS437.BridgeThreshold.contact_Nzero](lean/threshold/BridgeThreshold/Contact.lean#L39) · theorem
- [PHYS437.BridgeThreshold.contact_distance](lean/threshold/BridgeThreshold/Contact.lean#L43) · theorem
- [PHYS437.BridgeThreshold.contact_integrand](lean/threshold/BridgeThreshold/Contact.lean#L49) · theorem

### threshold-07

threshold · L2 · IMPLICATION_CHECKED · conditional implication

Initial contact formula under H4.

[7.6](#item-7-6)

Prior conditional form. Use the successor with the companion coordinate lemmas.

Inputs · [threshold.H4](lean/ASSUMPTIONS.md)

Later proof · [threshold-14](#threshold-14)

- [PHYS437.BridgeThreshold.H4](lean/threshold/BridgeThreshold/Contact.lean#L8) · def
- [PHYS437.BridgeThreshold.Y](lean/threshold/BridgeThreshold/Contact.lean#L16) · def
- [PHYS437.BridgeThreshold.G](lean/threshold/BridgeThreshold/Contact.lean#L17) · def
- [PHYS437.BridgeThreshold.contact_Nphi](lean/threshold/BridgeThreshold/Contact.lean#L54) · theorem
- [PHYS437.BridgeThreshold.contact_sign](lean/threshold/BridgeThreshold/Contact.lean#L76) · theorem

### threshold-08

threshold · L1 · CHECKED · sublemma

A strict multiplier gap yields a reversing two-atom law.

[7.6](#item-7-6)

The exact threshold below one, sharp infimum and minimizing sequences are outside the checked estimates.

- [PHYS437.BridgeThreshold.pairLaw](lean/threshold/BridgeThreshold/Capture.lean#L64) · def
- [PHYS437.BridgeThreshold.pair_admissible](lean/threshold/BridgeThreshold/Capture.lean#L67) · theorem
- [PHYS437.BridgeThreshold.integral_pair](lean/threshold/BridgeThreshold/Capture.lean#L77) · theorem
- [PHYS437.BridgeThreshold.pair_counterexample](lean/threshold/BridgeThreshold/Laws.lean#L43) · theorem
- [PHYS437.BridgeThreshold.approach_pole](lean/threshold/BridgeThreshold/Threshold.lean#L42) · theorem

### threshold-09

threshold · L2 · IMPLICATION_CHECKED · conditional implication

Initial conditional reversal and pole approximation.

[7.6](#item-7-6) · [7.7](#item-7-7)

Prior conditional form. Use the successor with the companion coordinate lemmas.

Inputs · [threshold.H2](lean/ASSUMPTIONS.md), [threshold.H3](lean/ASSUMPTIONS.md), [threshold.H4](lean/ASSUMPTIONS.md)

Later proof · [threshold-16](#threshold-16)

- [PHYS437.BridgeThreshold.H3](lean/threshold/BridgeThreshold/Threshold.lean#L11) · def
- [PHYS437.BridgeThreshold.pole_factor](lean/threshold/BridgeThreshold/Threshold.lean#L32) · theorem
- [PHYS437.BridgeThreshold.bridge_approach](lean/threshold/BridgeThreshold/Threshold.lean#L72) · theorem
- [PHYS437.BridgeThreshold.negative_G_pair](lean/threshold/BridgeThreshold/Contact.lean#L84) · theorem
- [PHYS437.BridgeThreshold.pair_approx](lean/threshold/BridgeThreshold/Infimum.lean#L12) · theorem
- [PHYS437.BridgeThreshold.contact_upper](lean/threshold/BridgeThreshold/Infimum.lean#L34) · theorem
- [PHYS437.BridgeThreshold.scalar_upper](lean/threshold/BridgeThreshold/Infimum.lean#L45) · theorem
- [PHYS437.BridgeThreshold.no_uniform_at_zero](lean/threshold/BridgeThreshold/Infimum.lean#L61) · theorem

### threshold-10

threshold · L1 · CHECKED · sublemma

Scalar envelopes exceed 21/20 and 23/20 in their respective domains.

[7.6](#item-7-6)

The exact threshold below one, sharp infimum and minimizing sequences are outside the checked estimates.

- [PHYS437.BridgeThreshold.size_margin](lean/threshold/BridgeThreshold/Tail.lean#L29) · theorem
- [PHYS437.BridgeThreshold.size_two_lens](lean/threshold/BridgeThreshold/Tail.lean#L46) · theorem
- [PHYS437.BridgeThreshold.size_two_margin](lean/threshold/BridgeThreshold/Tail.lean#L49) · theorem

### threshold-11

threshold · L2 · IMPLICATION_CHECKED · conditional implication

Initial lower bounds assuming the lens identity.

[7.6](#item-7-6)

Prior conditional form. Use the successor with the companion coordinate lemmas.

Inputs · [threshold.H2](lean/ASSUMPTIONS.md)

Later proof · [threshold-17](#threshold-17)

- [PHYS437.BridgeThreshold.non_upper](lean/threshold/BridgeThreshold/Thermodynamics.lean#L25) · theorem
- [PHYS437.BridgeThreshold.all_law_bound](lean/threshold/BridgeThreshold/Thermodynamics.lean#L89) · theorem
- [PHYS437.BridgeThreshold.C](lean/threshold/BridgeThreshold/Thermodynamics.lean#L96) · def
- [PHYS437.BridgeThreshold.envelope_le_C](lean/threshold/BridgeThreshold/Thermodynamics.lean#L102) · theorem
- [PHYS437.BridgeThreshold.large_C](lean/threshold/BridgeThreshold/Thermodynamics.lean#L109) · theorem
- [PHYS437.BridgeThreshold.two_C](lean/threshold/BridgeThreshold/Thermodynamics.lean#L112) · theorem
- [PHYS437.BridgeThreshold.physical_bounds](lean/threshold/BridgeThreshold/Threshold.lean#L16) · theorem

### pools-01

pools · L1 · CHECKED · sublemma

Finite bridge means and product cancellation of sector cross ratios.

[8.4](#item-8-4) · [8.7](#item-8-7)

Supply continuous physical factorization and the sector construction. The Gaussian integrals must supply the leading limits and the four uniform log errors.

- [PHYS437.ManyBridges.sector_partition](lean/pools/ManyBridges.lean#L28) · theorem
- [PHYS437.ManyBridges.mean_count](lean/pools/ManyBridges.lean#L41) · theorem
- [PHYS437.ManyBridges.conditional_odds](lean/pools/ManyBridges.lean#L50) · theorem
- [PHYS437.ManyBridges.product_sector](lean/pools/ManyBridges.lean#L76) · theorem
- [PHYS437.ManyBridges.independent_odds](lean/pools/ManyBridges.lean#L88) · theorem

### pools-02

pools · L1 · CHECKED · sublemma

Adjacent determinant recurrence and ratios 4/3 and 27/23.

[8.8](#item-8-8)

The determinant recurrence needs the tridiagonal matrix reduction.

- [PHYS437.ManyBridges.peak_ratio](lean/pools/Limits.lean#L31) · theorem
- [PHYS437.ManyBridges.adjacent_step](lean/pools/Limits.lean#L60) · theorem
- [PHYS437.ManyBridges.registered_ratios](lean/pools/Limits.lean#L68) · theorem

### pools-03

pools · L2 · IMPLICATION_CHECKED · conditional implication

H2 implies the normalized Gaussian leading limit.

[8.7](#item-8-7)

The Gaussian integrals must supply the leading limits and the four uniform log errors.

Inputs · [pools.H2](lean/ASSUMPTIONS.md)

- [PHYS437.ManyBridges.normalization_limit](lean/pools/Limits.lean#L38) · theorem
- [PHYS437.ManyBridges.leading_example](lean/pools/Limits.lean#L53) · theorem

### pools-04

pools · L1 · CHECKED · sublemma

Block corrections, rank loss and a nonuniform remainder example.

[8.7](#item-8-7) · [8.11](#item-8-11)

The Gaussian integrals must supply the leading limits and the four uniform log errors. Rank loss alone does not determine singular asymptotics.

- [PHYS437.ManyBridges.diagonal_correction](lean/pools/Limits.lean#L87) · theorem
- [PHYS437.ManyBridges.singular_union](lean/pools/Limits.lean#L73) · theorem
- [PHYS437.ManyBridges.unequal_scale](lean/pools/Assembly.lean#L46) · theorem

### pools-05

pools · L2 · IMPLICATION_CHECKED · conditional implication

H5 combines four log expansions with remainder at most 4C/t⁴.

[8.7](#item-8-7)

The Gaussian integrals must supply the leading limits and the four uniform log errors.

Inputs · [pools.H5](lean/ASSUMPTIONS.md)

- [PHYS437.ManyBridges.combine_sectors](lean/pools/Assembly.lean#L21) · theorem
- [PHYS437.ManyBridges.sector_example](lean/pools/Assembly.lean#L38) · theorem

### pools-06

pools · L2 · IMPLICATION_CHECKED · conditional implication

H3 and H4 with strictly ordered second coefficients imply eventual ordering.

[8.9](#item-8-9)

Derive strict coefficient order and the uniform asymptotics from the integrals.

Inputs · [pools.H3](lean/ASSUMPTIONS.md), [pools.H4](lean/ASSUMPTIONS.md)

- [PHYS437.ManyBridges.eventual_gain](lean/pools/Limits.lean#L99) · theorem
- [PHYS437.ManyBridges.two_term_example](lean/pools/Limits.lean#L121) · theorem

### pools-07

pools · L1 · CHECKED · sublemma

Exact shared-pool occupancy rule, including neutral and reverse cases.

[8.13](#item-8-13)

Check that the common-pool assumptions hold for the intended model.

- [PHYS437.ManyBridges.Bath.factor](lean/pools/Pool.lean#L33) · theorem
- [PHYS437.ManyBridges.decomposition](lean/pools/Pool.lean#L43) · theorem
- [PHYS437.ManyBridges.Pool.open_probability](lean/pools/Pool.lean#L71) · theorem
- [PHYS437.ManyBridges.Pool.matched](lean/pools/Pool.lean#L81) · theorem
- [PHYS437.ManyBridges.Pool.effect](lean/pools/Pool.lean#L88) · theorem
- [PHYS437.ManyBridges.pool_reduction](lean/pools/Pool.lean#L99) · theorem
- [PHYS437.ManyBridges.sign_criterion](lean/pools/Pool.lean#L105) · theorem
- [PHYS437.ManyBridges.threshold](lean/pools/Pool.lean#L113) · theorem
- [PHYS437.ManyBridges.threshold_reversed](lean/pools/Pool.lean#L117) · theorem
- [PHYS437.ManyBridges.threshold_flat](lean/pools/Pool.lean#L121) · theorem
- [PHYS437.ManyBridges.neutrality](lean/pools/Pool.lean#L109) · theorem
- [PHYS437.ManyBridges.finite_controls](lean/pools/Pool.lean#L141) · theorem

### pools-08

pools · L1 · CHECKED · special case

Finite counterexamples with identical marginal data and opposite signs.

[8.13](#item-8-13) · [8.18](#item-8-18)

Check that the common-pool assumptions hold for the intended model. The 5/6 and 6/5 sector identities are checked. Full count-law matching requires the coefficient comparison.

- [PHYS437.ManyBridges.spectator_failure](lean/pools/Pool.lean#L164) · theorem
- [PHYS437.ManyBridges.matched_failure](lean/pools/Pool.lean#L187) · theorem

### pools-09

pools · L2 · IMPLICATION_CHECKED · conditional implication

H1 gives the calibrated rounding interval at one fifth.

[8.14](#item-8-14)

Pools H1 requires physical clamp enclosures.

Inputs · [pools.H1](lean/ASSUMPTIONS.md)

- [PHYS437.ManyBridges.clamp_rounding](lean/pools/Pool.lean#L129) · theorem
- [PHYS437.ManyBridges.clamp_consistent](lean/pools/Pool.lean#L174) · theorem

### pools-10

pools · L1 · CHECKED · special case

Finite stocks one and two, normalized occupancy and exact-rule cases.

[8.15](#item-8-15) · [8.20](#item-8-20)

Stocks one and two do not cover all capacities or calibration limits. Actual conditional moments and all-activity bounds need integration.

- [PHYS437.ManyBridges.canonical_weights](lean/pools/Competition.lean#L51) · theorem
- [PHYS437.ManyBridges.occupancy_bounds](lean/pools/Competition.lean#L37) · theorem
- [PHYS437.ManyBridges.calibrated](lean/pools/Competition.lean#L46) · theorem
- [PHYS437.ManyBridges.rule_quotient](lean/pools/Competition.lean#L61) · theorem
- [PHYS437.ManyBridges.zero_strength](lean/pools/Competition.lean#L72) · theorem
- [PHYS437.ManyBridges.disjoint_exact](lean/pools/Competition.lean#L78) · theorem
- [PHYS437.ManyBridges.effective_control](lean/pools/Competition.lean#L86) · theorem

### pools-11

pools · L1 · CHECKED · sublemma

Positive conditional moments reduce synergy to a quadratic sign.

[8.20](#item-8-20)

Actual conditional moments and all-activity bounds need integration.

- [PHYS437.ManyBridges.affine_full](lean/pools/Competition.lean#L128) · theorem
- [PHYS437.ManyBridges.affine_rule](lean/pools/Competition.lean#L132) · theorem
- [PHYS437.ManyBridges.quadratic_test](lean/pools/Competition.lean#L145) · theorem
- [PHYS437.ManyBridges.all_strengths](lean/pools/Competition.lean#L160) · theorem
- [PHYS437.ManyBridges.quadratic_cancel](lean/pools/Competition.lean#L166) · theorem
- [PHYS437.ManyBridges.Response.tendsto](lean/pools/Competition.lean#L171) · theorem
- [PHYS437.ManyBridges.ratio_limit](lean/pools/Competition.lean#L182) · theorem
- [PHYS437.ManyBridges.rule_limit](lean/pools/Competition.lean#L186) · theorem

### clusters-01

clusters · L1 · CHECKED · sublemma

Zero-loading derivative for finite pose measure and bounded increment.

[10.6](#item-10-6)

Geometric integrals, continuity and endpoint boxes require separate estimates.

- [PHYS437.ShieldingAndClusters.log_partition_deriv](lean/clusters/Response.lean#L21) · theorem
- [PHYS437.ShieldingAndClusters.odds_deriv](lean/clusters/Response.lean#L79) · theorem
- [PHYS437.ShieldingAndClusters.attribution](lean/clusters/Response.lean#L90) · theorem
- [PHYS437.ShieldingAndClusters.all_clear](lean/clusters/Response.lean#L109) · theorem
- [PHYS437.ShieldingAndClusters.transparent_eq_host](lean/clusters/Response.lean#L119) · theorem

### clusters-02

clusters · L1 · CHECKED · sublemma

Two refined rational lower endpoints exceed the earlier upper endpoints.

[10.6](#item-10-6)

Geometric integrals, continuity and endpoint boxes require separate estimates.

- [PHYS437.ShieldingAndClusters.refinement_check](lean/clusters/Tests.lean#L88) · theorem

### clusters-03

clusters · L2 · IMPLICATION_CHECKED · conditional implication

Endpoint bounds and continuity in H2 imply two crossing brackets.

[10.6](#item-10-6)

Geometric integrals, continuity and endpoint boxes require separate estimates.

Inputs · [clusters.H2](lean/ASSUMPTIONS.md)

- [PHYS437.ShieldingAndClusters.crossings](lean/clusters/Tests.lean#L45) · theorem
- [PHYS437.ShieldingAndClusters.H2_consistent](lean/clusters/Tests.lean#L23) · theorem

### clusters-04

clusters · L1 · CHECKED · special case

Sign comparisons for specified rounded register inputs.

[11.5](#item-11-5)

Arithmetic on rounded values cannot certify the underlying register model.

- [PHYS437.ShieldingAndClusters.register_test](lean/clusters/Tests.lean#L55) · theorem
- [PHYS437.ShieldingAndClusters.holdout_test](lean/clusters/Tests.lean#L72) · theorem

### clusters-05

clusters · L1 · CHECKED · sublemma

Far occupancy threshold and initial slope for differentiable moments.

[10.7](#item-10-7) · [11.4](#item-11-4)

Actual pose moments have to be supplied. The empirical coefficient intervals are inputs. No systematic error guarantee.

- [PHYS437.ShieldingAndClusters.contact_cell](lean/clusters/Contact.lean#L10) · theorem
- [PHYS437.ShieldingAndClusters.near_of_odds](lean/clusters/Contact.lean#L18) · theorem
- [PHYS437.ShieldingAndClusters.contact_deriv](lean/clusters/Contact.lean#L31) · theorem
- [PHYS437.ShieldingAndClusters.finite_sign](lean/clusters/Contact.lean#L41) · theorem
- [PHYS437.ShieldingAndClusters.exchange_sign](lean/clusters/Contact.lean#L48) · theorem

### clusters-06

clusters · L2 · IMPLICATION_CHECKED · conditional implication

H3 implies two threshold intervals at specified accuracy.

[11.4](#item-11-4)

The empirical coefficient intervals are inputs. No systematic error guarantee.

Inputs · [clusters.H3](lean/ASSUMPTIONS.md)

- [PHYS437.ShieldingAndClusters.two_thresholds](lean/clusters/Contact.lean#L78) · theorem
- [PHYS437.ShieldingAndClusters.H3_consistent](lean/clusters/Contact.lean#L72) · theorem

### clusters-07

clusters · L1 · CHECKED · special case

Neighbour admissibility, far occupancy 1/9 and rounded controls.

[10.8](#item-10-8) · [11.4](#item-11-4)

The angular mass and sector integrals require geometric justification. The empirical coefficient intervals are inputs. No systematic error guarantee.

- [PHYS437.ShieldingAndClusters.neighbour_band](lean/clusters/Contact.lean#L87) · theorem
- [PHYS437.ShieldingAndClusters.triplet_mask](lean/clusters/Contact.lean#L97) · theorem
- [PHYS437.ShieldingAndClusters.capture_survives](lean/clusters/Contact.lean#L115) · theorem
- [PHYS437.ShieldingAndClusters.reference_change](lean/clusters/Contact.lean#L122) · theorem
- [PHYS437.ShieldingAndClusters.printed_controls](lean/clusters/Contact.lean#L129) · theorem

### clusters-08

clusters · L1 · CHECKED · sublemma

Of 1820 placements, 270 are connected and 1550 disconnected.

[10.5](#item-10-5)

The physical kernel and H1 values are external to the finite enumeration.

- [PHYS437.ShieldingAndClusters.connected_iff](lean/clusters/Clusters.lean#L40) · theorem
- [PHYS437.ShieldingAndClusters.complete](lean/clusters/Clusters.lean#L75) · theorem
- [PHYS437.ShieldingAndClusters.unique_configurations](lean/clusters/Clusters.lean#L87) · theorem
- [PHYS437.ShieldingAndClusters.cluster_iff](lean/clusters/Clusters.lean#L108) · theorem
- [PHYS437.ShieldingAndClusters.split_iff](lean/clusters/Clusters.lean#L112) · theorem
- [PHYS437.ShieldingAndClusters.exact_counts](lean/clusters/Clusters.lean#L117) · theorem
- [PHYS437.ShieldingAndClusters.fixed_sums](lean/clusters/Weights.lean#L18) · theorem
- [PHYS437.ShieldingAndClusters.boltzmann](lean/clusters/Weights.lean#L33) · theorem
- [PHYS437.ShieldingAndClusters.scaled_Z](lean/clusters/Weights.lean#L63) · theorem
- [PHYS437.ShieldingAndClusters.zero_Z](lean/clusters/Weights.lean#L38) · theorem
- [PHYS437.ShieldingAndClusters.uncrowded](lean/clusters/Weights.lean#L51) · theorem

### clusters-09

clusters · L2 · IMPLICATION_CHECKED · conditional implication

H1 implies redistribution intervals at loading one fifth.

[10.5](#item-10-5)

The physical kernel and H1 values are external to the finite enumeration.

Inputs · [clusters.H1](lean/ASSUMPTIONS.md)

- [PHYS437.ShieldingAndClusters.redistribution](lean/clusters/Weights.lean#L98) · theorem
- [PHYS437.ShieldingAndClusters.H1_consistent](lean/clusters/Weights.lean#L134) · theorem

### threshold-12

threshold · L1 · CHECKED · sublemma

The lens volume implies H2 and the true triple-overlap H1.

[7.1](#item-7-1) · [7.6](#item-7-6)

The window and volume identities use cosine coordinates. The physical reduction is written. The exact threshold below one, sharp infimum and minimizing sequences are outside the checked estimates.

- [PHYS437.BridgeThreshold.pair_volume](lean/threshold/BridgeThreshold/Physical.lean#L7) · theorem
- [PHYS437.BridgeThreshold.physical_H1](lean/threshold/BridgeThreshold/Physical.lean#L10) · theorem

### threshold-13

threshold · L1 · CHECKED · sublemma

Physical weights are integrable with the claimed positivity sets.

[7.1](#item-7-1) · [7.6](#item-7-6)

The window and volume identities use cosine coordinates. The physical reduction is written. The exact threshold below one, sharp infimum and minimizing sequences are outside the checked estimates.

- [PHYS437.BridgeThreshold.physical_legal](lean/threshold/BridgeThreshold/Physical.lean#L13) · theorem

### threshold-14

threshold · L1 · CHECKED · sublemma

Contact substitution proves H4 and the formula for the sign of G.

[7.6](#item-7-6)

The exact threshold below one, sharp infimum and minimizing sequences are outside the checked estimates.

- [PHYS437.BridgeThreshold.contact_substitution](lean/threshold/BridgeThreshold/Substitution.lean#L8) · theorem
- [PHYS437.BridgeThreshold.contact_jacobian](lean/threshold/BridgeThreshold/ClosedInputs.lean#L8) · theorem
- [PHYS437.BridgeThreshold.contact_Nphi_unconditional](lean/threshold/BridgeThreshold/ClosedInputs.lean#L10) · theorem
- [PHYS437.BridgeThreshold.sign_unconditional](lean/threshold/BridgeThreshold/ClosedInputs.lean#L14) · theorem

### threshold-15

threshold · L1 · CHECKED · sublemma

Continuity at the forward pole supplies H3.

[7.6](#item-7-6) · [7.7](#item-7-7)

The exact threshold below one, sharp infimum and minimizing sequences are outside the checked estimates. Endpoint approximation does not characterize minimizing sequences or prove the large-size limit.

- [PHYS437.BridgeThreshold.lens_continuous](lean/threshold/BridgeThreshold/Continuity.lean#L9) · theorem
- [PHYS437.BridgeThreshold.axis_ae_off](lean/threshold/BridgeThreshold/Continuity.lean#L22) · theorem
- [PHYS437.BridgeThreshold.axis_ball_meas](lean/threshold/BridgeThreshold/Continuity.lean#L36) · theorem
- [PHYS437.BridgeThreshold.axis_ball_finite](lean/threshold/BridgeThreshold/Continuity.lean#L40) · theorem
- [PHYS437.BridgeThreshold.region_meas](lean/threshold/BridgeThreshold/Continuity.lean#L47) · theorem
- [PHYS437.BridgeThreshold.stable_sign](lean/threshold/BridgeThreshold/Continuity.lean#L60) · theorem
- [PHYS437.BridgeThreshold.stable_region](lean/threshold/BridgeThreshold/Continuity.lean#L68) · theorem
- [PHYS437.BridgeThreshold.triple_continuousAt](lean/threshold/BridgeThreshold/Continuity.lean#L81) · theorem
- [PHYS437.BridgeThreshold.pole_continuity](lean/threshold/BridgeThreshold/Continuity.lean#L111) · theorem

### threshold-16

threshold · L1 · CHECKED · sublemma

Negative G gives reversal, zero G gives laws arbitrarily close to neutrality.

[7.6](#item-7-6) · [7.7](#item-7-7)

The exact threshold below one, sharp infimum and minimizing sequences are outside the checked estimates. Endpoint approximation does not characterize minimizing sequences or prove the large-size limit.

- [PHYS437.BridgeThreshold.negative_G_pair_unconditional](lean/threshold/BridgeThreshold/ClosedInputs.lean#L18) · theorem
- [PHYS437.BridgeThreshold.scalar_upper_unconditional](lean/threshold/BridgeThreshold/ClosedInputs.lean#L24) · theorem
- [PHYS437.BridgeThreshold.no_uniform_at_zero_unconditional](lean/threshold/BridgeThreshold/ClosedInputs.lean#L28) · theorem

### threshold-17

threshold · L1 · CHECKED · sublemma

Model-level C exceeds 21/20 for q at least one and 23/20 for q equal to two.

[7.6](#item-7-6)

The exact threshold below one, sharp infimum and minimizing sequences are outside the checked estimates.

- [PHYS437.BridgeThreshold.physical_lower](lean/threshold/BridgeThreshold/Physical.lean#L17) · theorem
- [PHYS437.BridgeThreshold.physical_bounds_unconditional](lean/threshold/BridgeThreshold/Physical.lean#L21) · theorem
- [PHYS437.BridgeThreshold.two_C_unconditional](lean/threshold/BridgeThreshold/Physical.lean#L28) · theorem
- [PHYS437.BridgeThreshold.scalar_positive_large](lean/threshold/BridgeThreshold/ClosedInputs.lean#L34) · theorem

### geometry-01

geometry · L1 · CHECKED · sublemma

Tree decomposition, equality by null extra intersections and straight chains.

[10.1](#item-10-1)

The positive-volume tapered equality construction remains.

- [PHYS437.ExclusionGeometry.attach_exact](lean/geometry/Tree.lean#L11) · theorem
- [PHYS437.ExclusionGeometry.ConnectedCut.growth](lean/geometry/Tree.lean#L33) · theorem
- [PHYS437.ExclusionGeometry.Growth.tree_exact](lean/geometry/Tree.lean#L67) · theorem
- [PHYS437.ExclusionGeometry.Growth.tree_bound](lean/geometry/Tree.lean#L110) · theorem
- [PHYS437.ExclusionGeometry.separated_release](lean/geometry/Tree.lean#L138) · theorem
- [PHYS437.ExclusionGeometry.body_tree](lean/geometry/Examples.lean#L14) · theorem

### geometry-02

geometry · L1 · CHECKED · special case

The four-ball straight chain has pair sum 199/32 and release 33/8.

[10.1](#item-10-1) · [10.3](#item-10-3)

The positive-volume tapered equality construction remains. The tetrahedral maximum and its uniqueness remain.

- [PHYS437.ExclusionGeometry.triple_overcount](lean/geometry/Tree.lean#L126) · theorem
- [PHYS437.ExclusionGeometry.four_overcount](lean/geometry/Chain.lean#L167) · theorem

### geometry-03

geometry · L1 · CHECKED · sublemma

Equal-ball lens volume including contact and separation.

[10.1](#item-10-1)

The positive-volume tapered equality construction remains.

- [PHYS437.ExclusionGeometry.slicing](lean/geometry/Cap.lean#L28) · theorem
- [PHYS437.ExclusionGeometry.cap_integral](lean/geometry/Cap.lean#L58) · theorem
- [PHYS437.ExclusionGeometry.lens_volume](lean/geometry/Lens.lean#L77) · theorem
- [PHYS437.ExclusionGeometry.lens_zero](lean/geometry/Lens.lean#L82) · theorem
- [PHYS437.ExclusionGeometry.lens_antitone](lean/geometry/Bounds.lean#L34) · theorem
- [PHYS437.ExclusionGeometry.ball_volume](lean/geometry/Bounds.lean#L27) · theorem
- [PHYS437.ExclusionGeometry.product_lens](lean/geometry/Product.lean#L25) · theorem
- [PHYS437.ExclusionGeometry.product_lens_q](lean/geometry/Product.lean#L51) · theorem

### geometry-04

geometry · L1 · CHECKED · sublemma

Connected gap lower bounds for compact sets and equal balls.

[10.1](#item-10-1)

The positive-volume tapered equality construction remains.

- [PHYS437.ExclusionGeometry.body_lower](lean/geometry/Bounds.lean#L74) · theorem
- [PHYS437.ExclusionGeometry.sphere_exclusion](lean/geometry/Bounds.lean#L93) · theorem
- [PHYS437.ExclusionGeometry.sphere_lower](lean/geometry/Bounds.lean#L99) · theorem
- [PHYS437.ExclusionGeometry.between](lean/geometry/Chain.lean#L13) · theorem
- [PHYS437.ExclusionGeometry.line_gain](lean/geometry/Chain.lean#L104) · theorem
- [PHYS437.ExclusionGeometry.attainment](lean/geometry/Chain.lean#L144) · theorem
- [PHYS437.ExclusionGeometry.zero_attainment](lean/geometry/Chain.lean#L155) · theorem

### geometry-05

geometry · L1 · CHECKED · sublemma

Four-ball minimum 33/8 and the two-angle equality criterion.

[10.3](#item-10-3)

The tetrahedral maximum and its uniqueness remain.

- [PHYS437.ExclusionGeometry.contact_four](lean/geometry/Bounds.lean#L106) · theorem
- [PHYS437.ExclusionGeometry.turn_bound](lean/geometry/Bend.lean#L10) · theorem
- [PHYS437.ExclusionGeometry.triple_iff](lean/geometry/Bend.lean#L103) · theorem
- [PHYS437.ExclusionGeometry.outer_cover](lean/geometry/Bend.lean#L142) · theorem
- [PHYS437.ExclusionGeometry.chain_iff](lean/geometry/Four.lean#L49) · theorem
- [PHYS437.ExclusionGeometry.star_strict](lean/geometry/Four.lean#L70) · theorem
- [PHYS437.ExclusionGeometry.span_four](lean/geometry/Contacts.lean#L7) · theorem
- [PHYS437.ExclusionGeometry.contact_characterization](lean/geometry/Contacts.lean#L92) · theorem
- [PHYS437.ExclusionGeometry.four_attains](lean/geometry/Examples.lean#L58) · theorem
- [PHYS437.ExclusionGeometry.bent_attains](lean/geometry/Examples.lean#L98) · theorem

### geometry-06

geometry · L1 · CHECKED · sublemma

Two-state threshold including zero gain and density caps.

[10.4](#item-10-4)

The tetrahedral integral and lower threshold endpoint remain.

- [PHYS437.ExclusionGeometry.threshold](lean/geometry/Threshold.lean#L10) · theorem
- [PHYS437.ExclusionGeometry.onset_zero](lean/geometry/Threshold.lean#L19) · theorem
- [PHYS437.ExclusionGeometry.no_gain](lean/geometry/Threshold.lean#L25) · theorem
- [PHYS437.ExclusionGeometry.loading_cap](lean/geometry/Threshold.lean#L27) · theorem
- [PHYS437.ExclusionGeometry.reciprocal](lean/geometry/Threshold.lean#L38) · theorem
- [PHYS437.ExclusionGeometry.reference_enclosure](lean/geometry/Threshold.lean#L70) · theorem
- [PHYS437.ExclusionGeometry.threshold_enclosure](lean/geometry/Threshold.lean#L81) · theorem
- [PHYS437.ExclusionGeometry.four_threshold](lean/geometry/Examples.lean#L46) · theorem
- [PHYS437.ExclusionGeometry.four_attains](lean/geometry/Examples.lean#L58) · theorem

### hidden-01

hidden · L1 · CHECKED · sublemma

All ordered pair statistics coincide at every natural lag.

[5.1](#item-5-1)

The finite lag, size-law and TV statements are checked in the cycle encoding. The passage to abstract graph automorphisms and all admissibility conventions is written separately.

- [PHYS437.HiddenStructure.seedCertificate](lean/hidden/HiddenStructure.lean#L40) · theorem
- [PHYS437.HiddenStructure.copyCertificate](lean/hidden/HiddenStructure.lean#L45) · theorem
- [PHYS437.HiddenStructure.periodic](lean/hidden/HiddenStructure.lean#L50) · theorem
- [PHYS437.HiddenStructure.reducePair](lean/hidden/HiddenStructure.lean#L71) · theorem
- [PHYS437.HiddenStructure.allLags](lean/hidden/HiddenStructure.lean#L94) · theorem
- [PHYS437.HiddenStructure.actualLayout](lean/hidden/HiddenStructure.lean#L176) · theorem

### hidden-02

hidden · L1 · CHECKED · sublemma

Within each experiment, all matching-size probabilities agree.

[5.1](#item-5-1)

The finite lag, size-law and TV statements are checked in the cycle encoding. The passage to abstract graph automorphisms and all admissibility conventions is written separately.

- [PHYS437.HiddenStructure.cycleMembership](lean/hidden/HiddenStructure.lean#L239) · theorem
- [PHYS437.HiddenStructure.uniqueCycles](lean/hidden/HiddenStructure.lean#L244) · theorem
- [PHYS437.HiddenStructure.closedTrace](lean/hidden/HiddenStructure.lean#L280) · theorem
- [PHYS437.HiddenStructure.markedIdentity](lean/hidden/HiddenStructure.lean#L332) · theorem
- [PHYS437.HiddenStructure.withSize](lean/hidden/HiddenStructure.lean#L302) · theorem
- [PHYS437.HiddenStructure.coeffMass](lean/hidden/HiddenStructure.lean#L317) · theorem
- [PHYS437.HiddenStructure.emptyMass](lean/hidden/HiddenStructure.lean#L357) · theorem
- [PHYS437.HiddenStructure.positive](lean/hidden/HiddenStructure.lean#L336) · theorem
- [PHYS437.HiddenStructure.equalLaws](lean/hidden/HiddenStructure.lean#L352) · theorem

### hidden-03

hidden · L1 · CHECKED · sublemma

1152-edge multiplicities, dihedral exclusion and marked signs.

[5.1](#item-5-1)

The finite lag, size-law and TV statements are checked in the cycle encoding. The passage to abstract graph automorphisms and all admissibility conventions is written separately.

- [PHYS437.HiddenStructure.gainsAndCaps](lean/hidden/HiddenStructure.lean#L297) · theorem
- [PHYS437.HiddenStructure.balanced](lean/hidden/HiddenStructure.lean#L393) · theorem
- [PHYS437.HiddenStructure.noRelabeling](lean/hidden/HiddenStructure.lean#L384) · theorem
- [PHYS437.HiddenStructure.identified](lean/hidden/HiddenStructure.lean#L531) · theorem
- [PHYS437.HiddenStructure.scaleWeight](lean/hidden/HiddenStructure.lean#L541) · theorem
- [PHYS437.HiddenStructure.baselineScale](lean/hidden/HiddenStructure.lean#L593) · theorem
- [PHYS437.HiddenStructure.scaleCases](lean/hidden/HiddenStructure.lean#L590) · theorem
- [PHYS437.HiddenStructure.baseline](lean/hidden/HiddenStructure.lean#L576) · theorem
- [PHYS437.HiddenStructure.finiteSigns](lean/hidden/HiddenStructure.lean#L580) · theorem

### hidden-04

hidden · L1 · CHECKED · sublemma

The mean site TV gap lies between 27684702413 and 27684702414 times 10⁻¹⁵.

[5.1](#item-5-1)

The finite lag, size-law and TV statements are checked in the cycle encoding. The passage to abstract graph automorphisms and all admissibility conventions is written separately.

- [PHYS437.HiddenStructure.finiteDifference](lean/hidden/HiddenStructure.lean#L440) · theorem
- [PHYS437.HiddenStructure.signedTV](lean/hidden/HiddenStructure.lean#L606) · theorem
- [PHYS437.HiddenStructure.signedTotal](lean/hidden/HiddenStructure.lean#L616) · theorem
- [PHYS437.HiddenStructure.countMeans](lean/hidden/HiddenStructure.lean#L633) · theorem
- [PHYS437.HiddenStructure.commonTotal](lean/hidden/HiddenStructure.lean#L637) · theorem
- [PHYS437.HiddenStructure.fastScore](lean/hidden/HiddenStructure.lean#L649) · theorem
- [PHYS437.HiddenStructure.divideGap](lean/hidden/HiddenStructure.lean#L655) · theorem
- [PHYS437.HiddenStructure.scoreInterval](lean/hidden/HiddenStructure.lean#L674) · theorem
- [PHYS437.HiddenStructure.obstruction](lean/hidden/HiddenStructure.lean#L683) · theorem

### hidden-05

hidden · L1 · CHECKED · sublemma

Labelled TV identities and a single-distance leaf test.

[5.3](#item-5-3) · [5.5](#item-5-5)

The algebraic observation identity leaves the infinite chain and width analysis. One distance does not give the summed detector or global selection.

- [PHYS437.HiddenStructure.partnerIdentity](lean/hidden/HiddenStructure.lean#L736) · theorem
- [PHYS437.HiddenStructure.taggedIdentity](lean/hidden/HiddenStructure.lean#L729) · theorem
- [PHYS437.HiddenStructure.leafSum](lean/hidden/HiddenStructure.lean#L744) · theorem
- [PHYS437.HiddenStructure.complementaryPair](lean/hidden/HiddenStructure.lean#L752) · theorem

### hidden-06

hidden · L1 · CHECKED · sublemma

Local matching table and reflected bond coefficients.

[5.7](#item-5-7) · [5.8](#item-5-8)

Local table algebra leaves label normalization and finite and periodic comparisons. Full physical labels, interface estimates and global widths remain.

- [PHYS437.HiddenStructure.gadgetTable](lean/hidden/HiddenStructure.lean#L795) · theorem
- [PHYS437.HiddenStructure.columnTable](lean/hidden/HiddenStructure.lean#L804) · theorem
- [PHYS437.HiddenStructure.reflectedBond](lean/hidden/HiddenStructure.lean#L822) · theorem

### hidden-07

hidden · L1 · CHECKED · sublemma

Extended bond table, curvature and adjacent sign identities.

[5.12](#item-5-12)

A finite bond identity does not give tangency or global winners.

- [PHYS437.HiddenStructure.pathTable](lean/hidden/HiddenStructure.lean#L800) · theorem
- [PHYS437.HiddenStructure.extendedBond](lean/hidden/HiddenStructure.lean#L833) · theorem
- [PHYS437.HiddenStructure.curvature](lean/hidden/HiddenStructure.lean#L843) · theorem
- [PHYS437.HiddenStructure.adjacentSign](lean/hidden/HiddenStructure.lean#L849) · theorem

### transverse-01

transverse · L1 · CHECKED · sublemma

Five partial derivatives and high-activity sign tests.

[5.6](#item-5-6) · [5.14](#item-5-14)

The root derivatives cover only part of the marked reconstruction. Wall displacement, weak-coupling signs and selection require the graph estimates.

- [PHYS437.TransverseTests.odds](lean/transverse/TransverseTests.lean#L14) · theorem
- [PHYS437.TransverseTests.fixedQPartials](lean/transverse/TransverseTests.lean#L31) · theorem
- [PHYS437.TransverseTests.fixedAPartials](lean/transverse/TransverseTests.lean#L53) · theorem
- [PHYS437.TransverseTests.occupancySlope](lean/transverse/TransverseTests.lean#L81) · theorem
- [PHYS437.TransverseTests.numeratorSlope](lean/transverse/TransverseTests.lean#L86) · theorem
- [PHYS437.TransverseTests.decreasingHigh](lean/transverse/TransverseTests.lean#L99) · theorem
- [PHYS437.TransverseTests.decreasingRatio](lean/transverse/TransverseTests.lean#L108) · theorem
- [PHYS437.TransverseTests.speedSigns](lean/transverse/TransverseTests.lean#L123) · theorem

### transverse-02

transverse · L1 · CHECKED · sublemma

Adjacent deficits and charging on finite cycles given strict individual margins.

[5.13](#item-5-13)

Uniform power control, remote margins and the stationary limit are written steps.

- [PHYS437.TransverseTests.adjacentDeficits](lean/transverse/TransverseTests.lean#L217) · theorem
- [PHYS437.TransverseTests.cyclicMargin](lean/transverse/TransverseTests.lean#L224) · theorem

### transverse-03

transverse · L1 · CHECKED · sublemma

Edge and vacancy weights in finite column totals.

[5.16](#item-5-16) · [5.17](#item-5-17)

The observation identity does not imply physical rigidity or parity rates. Actual six-vertex realization and its limiting analysis are separate.

- [PHYS437.TransverseTests.cyclicTotal](lean/transverse/TransverseTests.lean#L199) · theorem
- [PHYS437.TransverseTests.pendant](lean/transverse/TransverseTests.lean#L209) · theorem

### transverse-04

transverse · L1 · CHECKED · sublemma

Seven tests, arbitrary finite closed walks and common quadratic scale loss.

[5.19](#item-5-19)

The seven-cycle reduction needs the spectral expansions, outside gaps and physical scale estimates.

- [PHYS437.TransverseTests.sevenIff](lean/transverse/TransverseTests.lean#L302) · theorem
- [PHYS437.TransverseTests.closedWalk](lean/transverse/TransverseTests.lean#L360) · theorem
- [PHYS437.TransverseTests.commonScale](lean/transverse/TransverseTests.lean#L316) · theorem

### transverse-05

transverse · L1 · CHECKED · sublemma

Reference threshold, two limiting slopes and next-order tests.

[5.20](#item-5-20) · [5.23](#item-5-23)

Reference slopes do not give a tuned graph or a global interval. Higher-order cancellation and physical selection do not follow from finite coefficients.

- [PHYS437.TransverseTests.threshold](lean/transverse/TransverseTests.lean#L143) · theorem
- [PHYS437.TransverseTests.rateRatio](lean/transverse/TransverseTests.lean#L166) · theorem
- [PHYS437.TransverseTests.limitingTests](lean/transverse/TransverseTests.lean#L329) · theorem
- [PHYS437.TransverseTests.nextOrder](lean/transverse/TransverseTests.lean#L378) · theorem
- [PHYS437.TransverseTests.thresholdSlope](lean/transverse/TransverseTests.lean#L385) · theorem

### transverse-06

transverse · L4 · NUMERICAL · external check

Finite counts and five fixed-scale comparisons by rational arithmetic.

[5.7](#item-5-7)

External calculation only. No additional Lean theorem.

No Lean declaration assigned.

### rates-01

rates · L1 · CHECKED · sublemma

Ordered spectral selector including equality and finite transfer.

[6.9](#item-6-9)

The selector and ideal loss table leave connected realization, joint retuning and stationary competitors.

- [PHYS437.PrescribedRates.path_eigen](lean/rates/PrescribedRates.lean#L17) · theorem
- [PHYS437.PrescribedRates.cell_ratio](lean/rates/PrescribedRates.lean#L30) · theorem
- [PHYS437.PrescribedRates.ordered_spectrum](lean/rates/PrescribedRates.lean#L46) · theorem
- [PHYS437.PrescribedRates.ordered_selector](lean/rates/PrescribedRates.lean#L424) · theorem
- [PHYS437.PrescribedRates.words_mul](lean/rates/PrescribedRates.lean#L84) · theorem
- [PHYS437.PrescribedRates.matching_transfer](lean/rates/PrescribedRates.lean#L92) · theorem

### rates-02

rates · L1 · CHECKED · sublemma

Positive private-leaf realization and tuning finite grades at zero coupling.

[6.9](#item-6-9)

The selector and ideal loss table leave connected realization, joint retuning and stationary competitors.

- [PHYS437.PrescribedRates.private_leaf](lean/rates/PrescribedRates.lean#L110) · theorem
- [PHYS437.PrescribedRates.ceiling_dimer](lean/rates/PrescribedRates.lean#L121) · theorem
- [PHYS437.PrescribedRates.lower_congr](lean/rates/PrescribedRates.lean#L146) · theorem
- [PHYS437.PrescribedRates.tune_grades](lean/rates/PrescribedRates.lean#L154) · theorem

### rates-03

rates · L1 · CHECKED · sublemma

Pure competition and widths for an ideal loss table.

[6.9](#item-6-9)

The selector and ideal loss table leave connected realization, joint retuning and stationary competitors.

- [PHYS437.PrescribedRates.adjacent](lean/rates/PrescribedRates.lean#L327) · theorem
- [PHYS437.PrescribedRates.crossing_width](lean/rates/PrescribedRates.lean#L336) · theorem
- [PHYS437.PrescribedRates.pure_interval](lean/rates/PrescribedRates.lean#L342) · theorem
- [PHYS437.PrescribedRates.curvature_pos](lean/rates/PrescribedRates.lean#L228) · theorem
- [PHYS437.PrescribedRates.paired_curvature](lean/rates/PrescribedRates.lean#L372) · theorem
- [PHYS437.PrescribedRates.ideal_limit](lean/rates/PrescribedRates.lean#L445) · theorem
- [PHYS437.PrescribedRates.ordered_curvature](lean/rates/PrescribedRates.lean#L492) · theorem
- [PHYS437.PrescribedRates.ideal_spacing](lean/rates/PrescribedRates.lean#L511) · theorem
- [PHYS437.PrescribedRates.rate_ratio](lean/rates/PrescribedRates.lean#L533) · theorem

### rates-04

rates · L1 · CHECKED · sublemma

Oriented width limit given the asymptotic errors.

[6.4](#item-6-4) · [6.9](#item-6-9)

The bare contrast does not prove the physical score reduction, global selection or width asymptotics. The selector and ideal loss table leave connected realization, joint retuning and stationary competitors.

- [PHYS437.PrescribedRates.width_limit](lean/rates/PrescribedRates.lean#L397) · theorem
- [PHYS437.PrescribedRates.oriented_width](lean/rates/PrescribedRates.lean#L540) · theorem

### rates-05

rates · L1 · CHECKED · sublemma

Choice of tail constants and a mixed-scale counterexample.

[6.9](#item-6-9) · [6.11](#item-6-11)

The selector and ideal loss table leave connected realization, joint retuning and stationary competitors. Only particular cancellations are checked. The strengthened realization remains open.

- [PHYS437.PrescribedRates.choose_tail](lean/rates/PrescribedRates.lean#L184) · theorem
- [PHYS437.PrescribedRates.mixed_counterexample](lean/rates/PrescribedRates.lean#L210) · theorem
- [PHYS437.PrescribedRates.two_blocks](lean/rates/PrescribedRates.lean#L243) · theorem
- [PHYS437.PrescribedRates.retained_cancellation](lean/rates/PrescribedRates.lean#L258) · theorem

### rates-06

rates · L1 · CHECKED · sublemma

Length-term cancellation and same-cell normalization.

[6.11](#item-6-11) · [6.12](#item-6-12)

Only particular cancellations are checked. The strengthened realization remains open. The contact formula leaves simultaneous physical tuning.

- [PHYS437.PrescribedRates.extensive_cancel](lean/rates/PrescribedRates.lean#L266) · theorem
- [PHYS437.PrescribedRates.wall_normalization](lean/rates/PrescribedRates.lean#L273) · theorem
- [PHYS437.PrescribedRates.projector_entries](lean/rates/PrescribedRates.lean#L284) · theorem
- [PHYS437.PrescribedRates.same_cell_contact](lean/rates/PrescribedRates.lean#L303) · theorem

### rings-01

rings · L1 · CHECKED · sublemma

Cycle sample space, positive normalization and three-state TV.

[4.1](#item-4-1)

The affine TV identity and periodic law do not give the spectral limit or converse realization.

- [PHYS437.RingOptimization.mass_nonneg](lean/rings/FiniteRing.lean#L54) · theorem
- [PHYS437.RingOptimization.Z_pos](lean/rings/FiniteRing.lean#L61) · theorem
- [PHYS437.RingOptimization.normalized](lean/rings/FiniteRing.lean#L65) · theorem
- [PHYS437.RingOptimization.probabilities_nonneg](lean/rings/FiniteRing.lean#L125) · theorem
- [PHYS437.RingOptimization.tv_zero_sum](lean/rings/FiniteRing.lean#L82) · theorem
- [PHYS437.RingOptimization.labeled_tv](lean/rings/FiniteRing.lean#L92) · theorem

### rings-02

rings · L1 · CHECKED · sublemma

Stationarity and means of the uniformly shifted periodic word.

[4.1](#item-4-1)

The affine TV identity and periodic law do not give the spectral limit or converse realization.

- [PHYS437.RingOptimization.orbit_one](lean/rings/FiniteRing.lean#L27) · theorem
- [PHYS437.RingOptimization.periodic_shift](lean/rings/FiniteRing.lean#L31) · theorem
- [PHYS437.RingOptimization.ringLaw_probability](lean/rings/FiniteRing.lean#L105) · theorem
- [PHYS437.RingOptimization.ringLaw_invariant](lean/rings/FiniteRing.lean#L112) · theorem

### rings-03

rings · L1 · CHECKED · sublemma

An affine rescaling multiplies the three-state TV by its slope.

[4.1](#item-4-1)

The affine TV identity and periodic law do not give the spectral limit or converse realization.

- [PHYS437.RingOptimization.tv_scaling](lean/rings/FiniteRing.lean#L137) · theorem

### rings-04

rings · L1 · CHECKED · sublemma

Unique boundary root and residual sign.

[4.3](#item-4-3)

The boundary equation alone does not classify optimal inputs.

- [PHYS437.RingOptimization.root_order](lean/rings/Boundary.lean#L23) · theorem
- [PHYS437.RingOptimization.root_unique](lean/rings/Boundary.lean#L35) · theorem
- [PHYS437.RingOptimization.numerator_strict](lean/rings/Boundary.lean#L48) · theorem
- [PHYS437.RingOptimization.critical_exists](lean/rings/Boundary.lean#L80) · theorem
- [PHYS437.RingOptimization.denominator_pos](lean/rings/Boundary.lean#L122) · theorem
- [PHYS437.RingOptimization.boundary_classification](lean/rings/Boundary.lean#L130) · theorem
- [PHYS437.RingOptimization.unique_boundary](lean/rings/Boundary.lean#L151) · theorem

### rings-05

rings · L1 · CHECKED · sublemma

Zero change frequency in an invariant law forces constant words almost surely.

[4.5](#item-4-5)

Zero changes must first be derived from optimality.

- [PHYS437.RingOptimization.zero_interface](lean/rings/Interfaces.lean#L22) · theorem

### rings-06

rings · L1 · CHECKED · sublemma

Cyclic recurrence bounds proportional to the number of changes.

[4.7](#item-4-7)

Derive the model recurrence and strict loss per unequal join, including sparse defects.

- [PHYS437.RingOptimization.sparse_error](lean/rings/Interfaces.lean#L46) · theorem

### rings-07

rings · L1 · CHECKED · sublemma

Positivity of the width factor for positive ordered odds.

[4.8](#item-4-8)

Widths and global competition need the full remainder estimate.

- [PHYS437.RingOptimization.quadratic_pos](lean/rings/Interfaces.lean#L69) · theorem
- [PHYS437.RingOptimization.gamma_pos](lean/rings/Interfaces.lean#L81) · theorem

### rings-08

rings · L1 · CHECKED · sublemma

Spacing d gives primitive period d for odd d and 2d for even d.

[4.8](#item-4-8) · [4.12](#item-4-12)

Widths and global competition need the full remainder estimate. The pure comparisons leave other spacings, noncomplementary, mixed and variable-scale competitors. See the separate finite certificate.

- [PHYS437.RingOptimization.wall_step](lean/rings/Interfaces.lean#L98) · theorem
- [PHYS437.RingOptimization.primitive_period](lean/rings/Interfaces.lean#L126) · theorem
- [PHYS437.RingOptimization.walls_realized](lean/rings/Interfaces.lean#L163) · theorem

### stability-01

stability · L1 · CHECKED · sublemma

Four rational edge tables have simple connected lifts and positive bounded weights.

[6.3](#item-6-3)

Four graph tables and selected fast centres cover a subset of the seven constructions.

- [PHYS437.InteriorStability.ordered_pair](lean/stability/InteriorStability.lean#L45) · theorem
- [PHYS437.InteriorStability.coeff_bounds](lean/stability/InteriorStability.lean#L60) · theorem
- [PHYS437.InteriorStability.certify_sound](lean/stability/InteriorStability.lean#L166) · theorem
- [PHYS437.InteriorStability.g106_certificate](lean/stability/InteriorStability.lean#L656) · theorem
- [PHYS437.InteriorStability.g106_260_certificate](lean/stability/InteriorStability.lean#L899) · theorem
- [PHYS437.InteriorStability.g126_certificate](lean/stability/InteriorStability.lean#L1190) · theorem
- [PHYS437.InteriorStability.g50_certificate](lean/stability/InteriorStability.lean#L1301) · theorem
- [PHYS437.InteriorStability.strip106](lean/stability/InteriorStability.lean#L1372) · theorem
- [PHYS437.InteriorStability.strip106_second](lean/stability/InteriorStability.lean#L1381) · theorem
- [PHYS437.InteriorStability.strip126](lean/stability/InteriorStability.lean#L1375) · theorem
- [PHYS437.InteriorStability.strip50](lean/stability/InteriorStability.lean#L1378) · theorem
- [PHYS437.InteriorStability.fixed_topology](lean/stability/InteriorStability.lean#L1384) · theorem

### stability-02

stability · L1 · CHECKED · sublemma

Finite transfer equals the product on compatible concatenated blocks.

[6.1](#item-6-1) · [6.3](#item-6-3)

The finite product identity leaves contraction and stationary comparison. Four graph tables and selected fast centres cover a subset of the seven constructions.

- [PHYS437.InteriorStability.matching_join](lean/stability/InteriorStability.lean#L196) · theorem
- [PHYS437.InteriorStability.matching_transfer](lean/stability/InteriorStability.lean#L242) · theorem

### stability-03

stability · L1 · CHECKED · sublemma

Fast-centre coefficients reconstructed from three positive-base tables.

[6.3](#item-6-3)

Four graph tables and selected fast centres cover a subset of the seven constructions.

- [PHYS437.InteriorStability.fast106](lean/stability/InteriorStability.lean#L1351) · theorem
- [PHYS437.InteriorStability.fast106_second](lean/stability/InteriorStability.lean#L1354) · theorem
- [PHYS437.InteriorStability.fast126](lean/stability/InteriorStability.lean#L1357) · theorem
- [PHYS437.InteriorStability.parameter_unique](lean/stability/InteriorStability.lean#L1360) · theorem

### stability-04

stability · L1 · CHECKED · sublemma

Bare unit-drive contrast increases, with candidate log ratio 12.

[6.4](#item-6-4)

The bare contrast does not prove the physical score reduction, global selection or width asymptotics.

- [PHYS437.InteriorStability.ceiling_contrast](lean/stability/InteriorStability.lean#L254) · theorem
- [PHYS437.InteriorStability.thresholds](lean/stability/InteriorStability.lean#L306) · theorem
- [PHYS437.InteriorStability.rate_values](lean/stability/InteriorStability.lean#L318) · theorem

### stability-05

stability · L1 · CHECKED · sublemma

Bare drive-four optimum at 1/(4√q) and candidate ratios m/13.

[6.4](#item-6-4)

The bare contrast does not prove the physical score reduction, global selection or width asymptotics.

- [PHYS437.InteriorStability.scale_square](lean/stability/InteriorStability.lean#L264) · theorem
- [PHYS437.InteriorStability.unique_interior](lean/stability/InteriorStability.lean#L273) · theorem
- [PHYS437.InteriorStability.thresholds](lean/stability/InteriorStability.lean#L306) · theorem
- [PHYS437.InteriorStability.rate_formula](lean/stability/InteriorStability.lean#L312) · theorem
- [PHYS437.InteriorStability.rate_values](lean/stability/InteriorStability.lean#L318) · theorem

### stability-06

stability · L1 · CHECKED · sublemma

Upper and lower radius hypotheses imply the logarithmic decay rate.

[6.8](#item-6-8)

Both failure and stability estimates must be established for the actual optimized predicates.

- [PHYS437.InteriorStability.radius_bounds](lean/stability/InteriorStability.lean#L346) · theorem
- [PHYS437.InteriorStability.log_squeeze](lean/stability/InteriorStability.lean#L357) · theorem
- [PHYS437.InteriorStability.radius_limit](lean/stability/InteriorStability.lean#L399) · theorem

### rays-01

rays · L1 · CHECKED · sublemma

Unique periodic ray and finite matrix recurrence.

[4.10](#item-4-10)

Individual crossings have existence brackets. Uniqueness and exclusions require more.

- [PHYS437.EarlyPhases.ray_exists](lean/rays/Rays.lean#L35) · theorem
- [PHYS437.EarlyPhases.ray_unique](lean/rays/Rays.lean#L77) · theorem
- [PHYS437.EarlyPhases.power_action](lean/rays/Transfer.lean#L12) · theorem
- [PHYS437.EarlyPhases.transfer_ray](lean/rays/Transfer.lean#L20) · theorem
- [PHYS437.EarlyPhases.periodic_eigenvector](lean/rays/Transfer.lean#L37) · theorem
- [PHYS437.EarlyPhases.shifted_edge](lean/rays/Transfer.lean#L45) · theorem

### rays-02

rays · L1 · CHECKED · sublemma

Unique Q(1) in the stated bracket.

[4.10](#item-4-10)

Individual crossings have existence brackets. Uniqueness and exclusions require more.

- [PHYS437.EarlyPhases.threshold_reduce](lean/rays/Threshold.lean#L46) · theorem
- [PHYS437.EarlyPhases.threshold_lift](lean/rays/Threshold.lean#L69) · theorem
- [PHYS437.EarlyPhases.threshold_unique](lean/rays/Threshold.lean#L88) · theorem

### rays-03

rays · L1 · CHECKED · sublemma

Continuous periodic scores and existence of five bracketed crossings.

[4.10](#item-4-10)

Individual crossings have existence brackets. Uniqueness and exclusions require more.

- [PHYS437.EarlyPhases.score_cont](lean/rays/Crossings.lean#L80) · theorem
- [PHYS437.EarlyPhases.crossing](lean/rays/Crossings.lean#L89) · theorem
- [PHYS437.EarlyPhases.signs35](lean/rays/Tests.lean#L45) · theorem
- [PHYS437.EarlyPhases.signs57](lean/rays/Tests.lean#L51) · theorem
- [PHYS437.EarlyPhases.signs78](lean/rays/Tests.lean#L57) · theorem
- [PHYS437.EarlyPhases.signs89](lean/rays/Tests.lean#L63) · theorem
- [PHYS437.EarlyPhases.signs79](lean/rays/Tests.lean#L69) · theorem
- [PHYS437.EarlyPhases.cross35](lean/rays/Crossings.lean#L104) · theorem
- [PHYS437.EarlyPhases.cross57](lean/rays/Crossings.lean#L109) · theorem
- [PHYS437.EarlyPhases.cross78](lean/rays/Crossings.lean#L114) · theorem
- [PHYS437.EarlyPhases.cross89](lean/rays/Crossings.lean#L119) · theorem
- [PHYS437.EarlyPhases.cross79](lean/rays/Crossings.lean#L124) · theorem
- [PHYS437.EarlyPhases.cross79_outside](lean/rays/EarlyPhases.lean#L25) · theorem

### rays-04

rays · L1 · CHECKED · sublemma

Pure spacing 8 beats 7 and 9 on the narrow band and has period 16.

[4.12](#item-4-12)

The pure comparisons leave other spacings, noncomplementary, mixed and variable-scale competitors. See the separate finite certificate.

- [PHYS437.EarlyPhases.narrow](lean/rays/Tests.lean#L8) · theorem
- [PHYS437.EarlyPhases.center](lean/rays/Tests.lean#L17) · theorem
- [PHYS437.EarlyPhases.period_eight](lean/rays/Rays.lean#L115) · theorem
- [PHYS437.EarlyPhases.tv_cap](lean/rays/Rays.lean#L121) · theorem

### rays-05

rays · L1 · CHECKED · sublemma

Two closed intervals cover the restricted domain and two pure crossings exist.

[4.10](#item-4-10) · [4.14](#item-4-14)

Interval splitting and scalar crossings only. This is supporting context for the proposed cover.

- [PHYS437.EarlyPhases.eight_boxes](lean/rays/EarlyPhases.lean#L19) · theorem
- [PHYS437.EarlyPhases.cross35](lean/rays/Crossings.lean#L104) · theorem
- [PHYS437.EarlyPhases.cross57](lean/rays/Crossings.lean#L109) · theorem

### rays-06

rays · L1 · CHECKED · sublemma

Enclosure soundness and splitting for periodic comparisons.

[4.10](#item-4-10) · [4.14](#item-4-14)

Individual crossings have existence brackets. Uniqueness and exclusions require more. Interval splitting does not construct global potentials or certify the proposed broad cover.

- [PHYS437.EarlyPhases.Box.ratio_ok](lean/rays/Bounds.lean#L40) · theorem
- [PHYS437.EarlyPhases.Box.gap_ok](lean/rays/Bounds.lean#L66) · theorem
- [PHYS437.EarlyPhases.rayBox_ok](lean/rays/Cells.lean#L39) · theorem
- [PHYS437.EarlyPhases.start_ok](lean/rays/Cells.lean#L45) · theorem
- [PHYS437.EarlyPhases.pairBox_ok](lean/rays/Cells.lean#L54) · theorem
- [PHYS437.EarlyPhases.totBox_ok](lean/rays/Cells.lean#L62) · theorem
- [PHYS437.EarlyPhases.enclose_ok](lean/rays/Cells.lean#L75) · theorem
- [PHYS437.EarlyPhases.wins_ok](lean/rays/Cells.lean#L90) · theorem
- [PHYS437.EarlyPhases.sample](lean/rays/Cells.lean#L108) · theorem
- [PHYS437.EarlyPhases.split_closed](lean/rays/EarlyPhases.lean#L8) · theorem

### obstructions-01

obstructions · L1 · CHECKED · sublemma

Nested global requirements and transverse change of sign.

[6.16](#item-6-16)

P1 implies L only with the three component inputs. General L and unrestricted P1 through P3 remain open.

- [PHYS437.StationaryObstructions.p3_to_p2](lean/obstructions/StationaryObstructions.lean#L251) · theorem
- [PHYS437.StationaryObstructions.p2_to_p1](lean/obstructions/StationaryObstructions.lean#L255) · theorem
- [PHYS437.StationaryObstructions.threshold_crossing](lean/obstructions/StationaryObstructions.lean#L259) · theorem

### obstructions-02

obstructions · L2 · IMPLICATION_CHECKED · conditional implication

H1–H3 give the implication from P1 to L.

[6.14](#item-6-14) · [6.16](#item-6-16)

Supply regularity and support from the actual strip. P1 implies L only with the three component inputs. General L and unrestricted P1 through P3 remain open.

Inputs · [obstructions.H1](lean/ASSUMPTIONS.md), [obstructions.H2](lean/ASSUMPTIONS.md), [obstructions.H3](lean/ASSUMPTIONS.md)

- [PHYS437.StationaryObstructions.active_sandwich](lean/obstructions/StationaryObstructions.lean#L266) · theorem
- [PHYS437.StationaryObstructions.accumulating_contact](lean/obstructions/StationaryObstructions.lean#L321) · theorem
- [PHYS437.StationaryObstructions.global_local](lean/obstructions/StationaryObstructions.lean#L336) · theorem
- [PHYS437.StationaryObstructions.p1_to_local](lean/obstructions/StationaryObstructions.lean#L364) · theorem
- [PHYS437.StationaryObstructions.testScores_inputs](lean/obstructions/StationaryObstructions.lean#L505) · theorem
- [PHYS437.StationaryObstructions.testScores_threshold](lean/obstructions/StationaryObstructions.lean#L525) · theorem

### obstructions-03

obstructions · L1 · CHECKED · sublemma

Direct private rows imply countable fibres and exclude an open ball.

[6.18](#item-6-18)

Derive the direct rows and justify projection for shared components.

- [PHYS437.StationaryObstructions.directPoly_ne_zero](lean/obstructions/StationaryObstructions.lean#L34) · theorem
- [PHYS437.StationaryObstructions.direct_eliminate](lean/obstructions/StationaryObstructions.lean#L49) · theorem
- [PHYS437.StationaryObstructions.direct_log_countable](lean/obstructions/StationaryObstructions.lean#L77) · theorem
- [PHYS437.StationaryObstructions.direct_private_no_ball](lean/obstructions/StationaryObstructions.lean#L100) · theorem

### obstructions-04

obstructions · L1 · CHECKED · sublemma

Shared endpoint contradiction, path and rail algebra.

[6.18](#item-6-18) · [6.22](#item-6-22) · [6.23](#item-6-23)

Derive the direct rows and justify projection for shared components. The fibre identity leaves analytic elimination and physical sign pairing. The overlap and slope assumptions remain to be obtained from the transfer.

- [PHYS437.StationaryObstructions.exceptional_end_parity](lean/obstructions/StationaryObstructions.lean#L424) · theorem
- [PHYS437.StationaryObstructions.shared_terminal_contradiction](lean/obstructions/StationaryObstructions.lean#L429) · theorem
- [PHYS437.StationaryObstructions.path_fiber_unique](lean/obstructions/StationaryObstructions.lean#L439) · theorem
- [PHYS437.StationaryObstructions.path_pair_negative](lean/obstructions/StationaryObstructions.lean#L455) · theorem
- [PHYS437.StationaryObstructions.rail_decrease](lean/obstructions/StationaryObstructions.lean#L478) · theorem
- [PHYS437.StationaryObstructions.rail_positive](lean/obstructions/StationaryObstructions.lean#L487) · theorem

### obstructions-05

obstructions · L1 · CHECKED · sublemma

Analytic exclusion and microscopic exchange identities.

[6.21](#item-6-21) · [6.24](#item-6-24)

The finite exchange identity leaves the conditional limit. Nonzero coefficients and generic rank must be supplied.

- [PHYS437.StationaryObstructions.analytic_table_exclusion](lean/obstructions/StationaryObstructions.lean#L372) · theorem
- [PHYS437.StationaryObstructions.exchange_products](lean/obstructions/StationaryObstructions.lean#L399) · theorem
- [PHYS437.StationaryObstructions.tuned_diagonal](lean/obstructions/StationaryObstructions.lean#L409) · theorem

### obstructions-06

obstructions · L1 · CHECKED · sublemma

Characteristic-two response at fixed levels and reflection cancellation.

[6.25](#item-6-25) · [6.29](#item-6-29)

Good reduction and the nonvanishing denominators still require verification. The fixed-level cancellation excludes neither moving-level terms nor failed reduction.

- [PHYS437.StationaryObstructions.fixed_level_factor](lean/obstructions/StationaryObstructions.lean#L123) · theorem
- [PHYS437.StationaryObstructions.fixed_level_iff](lean/obstructions/StationaryObstructions.lean#L130) · theorem
- [PHYS437.StationaryObstructions.fixed_level_center](lean/obstructions/StationaryObstructions.lean#L139) · theorem
- [PHYS437.StationaryObstructions.reflection_pair](lean/obstructions/StationaryObstructions.lean#L159) · theorem
- [PHYS437.StationaryObstructions.centered_seams](lean/obstructions/StationaryObstructions.lean#L167) · theorem
- [PHYS437.StationaryObstructions.vanished_row_off_center](lean/obstructions/StationaryObstructions.lean#L145) · theorem
- [PHYS437.StationaryObstructions.reflection_exception](lean/obstructions/StationaryObstructions.lean#L605) · theorem

### obstructions-07

obstructions · L1 · CHECKED · sublemma

One-slot annihilator, gate conjugation and contraction of an eigenline.

[6.28](#item-6-28) · [6.30](#item-6-30)

The one-slot computation does not establish the general rank conditions. General eigenline regularity and repeated-parameter summation remain.

- [PHYS437.StationaryObstructions.one_slot_annihilator](lean/obstructions/StationaryObstructions.lean#L539) · theorem
- [PHYS437.StationaryObstructions.annihilator_nonzero](lean/obstructions/StationaryObstructions.lean#L560) · theorem
- [PHYS437.StationaryObstructions.gate_involution](lean/obstructions/StationaryObstructions.lean#L573) · theorem
- [PHYS437.StationaryObstructions.gate_conjugation](lean/obstructions/StationaryObstructions.lean#L578) · theorem
- [PHYS437.StationaryObstructions.contraction_transport](lean/obstructions/StationaryObstructions.lean#L591) · theorem

### obstructions-08

obstructions · L4 · REPRODUCED · external check

External five-cell enumeration and parity control.

[6.29](#item-6-29)

Related example without an identical numbered statement. External calculation only. No additional Lean theorem.

No Lean declaration assigned.
