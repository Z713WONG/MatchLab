# Results and individual notes

[Home](README.md) · [Combined volume](pdf/volume.pdf) · [Proof coverage](FORMALIZATION.md) · [Calculations](CHECKS.md)

Choose a note below. Each page number opens the statement and its argument. TeX links lead to the shared source. A check can cover one input or calculation. Read the scope alongside the Lean label.

[1](#note-1) · [2](#note-2) · [3](#note-3) · [4](#note-4) · [5](#note-5) · [6](#note-6) · [7](#note-7) · [8](#note-8) · [9](#note-9) · [10](#note-10) · [11](#note-11) · [12](#note-12) · [13](#note-13) · [14](#note-14) · [15](#note-15)

## Note 1

[Identical count laws and a sharp edge discrepancy](pdf/01.pdf) · [All notes](#results-and-individual-notes)

Positive matching weights on labelled finite simple graphs. For sharpness keep both parameters fixed and take the length limits in the indicated order.

<a id="item-1-1"></a>

### Item 1.1

**Lemma · Trace interchange**

For two 2 × 2 matrices over a commutative ring, equal traces and determinants make the trace of every binary word invariant under exchange.

[Note p. 1](pdf/01.pdf#page=1) · [Volume p. 2](pdf/volume.pdf#page=2) · [TeX L22](notes/01.tex#L22) · [Lean exact](FORMALIZATION.md#item-1-1)

<a id="item-1-2"></a>

### Item 1.2

**Example · A twenty-edge experiment**

With weights 2 and 3 interchanged on a 20-cycle, the count distribution stays fixed while the occupancy of edge 10 rises by 934/3763.

[Note p. 1](pdf/01.pdf#page=1) · [Volume p. 2](pdf/volume.pdf#page=2) · [TeX L34](notes/01.tex#L34) · [Lean partial](FORMALIZATION.md#item-1-2) · [check.py](check.py)

Uses [1.1](#item-1-1)

<a id="item-1-3"></a>

### Item 1.3

**Lemma · Deletion inequalities**

[Note p. 2](pdf/01.pdf#page=2) · [Volume p. 3](pdf/volume.pdf#page=3) · [TeX L63](notes/01.tex#L63) · [Lean partial](FORMALIZATION.md#item-1-3)

<a id="item-1-4"></a>

### Item 1.4

**Theorem · Strict bound on every edge**

Under the incident budgets and gain constraints, every labelled edge has an absolute occupancy change strictly below J.

[Note p. 2](pdf/01.pdf#page=2) · [Volume p. 3](pdf/volume.pdf#page=3) · [TeX L86](notes/01.tex#L86) · [Lean exact](FORMALIZATION.md#item-1-4)

Uses [1.3](#item-1-3)

<a id="item-1-5"></a>

### Item 1.5

**Theorem · Sharpness at fixed parameters**

At fixed B and q the strict bound is approached along a family. The formal implication needs both convergence inputs.

[Note p. 3](pdf/01.pdf#page=3) · [Volume p. 4](pdf/volume.pdf#page=4) · [TeX L128](notes/01.tex#L128) · [Lean conditional](FORMALIZATION.md#item-1-5)

Uses [1.1](#item-1-1),[1.2](#item-1-2),[1.4](#item-1-4)

## Note 2

[When a strengthening bond loses occupancy](pdf/02.pdf) · [All notes](#results-and-individual-notes)

Positive sector totals where divided. In the product model use fixed gains on a common support. The budget optimum has a small-parameter restriction.

<a id="item-2-1"></a>

### Item 2.1

**Proposition · Sector tests and a common witness**

[Note p. 1](pdf/02.pdf#page=1) · [Volume p. 5](pdf/volume.pdf#page=5) · [TeX L4](notes/02.tex#L4) · [Lean partial](FORMALIZATION.md#item-2-1)

<a id="item-2-2"></a>

### Item 2.2

**Lemma · One common activity marker**

[Note p. 1](pdf/02.pdf#page=1) · [Volume p. 5](pdf/volume.pdf#page=5) · [TeX L20](notes/02.tex#L20) · [Lean uncovered](FORMALIZATION.md#item-2-2)

<a id="item-2-3"></a>

### Item 2.3

**Theorem · The complete odds interval**

With fixed positive gains the odds multiplier fills the open interval between the extreme alternating ratios, or a singleton when they agree. The initial occupancy can be prescribed in (0,1).

[Note p. 2](pdf/02.pdf#page=2) · [Volume p. 6](pdf/volume.pdf#page=6) · [TeX L37](notes/02.tex#L37) · [Lean exact](FORMALIZATION.md#item-2-3)

<a id="item-2-4"></a>

### Item 2.4

**Corollary · Uniform amplification and capacity**

[Note p. 2](pdf/02.pdf#page=2) · [Volume p. 6](pdf/volume.pdf#page=6) · [TeX L55](notes/02.tex#L55) · [Lean partial](FORMALIZATION.md#item-2-4)

Uses [2.3](#item-2-3)

<a id="item-2-5"></a>

### Item 2.5

**Theorem · Joint feasibility**

Suppose all gains exceed one. A single baseline can lower the marked occupancy while raising the mean count and the probability of a nonempty matching exactly when the minimum alternating gain ratio L is below one.

[Note p. 3](pdf/02.pdf#page=3) · [Volume p. 7](pdf/volume.pdf#page=7) · [TeX L66](notes/02.tex#L66) · [Lean exact](FORMALIZATION.md#item-2-5) · [check.py](check.py)

Uses [2.3](#item-2-3)

<a id="item-2-6"></a>

### Item 2.6

**Proposition · Remote switches**

[Note p. 3](pdf/02.pdf#page=3) · [Volume p. 7](pdf/volume.pdf#page=7) · [TeX L78](notes/02.tex#L78) · [Lean uncovered](FORMALIZATION.md#item-2-6)

Uses [2.3](#item-2-3)

<a id="item-2-7"></a>

### Item 2.7

**Theorem · Sharp linear coefficients**

[Note p. 3](pdf/02.pdf#page=3) · [Volume p. 7](pdf/volume.pdf#page=7) · [TeX L88](notes/02.tex#L88) · [Lean uncovered](FORMALIZATION.md#item-2-7)

<a id="item-2-8"></a>

### Item 2.8

**Theorem · A finite one-treatment optimum**

The budget optimum uses the stated small-q restriction.

[Note p. 4](pdf/02.pdf#page=4) · [Volume p. 8](pdf/volume.pdf#page=8) · [TeX L105](notes/02.tex#L105) · [Lean partial](FORMALIZATION.md#item-2-8)

Uses [1.4](#item-1-4)

## Note 3

[Partner redistribution on finite networks](pdf/03.pdf) · [All notes](#results-and-individual-notes)

Compare partner laws including vacancy. Keep edge identities fixed. Separate the site maximum, spatial mean, finite budgets and scaling limits.

<a id="item-3-1"></a>

### Item 3.1

**Example · Six vertices without a common rotation**

[Note p. 1](pdf/03.pdf#page=1) · [Volume p. 9](pdf/volume.pdf#page=9) · [TeX L11](notes/03.tex#L11) · [Lean uncovered](FORMALIZATION.md#item-3-1) · [check.py](check.py)

<a id="item-3-2"></a>

### Item 3.2

**Lemma · Directional control**

[Note p. 1](pdf/03.pdf#page=1) · [Volume p. 9](pdf/volume.pdf#page=9) · [TeX L27](notes/03.tex#L27) · [Lean uncovered](FORMALIZATION.md#item-3-2)

Uses [1.3](#item-1-3),[2.3](#item-2-3)

<a id="item-3-3"></a>

### Item 3.3

**Theorem · Nonlinear limits**

[Note p. 2](pdf/03.pdf#page=2) · [Volume p. 10](pdf/volume.pdf#page=10) · [TeX L52](notes/03.tex#L52) · [Lean uncovered](FORMALIZATION.md#item-3-3)

Uses [1.5](#item-1-5),[2.4](#item-2-4),[3.2](#item-3-2)

<a id="item-3-4"></a>

### Item 3.4

**Theorem · The interface alternative**

[Note p. 2](pdf/03.pdf#page=2) · [Volume p. 10](pdf/volume.pdf#page=10) · [TeX L84](notes/03.tex#L84) · [Lean uncovered](FORMALIZATION.md#item-3-4)

Uses [1.4](#item-1-4),[1.5](#item-1-5)

<a id="item-3-5"></a>

### Item 3.5

**Theorem · A graph beating every two-level even ring**

[Note p. 3](pdf/03.pdf#page=3) · [Volume p. 11](pdf/volume.pdf#page=11) · [TeX L107](notes/03.tex#L107) · [Lean uncovered](FORMALIZATION.md#item-3-5) · [ring_bound.py](ring_bound.py) · [comparisons.py](comparisons.py)

Uses [3.4](#item-3-4)

<a id="item-3-6"></a>

### Item 3.6

**Theorem · Two bounds under a mismatch floor**

[Note p. 4](pdf/03.pdf#page=4) · [Volume p. 12](pdf/volume.pdf#page=12) · [TeX L138](notes/03.tex#L138) · [Lean uncovered](FORMALIZATION.md#item-3-6)

Uses [3.2](#item-3-2),[3.3](#item-3-3),[3.4](#item-3-4),[1.1](#item-1-1)

<a id="item-3-7"></a>

### Item 3.7

**Corollary · Trivial automorphisms**

[Note p. 5](pdf/03.pdf#page=5) · [Volume p. 13](pdf/volume.pdf#page=13) · [TeX L169](notes/03.tex#L169) · [Lean uncovered](FORMALIZATION.md#item-3-7)

Uses [3.5](#item-3-5),[3.6](#item-3-6)

## Note 4

[Optimal partner patterns on a cycle](pdf/04.pdf) · [All notes](#results-and-individual-notes)

Binary cycles with the specified pairing, scale and junction rules. The pure-spacing comparisons, restricted words and full optimizations have different domains.

<a id="item-4-1"></a>

### Item 4.1

**Theorem · Finite supremum and effective approximation**

[Note p. 1](pdf/04.pdf#page=1) · [Volume p. 14](pdf/volume.pdf#page=14) · [TeX L11](notes/04.tex#L11) · [Lean partial](FORMALIZATION.md#item-4-1)

Uses [4.4](#item-4-4) (attainment limit only)

<a id="item-4-2"></a>

### Item 4.2

**Lemma · A local potential and its equality cases**

[Note p. 2](pdf/04.pdf#page=2) · [Volume p. 15](pdf/volume.pdf#page=15) · [TeX L64](notes/04.tex#L64) · [Lean uncovered](FORMALIZATION.md#item-4-2) · [corners.py](certificates/corners.py)

Uses [4.1](#item-4-1) (line definitions only)

<a id="item-4-3"></a>

### Item 4.3

**Theorem · Value above the threshold and strict improvement below**

[Note p. 3](pdf/04.pdf#page=3) · [Volume p. 16](pdf/volume.pdf#page=16) · [TeX L103](notes/04.tex#L103) · [Lean partial](FORMALIZATION.md#item-4-3)

Uses [4.2](#item-4-2),[4.6](#item-4-6)

<a id="item-4-4"></a>

### Item 4.4

**Proposition · Strict realization by cyclic words**

[Note p. 3](pdf/04.pdf#page=3) · [Volume p. 16](pdf/volume.pdf#page=16) · [TeX L127](notes/04.tex#L127) · [Lean uncovered](FORMALIZATION.md#item-4-4)

Uses [4.1](#item-4-1) (upper part),[4.3](#item-4-3)

<a id="item-4-5"></a>

### Item 4.5

**Lemma · Rigidity near the threshold**

[Note p. 5](pdf/04.pdf#page=5) · [Volume p. 18](pdf/volume.pdf#page=18) · [TeX L175](notes/04.tex#L175) · [Lean partial](FORMALIZATION.md#item-4-5)

Uses [4.1](#item-4-1) (compactness),[4.2](#item-4-2),[4.3](#item-4-3)

<a id="item-4-6"></a>

### Item 4.6

**Lemma · Gap and midpoint expansion**

[Note p. 5](pdf/04.pdf#page=5) · [Volume p. 18](pdf/volume.pdf#page=18) · [TeX L188](notes/04.tex#L188) · [Lean uncovered](FORMALIZATION.md#item-4-6)

Uses [4.1](#item-4-1) (ray formula)

<a id="item-4-7"></a>

### Item 4.7

**Lemma · Loss at a change of spacing**

[Note p. 6](pdf/04.pdf#page=6) · [Volume p. 19](pdf/volume.pdf#page=19) · [TeX L240](notes/04.tex#L240) · [Lean partial](FORMALIZATION.md#item-4-7)

Uses [4.6](#item-4-6)

<a id="item-4-8"></a>

### Item 4.8

**Theorem · Successive spacings and widths**

[Note p. 7](pdf/04.pdf#page=7) · [Volume p. 20](pdf/volume.pdf#page=20) · [TeX L292](notes/04.tex#L292) · [Lean partial](FORMALIZATION.md#item-4-8)

Uses [4.5](#item-4-5),[4.6](#item-4-6),[4.7](#item-4-7)

<a id="item-4-9"></a>

### Item 4.9

**Proposition · Sharp adjacent threshold**

[Note p. 8](pdf/04.pdf#page=8) · [Volume p. 21](pdf/volume.pdf#page=21) · [TeX L329](notes/04.tex#L329) · [Lean uncovered](FORMALIZATION.md#item-4-9) · [corners.py](certificates/corners.py)

Uses [4.1](#item-4-1) (finite correction),[4.2](#item-4-2),[4.4](#item-4-4)

<a id="item-4-10"></a>

### Item 4.10

**Calculation · Scalar comparisons at unit ceiling**

[Note p. 9](pdf/04.pdf#page=9) · [Volume p. 22](pdf/volume.pdf#page=22) · [TeX L354](notes/04.tex#L354) · [Lean partial](FORMALIZATION.md#item-4-10) · [scalar.py](certificates/scalar.py)

Uses [4.1](#item-4-1),[4.2](#item-4-2) (threshold definition)

<a id="item-4-11"></a>

### Item 4.11

**Theorem · Three closed rectangles**

[Note p. 9](pdf/04.pdf#page=9) · [Volume p. 22](pdf/volume.pdf#page=22) · [TeX L370](notes/04.tex#L370) · [Lean uncovered](FORMALIZATION.md#item-4-11) · [rectangles.py](certificates/rectangles.py)

Uses [4.1](#item-4-1)

<a id="item-4-12"></a>

### Item 4.12

**Theorem · A globally optimal even spacing**

For B = 1 and |q − .182598| ≤ 10⁻⁹, spacing eight wins globally. The potential certificate does more than compare three pure spacings.

[Note p. 10](pdf/04.pdf#page=10) · [Volume p. 23](pdf/volume.pdf#page=23) · [TeX L401](notes/04.tex#L401) · [Lean partial](FORMALIZATION.md#item-4-12) · [eight.py](certificates/eight.py)

Uses [4.1](#item-4-1),[4.10](#item-4-10),[4.11](#item-4-11) (method)

<a id="item-4-13"></a>

### Item 4.13

**Proposition · Restricted comparison across the neighboring crossings**

The interface bound uses complementary inputs at scale one and gaps 7, 8 or 9. Its parameter range gives no wider global certificate.

[Note p. 11](pdf/04.pdf#page=11) · [Volume p. 24](pdf/volume.pdf#page=24) · [TeX L418](notes/04.tex#L418) · [Lean uncovered](FORMALIZATION.md#item-4-13) · [interfaces.mjs](certificates/interfaces.mjs)

Uses [4.1](#item-4-1) (ray formula)

<a id="item-4-14"></a>

### Item 4.14

**Proposition · Two-resolution certificate criterion**

A convex chord bounds the largest affine cost. The broad comparison still needs potential tables and a proof across the uncovered intervals.

[Note p. 11](pdf/04.pdf#page=11) · [Volume p. 24](pdf/volume.pdf#page=24) · [TeX L436](notes/04.tex#L436) · [Lean partial](FORMALIZATION.md#item-4-14) · [bounds.py](certificates/bounds.py)

Uses [4.1](#item-4-1),[4.11](#item-4-11),[4.12](#item-4-12) (methods only)

## Note 5

[Pair data, observed labels and cancellation](pdf/05.pdf) · [All notes](#results-and-individual-notes)

Fix the observed labels and transfer convention in each construction. Check rigidity, derivative and active-mode assumptions before applying a width test.

<a id="item-5-1"></a>

### Item 5.1

**Theorem · Two strict experiments with identical pair tables**

At B = 1 and q = .195, two pairs on 1,152 edges have identical input pair tables at every lag. The difference in mean site total variation lies in [27684702413, 27684702414] × 10⁻¹⁵.

[Note p. 1](pdf/05.pdf#page=1) · [Volume p. 26](pdf/volume.pdf#page=26) · [TeX L9](notes/05.tex#L9) · [Lean partial](FORMALIZATION.md#item-5-1) · [homometry.py](certificates/homometry.py)

Uses [4.4](#item-4-4)

<a id="item-5-2"></a>

### Item 5.2

**Calculation · A twelve-letter bulk comparison**

[Note p. 1](pdf/05.pdf#page=1) · [Volume p. 26](pdf/volume.pdf#page=26) · [TeX L35](notes/05.tex#L35) · [Lean uncovered](FORMALIZATION.md#item-5-2) · [twelve.py](certificates/twelve.py)

Uses [4.1](#item-4-1)

<a id="item-5-3"></a>

### Item 5.3

**Theorem · Detector and layer rule**

[Note p. 2](pdf/05.pdf#page=2) · [Volume p. 27](pdf/volume.pdf#page=27) · [TeX L71](notes/05.tex#L71) · [Lean partial](FORMALIZATION.md#item-5-3)

Uses [4.2](#item-4-2),[4.3](#item-4-3),[4.4](#item-4-4),[4.5](#item-4-5),[4.6](#item-4-6),[4.7](#item-4-7)

<a id="item-5-4"></a>

### Item 5.4

**Proposition · Sparse homometry**

[Note p. 4](pdf/05.pdf#page=4) · [Volume p. 29](pdf/volume.pdf#page=29) · [TeX L122](notes/05.tex#L122) · [Lean uncovered](FORMALIZATION.md#item-5-4) · [homometry.py](certificates/homometry.py)

Uses [5.1](#item-5-1),[5.3](#item-5-3)

<a id="item-5-5"></a>

### Item 5.5

**Proposition · A pair-exact detector with two rates**

[Note p. 4](pdf/05.pdf#page=4) · [Volume p. 29](pdf/volume.pdf#page=29) · [TeX L133](notes/05.tex#L133) · [Lean partial](FORMALIZATION.md#item-5-5)

Uses [4.5](#item-4-5)

<a id="item-5-6"></a>

### Item 5.6

**Lemma · Activity derivatives and mark reconstruction**

[Note p. 5](pdf/05.pdf#page=5) · [Volume p. 30](pdf/volume.pdf#page=30) · [TeX L171](notes/05.tex#L171) · [Lean partial](FORMALIZATION.md#item-5-6)

Uses none

<a id="item-5-7"></a>

### Item 5.7

**Calculation · Six vertices with a tied vacancy**

[Note p. 6](pdf/05.pdf#page=6) · [Volume p. 31](pdf/volume.pdf#page=31) · [TeX L187](notes/05.tex#L187) · [Lean partial](FORMALIZATION.md#item-5-7) · [ports.py](certificates/ports.py)

Uses [5.6](#item-5-6)

<a id="item-5-8"></a>

### Item 5.8

**Theorem · Four patterns of physical widths**

[Note p. 6](pdf/05.pdf#page=6) · [Volume p. 31](pdf/volume.pdf#page=31) · [TeX L215](notes/05.tex#L215) · [Lean partial](FORMALIZATION.md#item-5-8)

Uses [4.5](#item-4-5),[5.3](#item-5-3),[5.6](#item-5-6)

<a id="item-5-9"></a>

### Item 5.9

**Corollary · A restricted converse on a single chain**

[Note p. 8](pdf/05.pdf#page=8) · [Volume p. 33](pdf/volume.pdf#page=33) · [TeX L295](notes/05.tex#L295) · [Lean uncovered](FORMALIZATION.md#item-5-9)

Uses [5.3](#item-5-3),[5.4](#item-5-4),[5.8](#item-5-8)

<a id="item-5-10"></a>

### Item 5.10

**Theorem · Two rails with a weak rung**

[Note p. 9](pdf/05.pdf#page=9) · [Volume p. 34](pdf/volume.pdf#page=34) · [TeX L302](notes/05.tex#L302) · [Lean uncovered](FORMALIZATION.md#item-5-10)

Uses [5.3](#item-5-3),[5.8](#item-5-8)

<a id="item-5-11"></a>

### Item 5.11

**Proposition · Finite realization with private labels**

[Note p. 10](pdf/05.pdf#page=10) · [Volume p. 35](pdf/volume.pdf#page=35) · [TeX L319](notes/05.tex#L319) · [Lean uncovered](FORMALIZATION.md#item-5-11)

Uses [4.4](#item-4-4),[5.8](#item-5-8),[5.10](#item-5-10)

<a id="item-5-12"></a>

### Item 5.12

**Theorem · Tangency with fifteen vertices**

[Note p. 10](pdf/05.pdf#page=10) · [Volume p. 35](pdf/volume.pdf#page=35) · [TeX L342](notes/05.tex#L342) · [Lean partial](FORMALIZATION.md#item-5-12) · [tangent.py](certificates/tangent.py)

Uses [5.6](#item-5-6),[5.8](#item-5-8)

<a id="item-5-13"></a>

### Item 5.13

**Lemma · Margins for arbitrary changes of length**

Seed contraction controls interfaces. Comparing powers at a fixed reference rate also uses local Lipschitz control of the log rate.

[Note p. 12](pdf/05.pdf#page=12) · [Volume p. 37](pdf/volume.pdf#page=37) · [TeX L410](notes/05.tex#L410) · [Lean partial](FORMALIZATION.md#item-5-13) · [bounds.py](certificates/bounds.py)

Uses [4.5](#item-4-5)

<a id="item-5-14"></a>

### Item 5.14

**Theorem · A hard terminal with arbitrary parallel additions**

The weak-attachment displacement requires positive incidence at a terminal. A detached private edge alone gives zero displacement.

[Note p. 13](pdf/05.pdf#page=13) · [Volume p. 38](pdf/volume.pdf#page=38) · [TeX L454](notes/05.tex#L454) · [Lean partial](FORMALIZATION.md#item-5-14) · [bounds.py](certificates/bounds.py)

Uses [5.3](#item-5-3),[5.6](#item-5-6),[5.13](#item-5-13)

<a id="item-5-15"></a>

### Item 5.15

**Example · Loss of a single residue**

[Note p. 15](pdf/05.pdf#page=15) · [Volume p. 40](pdf/volume.pdf#page=40) · [TeX L513](notes/05.tex#L513) · [Lean uncovered](FORMALIZATION.md#item-5-15)

Uses [5.14](#item-5-14)

<a id="item-5-16"></a>

### Item 5.16

**Theorem · A conditional bound for repulsive columns**

[Note p. 16](pdf/05.pdf#page=16) · [Volume p. 41](pdf/volume.pdf#page=41) · [TeX L536](notes/05.tex#L536) · [Lean partial](FORMALIZATION.md#item-5-16)

Uses [5.6](#item-5-6),[5.13](#item-5-13)

<a id="item-5-17"></a>

### Item 5.17

**Example · Sharpness with six vertices**

[Note p. 18](pdf/05.pdf#page=18) · [Volume p. 43](pdf/volume.pdf#page=43) · [TeX L624](notes/05.tex#L624) · [Lean partial](FORMALIZATION.md#item-5-17)

Uses [5.6](#item-5-6),[5.7](#item-5-7),[5.16](#item-5-16)

<a id="item-5-18"></a>

### Item 5.18

**Lemma · Two stability requirements**

[Note p. 19](pdf/05.pdf#page=19) · [Volume p. 44](pdf/volume.pdf#page=44) · [TeX L652](notes/05.tex#L652) · [Lean uncovered](FORMALIZATION.md#item-5-18)

Uses [5.16](#item-5-16)

<a id="item-5-19"></a>

### Item 5.19

**Theorem · Seven simultaneous tests**

[Note p. 19](pdf/05.pdf#page=19) · [Volume p. 44](pdf/volume.pdf#page=44) · [TeX L659](notes/05.tex#L659) · [Lean partial](FORMALIZATION.md#item-5-19)

Uses [5.13](#item-5-13),[5.18](#item-5-18)

<a id="item-5-20"></a>

### Item 5.20

**Theorem · Coincident loop bounds and a mixed tie**

[Note p. 21](pdf/05.pdf#page=21) · [Volume p. 46](pdf/volume.pdf#page=46) · [TeX L721](notes/05.tex#L721) · [Lean partial](FORMALIZATION.md#item-5-20) · [walljets.py](certificates/walljets.py)

Uses [5.8](#item-5-8),[5.12](#item-5-12),[5.19](#item-5-19)

<a id="item-5-21"></a>

### Item 5.21

**Corollary · A direct projection criterion**

[Note p. 25](pdf/05.pdf#page=25) · [Volume p. 50](pdf/volume.pdf#page=50) · [TeX L825](notes/05.tex#L825) · [Lean uncovered](FORMALIZATION.md#item-5-21)

Uses [5.16](#item-5-16),[5.19](#item-5-19)

<a id="item-5-22"></a>

### Item 5.22

**Theorem · First interaction with several dominant modes**

[Note p. 25](pdf/05.pdf#page=25) · [Volume p. 50](pdf/volume.pdf#page=50) · [TeX L836](notes/05.tex#L836) · [Lean uncovered](FORMALIZATION.md#item-5-22)

Uses [5.19](#item-5-19)

<a id="item-5-23"></a>

### Item 5.23

**Corollary · Two polynomial coefficients before the full cycle test**

[Note p. 26](pdf/05.pdf#page=26) · [Volume p. 51](pdf/volume.pdf#page=51) · [TeX L851](notes/05.tex#L851) · [Lean partial](FORMALIZATION.md#item-5-23)

Uses [5.19](#item-5-19)

## Note 6

[Parity rates on periodic matching strips](pdf/06.pdf) · [All notes](#results-and-individual-notes)

Finite periodic matching cells with the stated boundary and control conditions. A tuned family and one fixed cell have different quantifiers. Check the scale rule and tie assumptions locally.

<a id="item-6-1"></a>

### Item 6.1

**Lemma · Transfer and comparison principles**

[Note p. 1](pdf/06.pdf#page=1) · [Volume p. 52](pdf/volume.pdf#page=52) · [TeX L12](notes/06.tex#L12) · [Lean partial](FORMALIZATION.md#item-6-1)

Uses none

<a id="item-6-2"></a>

### Item 6.2

**Lemma · Centers and marked probabilities**

[Note p. 2](pdf/06.pdf#page=2) · [Volume p. 53](pdf/volume.pdf#page=53) · [TeX L41](notes/06.tex#L41) · [Lean uncovered](FORMALIZATION.md#item-6-2)

Uses none

<a id="item-6-3"></a>

### Item 6.3

**Calculation · Three rational cells**

[Note p. 2](pdf/06.pdf#page=2) · [Volume p. 53](pdf/volume.pdf#page=53) · [TeX L69](notes/06.tex#L69) · [Lean partial](FORMALIZATION.md#item-6-3) · [strips.py](certificates/strips.py)

Uses [6.1](#item-6-1),[6.2](#item-6-2)

<a id="item-6-4"></a>

### Item 6.4

**Theorem · Global intervals with fixed topology**

[Note p. 4](pdf/06.pdf#page=4) · [Volume p. 55](pdf/volume.pdf#page=55) · [TeX L145](notes/06.tex#L145) · [Lean partial](FORMALIZATION.md#item-6-4)

Uses [6.1](#item-6-1),[6.3](#item-6-3)

<a id="item-6-5"></a>

### Item 6.5

**Lemma · Local edits and the stationary wall test**

[Note p. 6](pdf/06.pdf#page=6) · [Volume p. 57](pdf/volume.pdf#page=57) · [TeX L220](notes/06.tex#L220) · [Lean uncovered](FORMALIZATION.md#item-6-5)

Uses [6.1](#item-6-1)

<a id="item-6-6"></a>

### Item 6.6

**Proposition · Moving zeros and changes of winning parity**

[Note p. 6](pdf/06.pdf#page=6) · [Volume p. 57](pdf/volume.pdf#page=57) · [TeX L231](notes/06.tex#L231) · [Lean uncovered](FORMALIZATION.md#item-6-6)

Uses [6.3](#item-6-3),[6.4](#item-6-4),[6.5](#item-6-5)

<a id="item-6-7"></a>

### Item 6.7

**Corollary · Onset before the wall zero**

[Note p. 7](pdf/06.pdf#page=7) · [Volume p. 58](pdf/volume.pdf#page=58) · [TeX L252](notes/06.tex#L252) · [Lean uncovered](FORMALIZATION.md#item-6-7)

Uses [6.6](#item-6-6)

<a id="item-6-8"></a>

### Item 6.8

**Theorem · Radius for a finite prefix**

[Note p. 7](pdf/06.pdf#page=7) · [Volume p. 58](pdf/volume.pdf#page=58) · [TeX L259](notes/06.tex#L259) · [Lean partial](FORMALIZATION.md#item-6-8)

Uses [6.3](#item-6-3),[6.4](#item-6-4),[6.5](#item-6-5),[6.6](#item-6-6)

<a id="item-6-9"></a>

### Item 6.9

**Theorem · Arbitrary ordered rates at the ceiling**

For each Q in (0,1) and each ordered pair of positive finite decay rates, the construction chooses a finite strip. At the scale ceiling, late even and odd winning intervals shrink at the respective exponential rates with a linear prefactor. The topology can depend on the pair.

[Note p. 8](pdf/06.pdf#page=8) · [Volume p. 59](pdf/volume.pdf#page=59) · [TeX L304](notes/06.tex#L304) · [Lean partial](FORMALIZATION.md#item-6-9)

Uses [6.1](#item-6-1),[6.2](#item-6-2),[6.5](#item-6-5)

<a id="item-6-10"></a>

### Item 6.10

**Proposition · Sensitivity of the ceiling constructions**

[Note p. 13](pdf/06.pdf#page=13) · [Volume p. 64](pdf/volume.pdf#page=64) · [TeX L444](notes/06.tex#L444) · [Lean uncovered](FORMALIZATION.md#item-6-10)

Uses [6.4](#item-6-4),[6.9](#item-6-9)

<a id="item-6-11"></a>

### Item 6.11

**Proposition · Cancellation with only one slow mode**

[Note p. 13](pdf/06.pdf#page=13) · [Volume p. 64](pdf/volume.pdf#page=64) · [TeX L455](notes/06.tex#L455) · [Lean partial](FORMALIZATION.md#item-6-11)

Uses [6.9](#item-6-9)

<a id="item-6-12"></a>

### Item 6.12

**Calculation · Length factors and coincident insertions**

[Note p. 14](pdf/06.pdf#page=14) · [Volume p. 65](pdf/volume.pdf#page=65) · [TeX L473](notes/06.tex#L473) · [Lean partial](FORMALIZATION.md#item-6-12)

Uses [6.9](#item-6-9),[6.11](#item-6-11)

<a id="item-6-13"></a>

### Item 6.13

**Proposition · A finite register realization**

[Note p. 14](pdf/06.pdf#page=14) · [Volume p. 65](pdf/volume.pdf#page=65) · [TeX L495](notes/06.tex#L495) · [Lean uncovered](FORMALIZATION.md#item-6-13)

Uses [6.1](#item-6-1),[6.2](#item-6-2),[6.4](#item-6-4),[6.6](#item-6-6),[6.8](#item-6-8),[6.9](#item-6-9)

<a id="item-6-14"></a>

### Item 6.14

**Proposition · Stationarity including ties**

[Note p. 15](pdf/06.pdf#page=15) · [Volume p. 66](pdf/volume.pdf#page=66) · [TeX L535](notes/06.tex#L535) · [Lean conditional](FORMALIZATION.md#item-6-14)

Uses [6.5](#item-6-5)

<a id="item-6-15"></a>

### Item 6.15

**Lemma · Active ties and analytic tests**

[Note p. 16](pdf/06.pdf#page=16) · [Volume p. 67](pdf/volume.pdf#page=67) · [TeX L546](notes/06.tex#L546) · [Lean uncovered](FORMALIZATION.md#item-6-15)

Uses [6.1](#item-6-1),[6.14](#item-6-14)

<a id="item-6-16"></a>

### Item 6.16

**Proposition · Selection of necessary conditions**

[Note p. 16](pdf/06.pdf#page=16) · [Volume p. 67](pdf/volume.pdf#page=67) · [TeX L553](notes/06.tex#L553) · [Lean partial](FORMALIZATION.md#item-6-16)

Uses [6.5](#item-6-5),[6.14](#item-6-14)

<a id="item-6-17"></a>

### Item 6.17

**Lemma · Endpoint tests with rare changes**

[Note p. 17](pdf/06.pdf#page=17) · [Volume p. 68](pdf/volume.pdf#page=68) · [TeX L564](notes/06.tex#L564) · [Lean uncovered](FORMALIZATION.md#item-6-17)

Uses [6.1](#item-6-1),[6.16](#item-6-16)

<a id="item-6-18"></a>

### Item 6.18

**Theorem · Algebraic exclusion for columns**

[Note p. 17](pdf/06.pdf#page=17) · [Volume p. 68](pdf/volume.pdf#page=68) · [TeX L584](notes/06.tex#L584) · [Lean partial](FORMALIZATION.md#item-6-18)

Uses [6.14](#item-6-14)

<a id="item-6-19"></a>

### Item 6.19

**Proposition · Attractive columns**

[Note p. 19](pdf/06.pdf#page=19) · [Volume p. 70](pdf/volume.pdf#page=70) · [TeX L665](notes/06.tex#L665) · [Lean uncovered](FORMALIZATION.md#item-6-19)

Uses [6.18](#item-6-18)

<a id="item-6-20"></a>

### Item 6.20

**Example · A transverse stationary zero that loses**

[Note p. 20](pdf/06.pdf#page=20) · [Volume p. 71](pdf/volume.pdf#page=71) · [TeX L679](notes/06.tex#L679) · [Lean uncovered](FORMALIZATION.md#item-6-20)

Uses [6.18](#item-6-18),[6.19](#item-6-19)

<a id="item-6-21"></a>

### Item 6.21

**Proposition · Microscopic exchange**

[Note p. 20](pdf/06.pdf#page=20) · [Volume p. 71](pdf/volume.pdf#page=71) · [TeX L690](notes/06.tex#L690) · [Lean partial](FORMALIZATION.md#item-6-21)

Uses [6.1](#item-6-1)

<a id="item-6-22"></a>

### Item 6.22

**Theorem · Path with private attachments**

[Note p. 20](pdf/06.pdf#page=20) · [Volume p. 71](pdf/volume.pdf#page=71) · [TeX L702](notes/06.tex#L702) · [Lean partial](FORMALIZATION.md#item-6-22)

Uses [6.1](#item-6-1)

<a id="item-6-23"></a>

### Item 6.23

**Theorem · Positive wall on two rails**

[Note p. 21](pdf/06.pdf#page=21) · [Volume p. 72](pdf/volume.pdf#page=72) · [TeX L728](notes/06.tex#L728) · [Lean partial](FORMALIZATION.md#item-6-23)

Uses [6.16](#item-6-16)

<a id="item-6-24"></a>

### Item 6.24

**Theorem · Weak ordinary interactions**

[Note p. 22](pdf/06.pdf#page=22) · [Volume p. 73](pdf/volume.pdf#page=73) · [TeX L745](notes/06.tex#L745) · [Lean partial](FORMALIZATION.md#item-6-24)

Uses [6.1](#item-6-1),[6.21](#item-6-21)

<a id="item-6-25"></a>

### Item 6.25

**Lemma · Signed responses after reduction**

[Note p. 23](pdf/06.pdf#page=23) · [Volume p. 74](pdf/volume.pdf#page=74) · [TeX L775](notes/06.tex#L775) · [Lean partial](FORMALIZATION.md#item-6-25)

Uses none

<a id="item-6-26"></a>

### Item 6.26

**Proposition · Integral lift and separation**

[Note p. 23](pdf/06.pdf#page=23) · [Volume p. 74](pdf/volume.pdf#page=74) · [TeX L789](notes/06.tex#L789) · [Lean uncovered](FORMALIZATION.md#item-6-26)

Uses [6.25](#item-6-25)

<a id="item-6-27"></a>

### Item 6.27

**Calculation · Odd rings and a double root**

[Note p. 24](pdf/06.pdf#page=24) · [Volume p. 75](pdf/volume.pdf#page=75) · [TeX L818](notes/06.tex#L818) · [Lean uncovered](FORMALIZATION.md#item-6-27)

Uses [6.25](#item-6-25),[6.26](#item-6-26)

<a id="item-6-28"></a>

### Item 6.28

**Lemma · Finite wall observations**

[Note p. 25](pdf/06.pdf#page=25) · [Volume p. 76](pdf/volume.pdf#page=76) · [TeX L846](notes/06.tex#L846) · [Lean partial](FORMALIZATION.md#item-6-28)

Uses [6.25](#item-6-25),[6.27](#item-6-27)

<a id="item-6-29"></a>

### Item 6.29

**Example · Cancellation by reflection**

[Note p. 25](pdf/06.pdf#page=25) · [Volume p. 76](pdf/volume.pdf#page=76) · [TeX L866](notes/06.tex#L866) · [Lean partial](FORMALIZATION.md#item-6-29)

Uses [6.18](#item-6-18),[6.25](#item-6-25),[6.28](#item-6-28)

<a id="item-6-30"></a>

### Item 6.30

**Theorem · Simple eigenlines and monomer derivatives**

[Note p. 26](pdf/06.pdf#page=26) · [Volume p. 77](pdf/volume.pdf#page=77) · [TeX L870](notes/06.tex#L870) · [Lean partial](FORMALIZATION.md#item-6-30)

Uses [6.25](#item-6-25)

<a id="item-6-31"></a>

### Item 6.31

**Theorem · A restricted finite ratio bound**

[Note p. 26](pdf/06.pdf#page=26) · [Volume p. 77](pdf/volume.pdf#page=77) · [TeX L894](notes/06.tex#L894) · [Lean uncovered](FORMALIZATION.md#item-6-31)

Uses [6.1](#item-6-1),[6.5](#item-6-5),[6.9](#item-6-9),[6.14](#item-6-14)

<a id="item-6-32"></a>

### Item 6.32

**Proposition · Two successive curvature tests**

[Note p. 28](pdf/06.pdf#page=28) · [Volume p. 79](pdf/volume.pdf#page=79) · [TeX L947](notes/06.tex#L947) · [Lean uncovered](FORMALIZATION.md#item-6-32)

Uses [6.31](#item-6-31)

<a id="item-6-33"></a>

### Item 6.33

**Corollary · One edge in the opposite direction**

[Note p. 29](pdf/06.pdf#page=29) · [Volume p. 80](pdf/volume.pdf#page=80) · [TeX L968](notes/06.tex#L968) · [Lean uncovered](FORMALIZATION.md#item-6-33)

Uses [6.5](#item-6-5),[6.9](#item-6-9),[6.10](#item-6-10),[6.17](#item-6-17),[6.32](#item-6-32)

## Note 7

[When do crowders favour a two-ended bridge?](pdf/07.pdf) · [All notes](#results-and-individual-notes)

Use a common law for the sharp all-law test. Core geometry, hard clearances, supply ensemble and calibration are specified separately for each comparison.

<a id="item-7-1"></a>

### Item 7.1

**Lemma · Capture and volume release**

[Note p. 1](pdf/07.pdf#page=1) · [Volume p. 81](pdf/volume.pdf#page=81) · [TeX L8](notes/07.tex#L8) · [Lean partial](FORMALIZATION.md#item-7-1)

Uses none

<a id="item-7-2"></a>

### Item 7.2

**Proposition · Four conditions at a clamp**

[Note p. 1](pdf/07.pdf#page=1) · [Volume p. 81](pdf/volume.pdf#page=81) · [TeX L39](notes/07.tex#L39) · [Lean partial](FORMALIZATION.md#item-7-2)

Uses [7.1](#item-7-1)

<a id="item-7-3"></a>

### Item 7.3

**Corollary · Titration and binding sensitivity**

[Note p. 2](pdf/07.pdf#page=2) · [Volume p. 82](pdf/volume.pdf#page=82) · [TeX L52](notes/07.tex#L52) · [Lean partial](FORMALIZATION.md#item-7-3)

Uses [7.2](#item-7-2),[7.8](#item-7-8) (example only)

<a id="item-7-4"></a>

### Item 7.4

**Lemma · Three clipped bisectors**

[Note p. 2](pdf/07.pdf#page=2) · [Volume p. 82](pdf/volume.pdf#page=82) · [TeX L65](notes/07.tex#L65) · [Lean uncovered](FORMALIZATION.md#item-7-4)

Uses [7.1](#item-7-1)

<a id="item-7-5"></a>

### Item 7.5

**Calculation · A formula for quadrature**

[Note p. 2](pdf/07.pdf#page=2) · [Volume p. 82](pdf/volume.pdf#page=82) · [TeX L84](notes/07.tex#L84) · [Lean uncovered](FORMALIZATION.md#item-7-5)

Uses [7.4](#item-7-4)

<a id="item-7-6"></a>

### Item 7.6

**Theorem · Sharp all-law threshold**

[Note p. 3](pdf/07.pdf#page=3) · [Volume p. 83](pdf/volume.pdf#page=83) · [TeX L107](notes/07.tex#L107) · [Lean partial](FORMALIZATION.md#item-7-6)

Uses [7.1](#item-7-1),[7.4](#item-7-4),[7.8](#item-7-8)

<a id="item-7-7"></a>

### Item 7.7

**Corollary · Limiting laws and the large-size limit**

[Note p. 4](pdf/07.pdf#page=4) · [Volume p. 84](pdf/volume.pdf#page=84) · [TeX L141](notes/07.tex#L141) · [Lean partial](FORMALIZATION.md#item-7-7)

Uses [7.6](#item-7-6)

<a id="item-7-8"></a>

### Item 7.8

**Calculation · One-dimensional interval checks**

[Note p. 4](pdf/07.pdf#page=4) · [Volume p. 84](pdf/volume.pdf#page=84) · [TeX L151](notes/07.tex#L151) · [Lean conditional](FORMALIZATION.md#item-7-8) · [bridge_check.py](certificates/bridge_check.py)

Uses [7.1](#item-7-1),[7.2](#item-7-2),[7.4](#item-7-4),[7.5](#item-7-5)

<a id="item-7-9"></a>

### Item 7.9

**Proposition · Four separate Gaussian integrals**

[Note p. 4](pdf/07.pdf#page=4) · [Volume p. 84](pdf/volume.pdf#page=84) · [TeX L167](notes/07.tex#L167) · [Lean partial](FORMALIZATION.md#item-7-9)

Uses [7.1](#item-7-1),[7.2](#item-7-2)

<a id="item-7-10"></a>

### Item 7.10

**Theorem · Lengths giving equal bridge probability**

[Note p. 5](pdf/07.pdf#page=5) · [Volume p. 85](pdf/volume.pdf#page=85) · [TeX L181](notes/07.tex#L181) · [Lean partial](FORMALIZATION.md#item-7-10)

Uses [7.9](#item-7-9)

<a id="item-7-11"></a>

### Item 7.11

**Calculation · Rational equal-length check**

[Note p. 5](pdf/07.pdf#page=5) · [Volume p. 85](pdf/volume.pdf#page=85) · [TeX L200](notes/07.tex#L200) · [Lean conditional](FORMALIZATION.md#item-7-11) · [length_check.py](certificates/length_check.py)

Uses [7.10](#item-7-10)

<a id="item-7-12"></a>

### Item 7.12

**Proposition · A decreasing branch and a tail test**

[Note p. 5](pdf/07.pdf#page=5) · [Volume p. 85](pdf/volume.pdf#page=85) · [TeX L207](notes/07.tex#L207) · [Lean uncovered](FORMALIZATION.md#item-7-12)

Uses [7.6](#item-7-6),[7.10](#item-7-10),[7.11](#item-7-11)

<a id="item-7-13"></a>

### Item 7.13

**Theorem · Both size limits**

[Note p. 6](pdf/07.pdf#page=6) · [Volume p. 86](pdf/volume.pdf#page=86) · [TeX L231](notes/07.tex#L231) · [Lean uncovered](FORMALIZATION.md#item-7-13)

Uses [7.1](#item-7-1),[7.2](#item-7-2),[7.9](#item-7-9),[7.10](#item-7-10)

<a id="item-7-14"></a>

### Item 7.14

**Corollary · Unequal core and a positive gap**

[Note p. 6](pdf/07.pdf#page=6) · [Volume p. 86](pdf/volume.pdf#page=86) · [TeX L255](notes/07.tex#L255) · [Lean uncovered](FORMALIZATION.md#item-7-14)

Uses [7.13](#item-7-13)

<a id="item-7-15"></a>

### Item 7.15

**Theorem · Shape at fixed size**

[Note p. 7](pdf/07.pdf#page=7) · [Volume p. 87](pdf/volume.pdf#page=87) · [TeX L270](notes/07.tex#L270) · [Lean uncovered](FORMALIZATION.md#item-7-15) · [spacing_check.py](certificates/spacing_check.py)

Uses [7.4](#item-7-4),[7.5](#item-7-5),[7.8](#item-7-8),[7.11](#item-7-11)

<a id="item-7-16"></a>

### Item 7.16

**Theorem · Opposite closure signs on the entire size axis**

[Note p. 8](pdf/07.pdf#page=8) · [Volume p. 88](pdf/volume.pdf#page=88) · [TeX L295](notes/07.tex#L295) · [Lean uncovered](FORMALIZATION.md#item-7-16)

Uses [7.1](#item-7-1),[7.3](#item-7-3),[7.4](#item-7-4),[7.9](#item-7-9),[7.11](#item-7-11) (geometry)

<a id="item-7-17"></a>

### Item 7.17

**Calculation · Six chemical-potential brackets**

[Note p. 8](pdf/07.pdf#page=8) · [Volume p. 88](pdf/volume.pdf#page=88) · [TeX L328](notes/07.tex#L328) · [Lean uncovered](FORMALIZATION.md#item-7-17) · [chemical_check.py](certificates/chemical_check.py)

Uses [7.3](#item-7-3),[7.5](#item-7-5),[7.8](#item-7-8)

<a id="item-7-18"></a>

### Item 7.18

**Proposition · Conditional size tests with analytic tails**

The size tests are conditional. The auxiliary suppression comparison uses p = .2 and w = 1/4. Six sign brackets alone give no global uniqueness.

[Note p. 9](pdf/07.pdf#page=9) · [Volume p. 89](pdf/volume.pdf#page=89) · [TeX L346](notes/07.tex#L346) · [Lean uncovered](FORMALIZATION.md#item-7-18) · [bounds.py](certificates/bounds.py)

Uses [7.3](#item-7-3),[7.4](#item-7-4),[7.13](#item-7-13),[7.16](#item-7-16) (side comment)

<a id="item-7-19"></a>

### Item 7.19

**Proposition · Strict concavity of the length comparison**

[Note p. 10](pdf/07.pdf#page=10) · [Volume p. 90](pdf/volume.pdf#page=90) · [TeX L380](notes/07.tex#L380) · [Lean conditional](FORMALIZATION.md#item-7-19)

Uses [7.10](#item-7-10)

<a id="item-7-20"></a>

### Item 7.20

**Calculation · Endpoint comparison**

[Note p. 10](pdf/07.pdf#page=10) · [Volume p. 90](pdf/volume.pdf#page=90) · [TeX L400](notes/07.tex#L400) · [Lean conditional](FORMALIZATION.md#item-7-20) · [length_check.py](certificates/length_check.py) · [bridge_check.py](certificates/bridge_check.py) · [fine.py](certificates/fine.py)

Uses [7.11](#item-7-11),[7.19](#item-7-19)

## Note 8

[Linkage, correlated bridges and finite pools](pdf/08.pdf) · [All notes](#results-and-individual-notes)

Use the indicated ideal or interacting pool and conditioning event. Distinct-interval determinants require nonsingularity. Boundary and rank-loss cases are separate.

<a id="item-8-1"></a>

### Item 8.1

**Proposition · Supply reweighting and response**

[Note p. 1](pdf/08.pdf#page=1) · [Volume p. 92](pdf/volume.pdf#page=92) · [TeX L8](notes/08.tex#L8) · [Lean partial](FORMALIZATION.md#item-8-1)

<a id="item-8-2"></a>

### Item 8.2

**Proposition · Empty states and transparent cores**

[Note p. 1](pdf/08.pdf#page=1) · [Volume p. 92](pdf/volume.pdf#page=92) · [TeX L23](notes/08.tex#L23) · [Lean partial](FORMALIZATION.md#item-8-2)

Uses [8.1](#item-8-1)

<a id="item-8-3"></a>

### Item 8.3

**Lemma · One-molecule sign polynomial**

[Note p. 2](pdf/08.pdf#page=2) · [Volume p. 93](pdf/volume.pdf#page=93) · [TeX L39](notes/08.tex#L39) · [Lean partial](FORMALIZATION.md#item-8-3)

Uses [8.2](#item-8-2)

<a id="item-8-4"></a>

### Item 8.4

**Theorem · Switching several contacts**

[Note p. 2](pdf/08.pdf#page=2) · [Volume p. 93](pdf/volume.pdf#page=93) · [TeX L50](notes/08.tex#L50) · [Lean partial](FORMALIZATION.md#item-8-4)

<a id="item-8-5"></a>

### Item 8.5

**Example · Independent information in the first two moments**

[Note p. 2](pdf/08.pdf#page=2) · [Volume p. 93](pdf/volume.pdf#page=93) · [TeX L65](notes/08.tex#L65) · [Lean uncovered](FORMALIZATION.md#item-8-5)

Uses [8.4](#item-8-4)

<a id="item-8-6"></a>

### Item 8.6

**Proposition · Canonical insertion and the dilute slope**

[Note p. 2](pdf/08.pdf#page=2) · [Volume p. 93](pdf/volume.pdf#page=93) · [TeX L69](notes/08.tex#L69) · [Lean partial](FORMALIZATION.md#item-8-6)

<a id="item-8-7"></a>

### Item 8.7

**Theorem · Determinants and the first two length corrections**

[Note p. 3](pdf/08.pdf#page=3) · [Volume p. 94](pdf/volume.pdf#page=94) · [TeX L102](notes/08.tex#L102) · [Lean partial](FORMALIZATION.md#item-8-7)

<a id="item-8-8"></a>

### Item 8.8

**Corollary · Adjacent overlaps and cumulative linkage**

[Note p. 4](pdf/08.pdf#page=4) · [Volume p. 95](pdf/volume.pdf#page=95) · [TeX L129](notes/08.tex#L129) · [Lean partial](FORMALIZATION.md#item-8-8)

Uses [8.7](#item-8-7)

<a id="item-8-9"></a>

### Item 8.9

**Proposition · Sign at large lengths**

[Note p. 4](pdf/08.pdf#page=4) · [Volume p. 95](pdf/volume.pdf#page=95) · [TeX L140](notes/08.tex#L140) · [Lean conditional](FORMALIZATION.md#item-8-9)

Uses [7.4](#item-7-4),[8.7](#item-8-7),[8.10](#item-8-10)

<a id="item-8-10"></a>

### Item 8.10

**Lemma · Ordered measures**

[Note p. 4](pdf/08.pdf#page=4) · [Volume p. 95](pdf/volume.pdf#page=95) · [TeX L153](notes/08.tex#L153) · [Lean partial](FORMALIZATION.md#item-8-10)

<a id="item-8-11"></a>

### Item 8.11

**Lemma · Rank loss and nonuniformity**

[Note p. 4](pdf/08.pdf#page=4) · [Volume p. 95](pdf/volume.pdf#page=95) · [TeX L165](notes/08.tex#L165) · [Lean partial](FORMALIZATION.md#item-8-11)

Uses [8.7](#item-8-7)

<a id="item-8-12"></a>

### Item 8.12

**Lemma · Radial generating function**

[Note p. 5](pdf/08.pdf#page=5) · [Volume p. 96](pdf/volume.pdf#page=96) · [TeX L172](notes/08.tex#L172) · [Lean uncovered](FORMALIZATION.md#item-8-12)

<a id="item-8-13"></a>

### Item 8.13

**Theorem · The open-target criterion**

[Note p. 5](pdf/08.pdf#page=5) · [Volume p. 96](pdf/volume.pdf#page=96) · [TeX L181](notes/08.tex#L181) · [Lean partial](FORMALIZATION.md#item-8-13)

Uses [8.2](#item-8-2)

<a id="item-8-14"></a>

### Item 8.14

**Calculation · Open occupancy versus remote calibration**

[Note p. 5](pdf/08.pdf#page=5) · [Volume p. 96](pdf/volume.pdf#page=96) · [TeX L192](notes/08.tex#L192) · [Lean conditional](FORMALIZATION.md#item-8-14)

Uses [7.5](#item-7-5),[8.13](#item-8-13)

<a id="item-8-15"></a>

### Item 8.15

**Theorem · Calibrated finite-pool bounds**

[Note p. 5](pdf/08.pdf#page=5) · [Volume p. 96](pdf/volume.pdf#page=96) · [TeX L203](notes/08.tex#L203) · [Lean partial](FORMALIZATION.md#item-8-15)

<a id="item-8-16"></a>

### Item 8.16

**Corollary · A spatially integrated target**

[Note p. 6](pdf/08.pdf#page=6) · [Volume p. 97](pdf/volume.pdf#page=97) · [TeX L227](notes/08.tex#L227) · [Lean uncovered](FORMALIZATION.md#item-8-16)

Uses [8.15](#item-8-15)

<a id="item-8-17"></a>

### Item 8.17

**Proposition · Uniform enhancement for the independent pool**

For the calibrated independent pool at q = 2, φ = p₀ = .2 and x ≥ 125, the lower bound exceeds 1.010. The intermediate estimate uses 1.028.

[Note p. 6](pdf/08.pdf#page=6) · [Volume p. 97](pdf/volume.pdf#page=97) · [TeX L243](notes/08.tex#L243) · [Lean uncovered](FORMALIZATION.md#item-8-17) · [bounds.py](certificates/bounds.py)

Uses [7.1](#item-7-1),[8.15](#item-8-15),[8.16](#item-8-16)

<a id="item-8-18"></a>

### Item 8.18

**Example · Identical counts and opposite responses**

[Note p. 7](pdf/08.pdf#page=7) · [Volume p. 98](pdf/volume.pdf#page=98) · [TeX L269](notes/08.tex#L269) · [Lean partial](FORMALIZATION.md#item-8-18)

<a id="item-8-19"></a>

### Item 8.19

**Theorem · Two supply crossings without numerical pose averages**

[Note p. 7](pdf/08.pdf#page=7) · [Volume p. 98](pdf/volume.pdf#page=98) · [TeX L275](notes/08.tex#L275) · [Lean partial](FORMALIZATION.md#item-8-19)

Uses [7.1](#item-7-1)

<a id="item-8-20"></a>

### Item 8.20

**Proposition · Sign test for a competing pair**

[Note p. 8](pdf/08.pdf#page=8) · [Volume p. 99](pdf/volume.pdf#page=99) · [TeX L294](notes/08.tex#L294) · [Lean partial](FORMALIZATION.md#item-8-20)

Uses [8.21](#item-8-21)

<a id="item-8-21"></a>

### Item 8.21

**Calculation · Finite lengths and affinity coefficients**

[Note p. 8](pdf/08.pdf#page=8) · [Volume p. 99](pdf/volume.pdf#page=99) · [TeX L316](notes/08.tex#L316) · [Lean uncovered](FORMALIZATION.md#item-8-21) · [gaussian_check.py](certificates/gaussian_check.py)

Uses [7.4](#item-7-4),[7.5](#item-7-5)

## Note 9

[Three sites and the limits of product weights](pdf/09.pdf) · [All notes](#results-and-individual-notes)

Three sites with explicit assignment weights. The bracket calculation assumes the displayed integral enclosures. The insertion expansion is at zero density.

<a id="item-9-1"></a>

### Item 9.1

**Proposition · Spectator polynomial**

[Note p. 1](pdf/09.pdf#page=1) · [Volume p. 101](pdf/volume.pdf#page=101) · [TeX L23](notes/09.tex#L23) · [Lean partial](FORMALIZATION.md#item-9-1)

<a id="item-9-2"></a>

### Item 9.2

**Theorem · Conditional response intervals**

Enclosures for the pose integrals are inputs. The box tests propagate them to the response signs.

[Note p. 2](pdf/09.pdf#page=2) · [Volume p. 102](pdf/volume.pdf#page=102) · [TeX L42](notes/09.tex#L42) · [Lean partial](FORMALIZATION.md#item-9-2) · [pose_boxes.py](pose_boxes.py)

Uses [9.1](#item-9-1)

<a id="item-9-3"></a>

### Item 9.3

**Theorem · Factorization and protection**

[Note p. 3](pdf/09.pdf#page=3) · [Volume p. 103](pdf/volume.pdf#page=103) · [TeX L86](notes/09.tex#L86) · [Lean partial](FORMALIZATION.md#item-9-3)

<a id="item-9-4"></a>

### Item 9.4

**Example · Collision control**

[Note p. 3](pdf/09.pdf#page=3) · [Volume p. 103](pdf/volume.pdf#page=103) · [TeX L97](notes/09.tex#L97) · [Lean uncovered](FORMALIZATION.md#item-9-4)

<a id="item-9-5"></a>

### Item 9.5

**Proposition · Second-order insertion**

[Note p. 4](pdf/09.pdf#page=4) · [Volume p. 104](pdf/volume.pdf#page=104) · [TeX L102](notes/09.tex#L102) · [Lean partial](FORMALIZATION.md#item-9-5)

## Note 10

[Connected bodies, shielding and fixed-count clustering](pdf/10.pdf) · [All notes](#results-and-individual-notes)

Connected particles and specified clearances. The four-ball extremes and the fixed-count lattice example use distinct admissible configurations.

<a id="item-10-1"></a>

### Item 10.1

**Theorem · Sharp finite-gap bounds**

[Note p. 1](pdf/10.pdf#page=1) · [Volume p. 105](pdf/volume.pdf#page=105) · [TeX L4](notes/10.tex#L4) · [Lean partial](FORMALIZATION.md#item-10-1)

<a id="item-10-2"></a>

### Item 10.2

**Lemma · Expansion of four equal balls**

[Note p. 1](pdf/10.pdf#page=1) · [Volume p. 105](pdf/volume.pdf#page=105) · [TeX L31](notes/10.tex#L31) · [Lean uncovered](FORMALIZATION.md#item-10-2)

<a id="item-10-3"></a>

### Item 10.3

**Theorem · Both four-sphere extremes**

[Note p. 2](pdf/10.pdf#page=2) · [Volume p. 106](pdf/volume.pdf#page=106) · [TeX L46](notes/10.tex#L46) · [Lean partial](FORMALIZATION.md#item-10-3)

Uses [10.1](#item-10-1),[10.2](#item-10-2),[10.4](#item-10-4)

<a id="item-10-4"></a>

### Item 10.4

**Calculation · Tetrahedral value and thresholds**

[Note p. 2](pdf/10.pdf#page=2) · [Volume p. 106](pdf/volume.pdf#page=106) · [TeX L56](notes/10.tex#L56) · [Lean partial](FORMALIZATION.md#item-10-4) · [geometry_check.py](geometry_check.py)

Uses [10.3](#item-10-3) geometry only

<a id="item-10-5"></a>

### Item 10.5

**Theorem · Four prebound cores**

[Note p. 3](pdf/10.pdf#page=3) · [Volume p. 107](pdf/volume.pdf#page=107) · [TeX L86](notes/10.tex#L86) · [Lean partial](FORMALIZATION.md#item-10-5) · [geometry_check.py](geometry_check.py)

Uses [10.1](#item-10-1)

<a id="item-10-6"></a>

### Item 10.6

**Proposition · Shielding and pose selection**

[Note p. 4](pdf/10.pdf#page=4) · [Volume p. 108](pdf/volume.pdf#page=108) · [TeX L103](notes/10.tex#L103) · [Lean partial](FORMALIZATION.md#item-10-6)

<a id="item-10-7"></a>

### Item 10.7

**Proposition · Contact and recruitment**

[Note p. 4](pdf/10.pdf#page=4) · [Volume p. 108](pdf/volume.pdf#page=108) · [TeX L122](notes/10.tex#L122) · [Lean partial](FORMALIZATION.md#item-10-7)

<a id="item-10-8"></a>

### Item 10.8

**Lemma · Neighbouring beads at a bridge clamp**

[Note p. 4](pdf/10.pdf#page=4) · [Volume p. 108](pdf/volume.pdf#page=108) · [TeX L135](notes/10.tex#L135) · [Lean partial](FORMALIZATION.md#item-10-8)

Uses [7.1](#item-7-1)

## Note 11

[Capture scales and numerical comparisons](pdf/11.pdf) · [All notes](#results-and-individual-notes)

Local, ideal and Gaussian reductions use their own normalizations. Numerical comparisons use the displayed inputs, with no inference of measured parameters.

<a id="item-11-1"></a>

### Item 11.1

**Proposition · Local adsorption, return and growth**

[Note p. 1](pdf/11.pdf#page=1) · [Volume p. 110](pdf/volume.pdf#page=110) · [TeX L4](notes/11.tex#L4) · [Lean uncovered](FORMALIZATION.md#item-11-1)

<a id="item-11-2"></a>

### Item 11.2

**Lemma · Stiffness and the observation window**

[Note p. 1](pdf/11.pdf#page=1) · [Volume p. 110](pdf/volume.pdf#page=110) · [TeX L32](notes/11.tex#L32) · [Lean uncovered](FORMALIZATION.md#item-11-2)

<a id="item-11-3"></a>

### Item 11.3

**Calculation · A distance-dependent patch**

[Note p. 2](pdf/11.pdf#page=2) · [Volume p. 111](pdf/volume.pdf#page=111) · [TeX L39](notes/11.tex#L39) · [Lean uncovered](FORMALIZATION.md#item-11-3) · [comparisons.py](comparisons.py)

Uses [7.1](#item-7-1),[7.4](#item-7-4)

<a id="item-11-4"></a>

### Item 11.4

**Calculation · Supply and neighbouring beads**

[Note p. 2](pdf/11.pdf#page=2) · [Volume p. 111](pdf/volume.pdf#page=111) · [TeX L53](notes/11.tex#L53) · [Lean partial](FORMALIZATION.md#item-11-4) · [comparisons.py](comparisons.py)

Uses [10.7](#item-10-7),[10.8](#item-10-8)

<a id="item-11-5"></a>

### Item 11.5

**Calculation · Partner screening and register**

[Note p. 2](pdf/11.pdf#page=2) · [Volume p. 111](pdf/volume.pdf#page=111) · [TeX L77](notes/11.tex#L77) · [Lean partial](FORMALIZATION.md#item-11-5) · [comparisons.py](comparisons.py)

Uses [10.6](#item-10-6)

<a id="item-11-6"></a>

### Item 11.6

**Calculation · Finite density and alternative anchors**

[Note p. 3](pdf/11.pdf#page=3) · [Volume p. 112](pdf/volume.pdf#page=112) · [TeX L92](notes/11.tex#L92) · [Lean uncovered](FORMALIZATION.md#item-11-6) · [comparisons.py](comparisons.py)

Uses [9.1](#item-9-1),[9.5](#item-9-5)

## Note 12

[Tests on the full set of input laws](pdf/12.pdf) · [All notes](#results-and-individual-notes)

Stationary input pairs and their common physical scale. Distinguish fixed-level tests, changing maximizers and the extra invertibility needed to continue marked observations.

<a id="item-12-1"></a>

### Item 12.1

**Theorem · Strict nesting**

[Note p. 1](pdf/12.pdf#page=1) · [Volume p. 113](pdf/volume.pdf#page=113) · [TeX L14](notes/12.tex#L14) · [Lean uncovered](FORMALIZATION.md#item-12-1)

Uses none

<a id="item-12-2"></a>

### Item 12.2

**Proposition · Single replacements**

[Note p. 2](pdf/12.pdf#page=2) · [Volume p. 114](pdf/volume.pdf#page=114) · [TeX L43](notes/12.tex#L43) · [Lean uncovered](FORMALIZATION.md#item-12-2)

Uses [12.1](#item-12-1)

<a id="item-12-3"></a>

### Item 12.3

**Theorem · Odd distances with private terminals**

[Note p. 2](pdf/12.pdf#page=2) · [Volume p. 114](pdf/volume.pdf#page=114) · [TeX L58](notes/12.tex#L58) · [Lean uncovered](FORMALIZATION.md#item-12-3)

Uses none

<a id="item-12-4"></a>

### Item 12.4

**Lemma · Projection with infinitely many signs**

[Note p. 3](pdf/12.pdf#page=3) · [Volume p. 115](pdf/volume.pdf#page=115) · [TeX L71](notes/12.tex#L71) · [Lean uncovered](FORMALIZATION.md#item-12-4)

Uses none

<a id="item-12-5"></a>

### Item 12.5

**Theorem · Analytic equations through stationary walls**

[Note p. 3](pdf/12.pdf#page=3) · [Volume p. 115](pdf/volume.pdf#page=115) · [TeX L80](notes/12.tex#L80) · [Lean uncovered](FORMALIZATION.md#item-12-5)

Uses [12.4](#item-12-4)

<a id="item-12-6"></a>

### Item 12.6

**Proposition · A countable exception for the ceiling**

[Note p. 4](pdf/12.pdf#page=4) · [Volume p. 116](pdf/volume.pdf#page=116) · [TeX L96](notes/12.tex#L96) · [Lean uncovered](FORMALIZATION.md#item-12-6)

Uses [12.1](#item-12-1)

<a id="item-12-7"></a>

### Item 12.7

**Theorem · A smallest set of reservation slots**

[Note p. 5](pdf/12.pdf#page=5) · [Volume p. 117](pdf/volume.pdf#page=117) · [TeX L109](notes/12.tex#L109) · [Lean uncovered](FORMALIZATION.md#item-12-7)

Uses none

<a id="item-12-8"></a>

### Item 12.8

**Theorem · A reciprocal scalar response**

[Note p. 5](pdf/12.pdf#page=5) · [Volume p. 117](pdf/volume.pdf#page=117) · [TeX L120](notes/12.tex#L120) · [Lean uncovered](FORMALIZATION.md#item-12-8)

Uses none

<a id="item-12-9"></a>

### Item 12.9

**Lemma · One-sided control of sign changes**

[Note p. 7](pdf/12.pdf#page=7) · [Volume p. 119](pdf/volume.pdf#page=119) · [TeX L166](notes/12.tex#L166) · [Lean uncovered](FORMALIZATION.md#item-12-9)

Uses [12.5](#item-12-5)

<a id="item-12-10"></a>

### Item 12.10

**Theorem · Disjoint drives at all levels**

[Note p. 7](pdf/12.pdf#page=7) · [Volume p. 119](pdf/volume.pdf#page=119) · [TeX L177](notes/12.tex#L177) · [Lean uncovered](FORMALIZATION.md#item-12-10)

Uses [12.9](#item-12-9)

<a id="item-12-11"></a>

### Item 12.11

**Theorem · Overlapping drives at all levels**

[Note p. 9](pdf/12.pdf#page=9) · [Volume p. 121](pdf/volume.pdf#page=121) · [TeX L224](notes/12.tex#L224) · [Lean uncovered](FORMALIZATION.md#item-12-11)

Uses [12.9](#item-12-9)

<a id="item-12-12"></a>

### Item 12.12

**Lemma · Displacement of an incompatible event**

[Note p. 11](pdf/12.pdf#page=11) · [Volume p. 123](pdf/volume.pdf#page=123) · [TeX L289](notes/12.tex#L289) · [Lean uncovered](FORMALIZATION.md#item-12-12)

Uses none

<a id="item-12-13"></a>

### Item 12.13

**Proposition · Backward continuation of a mark**

[Note p. 11](pdf/12.pdf#page=11) · [Volume p. 123](pdf/volume.pdf#page=123) · [TeX L300](notes/12.tex#L300) · [Lean uncovered](FORMALIZATION.md#item-12-13)

Uses [12.7](#item-12-7),[12.12](#item-12-12)

<a id="item-12-14"></a>

### Item 12.14

**Theorem · Every distance is detected on both rays**

[Note p. 12](pdf/12.pdf#page=12) · [Volume p. 124](pdf/volume.pdf#page=124) · [TeX L307](notes/12.tex#L307) · [Lean uncovered](FORMALIZATION.md#item-12-14)

Uses [12.13](#item-12-13)

## Note 13

[Matrix tests for optimal matching inputs](pdf/13.pdf) · [All notes](#results-and-individual-notes)

Apply finite comparison and spectral tests with the stated competitor class and visibility assumptions.

<a id="item-13-1"></a>

### Item 13.1

**Theorem · Invariant cone and alternating exterior**

[Note p. 1](pdf/13.pdf#page=1) · [Volume p. 125](pdf/volume.pdf#page=125) · [TeX L15](notes/13.tex#L15) · [Lean uncovered](FORMALIZATION.md#item-13-1)

Uses none

<a id="item-13-2"></a>

### Item 13.2

**Proposition · A recurrence and a uniform cutoff**

[Note p. 2](pdf/13.pdf#page=2) · [Volume p. 126](pdf/volume.pdf#page=126) · [TeX L35](notes/13.tex#L35) · [Lean uncovered](FORMALIZATION.md#item-13-2)

Uses [13.1](#item-13-1)

<a id="item-13-3"></a>

### Item 13.3

**Theorem · The first strictly costly edit**

[Note p. 2](pdf/13.pdf#page=2) · [Volume p. 126](pdf/volume.pdf#page=126) · [TeX L56](notes/13.tex#L56) · [Lean uncovered](FORMALIZATION.md#item-13-3)

Uses [12.1](#item-12-1)

<a id="item-13-4"></a>

### Item 13.4

**Proposition · Rank one on the occupied transition**

[Note p. 3](pdf/13.pdf#page=3) · [Volume p. 127](pdf/volume.pdf#page=127) · [TeX L84](notes/13.tex#L84) · [Lean uncovered](FORMALIZATION.md#item-13-4)

Uses [13.3](#item-13-3)

<a id="item-13-5"></a>

### Item 13.5

**Lemma · Which centered response can vanish**

[Note p. 4](pdf/13.pdf#page=4) · [Volume p. 128](pdf/volume.pdf#page=128) · [TeX L110](notes/13.tex#L110) · [Lean uncovered](FORMALIZATION.md#item-13-5)

Uses [5.21](#item-5-21)

<a id="item-13-6"></a>

### Item 13.6

**Proposition · Two distinct tangent tests**

[Note p. 4](pdf/13.pdf#page=4) · [Volume p. 128](pdf/volume.pdf#page=128) · [TeX L127](notes/13.tex#L127) · [Lean uncovered](FORMALIZATION.md#item-13-6)

Uses [13.5](#item-13-5)

<a id="item-13-7"></a>

### Item 13.7

**Theorem · Propagation to conjugate roots**

[Note p. 5](pdf/13.pdf#page=5) · [Volume p. 129](pdf/volume.pdf#page=129) · [TeX L152](notes/13.tex#L152) · [Lean uncovered](FORMALIZATION.md#item-13-7)

Uses [13.5](#item-13-5),[13.6](#item-13-6)

<a id="item-13-8"></a>

### Item 13.8

**Proposition · Counting by deviations**

[Note p. 5](pdf/13.pdf#page=5) · [Volume p. 129](pdf/volume.pdf#page=129) · [TeX L178](notes/13.tex#L178) · [Lean uncovered](FORMALIZATION.md#item-13-8)

Uses [13.1](#item-13-1)

<a id="item-13-9"></a>

### Item 13.9

**Corollary · A one-sided bound at contact**

[Note p. 6](pdf/13.pdf#page=6) · [Volume p. 130](pdf/volume.pdf#page=130) · [TeX L193](notes/13.tex#L193) · [Lean uncovered](FORMALIZATION.md#item-13-9)

Uses [13.8](#item-13-8)

<a id="item-13-10"></a>

### Item 13.10

**Proposition · Parallel ordinary alternative**

[Note p. 6](pdf/13.pdf#page=6) · [Volume p. 130](pdf/volume.pdf#page=130) · [TeX L212](notes/13.tex#L212) · [Lean uncovered](FORMALIZATION.md#item-13-10)

Uses none

## Note 14

[Perfect matchings and oscillatory wall losses](pdf/14.pdf) · [All notes](#results-and-individual-notes)

Use finite positive sets of bond lengths for the perfect limit. The width tests require the stated localized scales, competing periods and leading coefficients.

<a id="item-14-1"></a>

### Item 14.1

**Theorem · The central communicating class**

[Note p. 1](pdf/14.pdf#page=1) · [Volume p. 132](pdf/volume.pdf#page=132) · [TeX L9](notes/14.tex#L9) · [Lean uncovered](FORMALIZATION.md#item-14-1)

Uses none

<a id="item-14-2"></a>

### Item 14.2

**Theorem · Generic ordinary curvature**

[Note p. 2](pdf/14.pdf#page=2) · [Volume p. 133](pdf/volume.pdf#page=133) · [TeX L24](notes/14.tex#L24) · [Lean uncovered](FORMALIZATION.md#item-14-2)

Uses [14.1](#item-14-1)

<a id="item-14-3"></a>

### Item 14.3

**Proposition · Alternating monomers near opposite limits**

[Note p. 2](pdf/14.pdf#page=2) · [Volume p. 133](pdf/volume.pdf#page=133) · [TeX L49](notes/14.tex#L49) · [Lean uncovered](FORMALIZATION.md#item-14-3)

Uses [14.1](#item-14-1)

<a id="item-14-4"></a>

### Item 14.4

**Lemma · Localization at a true win**

[Note p. 3](pdf/14.pdf#page=3) · [Volume p. 134](pdf/volume.pdf#page=134) · [TeX L71](notes/14.tex#L71) · [Lean uncovered](FORMALIZATION.md#item-14-4)

Uses none

<a id="item-14-5"></a>

### Item 14.5

**Theorem · Oscillating isolated responses**

[Note p. 4](pdf/14.pdf#page=4) · [Volume p. 135](pdf/volume.pdf#page=135) · [TeX L82](notes/14.tex#L82) · [Lean uncovered](FORMALIZATION.md#item-14-5)

Uses [14.4](#item-14-4)

<a id="item-14-6"></a>

### Item 14.6

**Corollary · A conjugate pair obstruction**

[Note p. 4](pdf/14.pdf#page=4) · [Volume p. 135](pdf/volume.pdf#page=135) · [TeX L110](notes/14.tex#L110) · [Lean uncovered](FORMALIZATION.md#item-14-6)

Uses [14.5](#item-14-5)

<a id="item-14-7"></a>

### Item 14.7

**Corollary · Reflected real tails**

[Note p. 5](pdf/14.pdf#page=5) · [Volume p. 136](pdf/volume.pdf#page=136) · [TeX L117](notes/14.tex#L117) · [Lean uncovered](FORMALIZATION.md#item-14-7)

Uses [14.5](#item-14-5)

<a id="item-14-8"></a>

### Item 14.8

**Proposition · Structural ties**

[Note p. 5](pdf/14.pdf#page=5) · [Volume p. 136](pdf/volume.pdf#page=136) · [TeX L126](notes/14.tex#L126) · [Lean uncovered](FORMALIZATION.md#item-14-8)

Uses [14.4](#item-14-4)

<a id="item-14-9"></a>

### Item 14.9

**Lemma · Two equations with a free multiplier**

[Note p. 5](pdf/14.pdf#page=5) · [Volume p. 136](pdf/volume.pdf#page=136) · [TeX L139](notes/14.tex#L139) · [Lean uncovered](FORMALIZATION.md#item-14-9)

Uses none

## Note 15

[Signed responses at a single change of phase](pdf/15.pdf) · [All notes](#results-and-individual-notes)

The drive, conditional event and observables are fixed in each test. The spectral conclusions use the stated nondegeneracy conditions.

<a id="item-15-1"></a>

### Item 15.1

**Lemma · Changing the law of the union**

[Note p. 1](pdf/15.pdf#page=1) · [Volume p. 138](pdf/volume.pdf#page=138) · [TeX L6](notes/15.tex#L6) · [Lean uncovered](FORMALIZATION.md#item-15-1)

Uses none

<a id="item-15-2"></a>

### Item 15.2

**Theorem · Equal flip masses and path moments**

[Note p. 1](pdf/15.pdf#page=1) · [Volume p. 138](pdf/volume.pdf#page=138) · [TeX L36](notes/15.tex#L36) · [Lean uncovered](FORMALIZATION.md#item-15-2)

Uses [15.1](#item-15-1),[12.1](#item-12-1)

<a id="item-15-3"></a>

### Item 15.3

**Theorem · Obstruction on a bounded vertex set**

[Note p. 2](pdf/15.pdf#page=2) · [Volume p. 139](pdf/volume.pdf#page=139) · [TeX L74](notes/15.tex#L74) · [Lean uncovered](FORMALIZATION.md#item-15-3)

Uses [15.2](#item-15-2)

<a id="item-15-4"></a>

### Item 15.4

**Proposition · Prescribed occupations**

[Note p. 3](pdf/15.pdf#page=3) · [Volume p. 140](pdf/volume.pdf#page=140) · [TeX L91](notes/15.tex#L91) · [Lean uncovered](FORMALIZATION.md#item-15-4)

Uses [12.4](#item-12-4),[12.5](#item-12-5),[12.6](#item-12-6),[12.8](#item-12-8)

<a id="item-15-5"></a>

### Item 15.5

**Lemma · Visibility of a sum of frequencies**

[Note p. 4](pdf/15.pdf#page=4) · [Volume p. 141](pdf/volume.pdf#page=141) · [TeX L111](notes/15.tex#L111) · [Lean uncovered](FORMALIZATION.md#item-15-5)

Uses none

<a id="item-15-6"></a>

### Item 15.6

**Theorem · Isolation with shared exponential modes**

[Note p. 5](pdf/15.pdf#page=5) · [Volume p. 142](pdf/volume.pdf#page=142) · [TeX L123](notes/15.tex#L123) · [Lean uncovered](FORMALIZATION.md#item-15-6)

Uses [15.5](#item-15-5)

<a id="item-15-7"></a>

### Item 15.7

**Corollary · A sufficient amplitude test**

[Note p. 5](pdf/15.pdf#page=5) · [Volume p. 142](pdf/volume.pdf#page=142) · [TeX L142](notes/15.tex#L142) · [Lean uncovered](FORMALIZATION.md#item-15-7)

Uses [15.6](#item-15-6)

<a id="item-15-8"></a>

### Item 15.8

**Lemma · Comparing root displacements**

[Note p. 6](pdf/15.pdf#page=6) · [Volume p. 143](pdf/volume.pdf#page=143) · [TeX L153](notes/15.tex#L153) · [Lean uncovered](FORMALIZATION.md#item-15-8)

Uses none
