# Sixteen independent controls

[Replay and failure codes](README.md) · [Build inventory](BUILDS.md) · [Machine-readable expectations](cases.json)

Each pair has the same imports, context and proof. Only the target changes. Both files establish a witness before the last application. Lean must accept the positive file and report exactly one type mismatch on the final application in the negative file. Source lines start at one. Diagnostic columns start at zero. The rejection tests the application. The separate proof or counterexample explains the mathematical obstruction.

## counts-cell

Swap the two entries for a false cell.

**Witness** · [counts-cell](controls/counts-cell/Positive.lean#L7) proves `MatchingEdgeResponse.cells (2 : Int) 3 [false] = [2,3]`.

**Mutation** · [Line 7](controls/counts-cell/Negative.lean#L7) asks for `MatchingEdgeResponse.cells (2 : Int) 3 [false] = [3,2]`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `counts` component in a fresh output directory.

## reversal-means

Compare the two exact path means (28/25 < 13/10). Exclude the converse after rewriting both values.

**Witness** · [reversal-means](controls/reversal-means/Positive.lean#L15) proves `mean treated line < mean initial line`.

**Mutation** · [Line 15](controls/reversal-means/Negative.lean#L15) asks for `mean initial line < mean treated line`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `reversal` component in a fresh output directory.

## reversal-pose

Reverse the first 60-degree observable under H1. The eight interval inputs remain hypotheses.

**Witness** · [reversal-pose](controls/reversal-pose/Positive.lean#L9) proves `(observe .sixty n (2/5) 1).1 < (observe .sixty m (2/5) 1).1`.

**Mutation** · [Line 9](controls/reversal-pose/Negative.lean#L9) asks for `(observe .sixty m (2/5) 1).1 < (observe .sixty n (2/5) 1).1`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `reversal` component in a fresh output directory.

## threshold-lens

Increase the lens numerator by one.

**Witness** · [threshold-lens](controls/threshold-lens/Positive.lean#L8) proves `lens (2 : ℝ) (217/200) = 207858313/128000000`.

**Mutation** · [Line 8](controls/threshold-lens/Negative.lean#L8) asks for `lens (2 : ℝ) (217/200) = 207858314/128000000`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `threshold` component in a fresh output directory.

## contact-clamp

Substitute a different rational clamp value.

**Witness** · [contact-clamp](controls/contact-clamp/Positive.lean#L8) proves `gamma (1/4) 4 7 5 (3/2) = 145/184`.

**Mutation** · [Line 8](controls/contact-clamp/Negative.lean#L8) asks for `gamma (1/4) 4 7 5 (3/2) = 377/432`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `contact` component in a fresh output directory.

## ensemble-sign

Change the log derivative from negative to positive. Uniqueness rules out both.

**Witness** · [ensemble-sign](controls/ensemble-sign/Positive.lean#L11) proves `HasDerivAt hardLog (-1) 0`.

**Mutation** · [Line 11](controls/ensemble-sign/Negative.lean#L11) asks for `HasDerivAt hardLog (1 : ℝ) 0`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `ensemble` component in a fresh output directory.

## pools-shift

Reverse the comparison with one at shift −1. The ratio is 35/39.

**Witness** · [pools-shift](controls/pools-shift/Positive.lean#L9) proves `synergy referenceBath (shifted (-1)) < 1`.

**Mutation** · [Line 9](controls/pools-shift/Negative.lean#L9) asks for `1 < synergy referenceBath (shifted (-1))`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `pools` component in a fresh output directory.

## geometry-endpoint

Put the enclosed threshold on the wrong side of its strict lower bound.

**Witness** · [geometry-endpoint](controls/geometry-endpoint/Positive.lean#L8) proves `0.50624156485886 < reference / (33/8)`.

**Mutation** · [Line 8](controls/geometry-endpoint/Negative.lean#L8) asks for `reference / (33/8) ≤ 0.50624156485886`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `geometry` component in a fresh output directory.

## clusters-count

Increase the cluster count by one.

**Witness** · [clusters-count](controls/clusters-count/Positive.lean#L8) proves `cluster.length = 270`.

**Mutation** · [Line 8](controls/clusters-count/Negative.lean#L8) asks for `cluster.length = 271`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `clusters` component in a fresh output directory.

## hidden-balance

Remove one true symbol from the claimed multiplicity.

**Witness** · [hidden-balance](controls/hidden-balance/Positive.lean#L9) proves `(word false false).count true = 576`.

**Mutation** · [Line 9](controls/hidden-balance/Negative.lean#L9) asks for `(word false false).count true = 575`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `hidden` component in a fresh output directory.

## transverse-sign

Drop the minus sign in the fixed-activity derivative for q positive. The denominator and h are positive.

**Witness** · [transverse-sign](controls/transverse-sign/Positive.lean#L14) proves `HasDerivAt (h 1) (-1*h 1 q / R 1 q) q`.

**Mutation** · [Line 14](controls/transverse-sign/Negative.lean#L14) asks for `HasDerivAt (h 1) (h 1 q / R 1 q) q`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `transverse` component in a fresh output directory.

## rates-product

Swap the ordering of 1/4 and 27/100.

**Witness** · [rates-product](controls/rates-product/Positive.lean#L9) proves `(1/2 : ℝ)^2 < (3/5)*(9/20)`.

**Mutation** · [Line 9](controls/rates-product/Negative.lean#L9) asks for `(3/5:ℝ)*(9/20) < (1/2)^2`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `rates` component in a fresh output directory.

## stability-shift

Claim acceptance of a graph with first shift 4 instead of a shift bounded by 3. The unmodified graph passes.

**Witness** · [stability-shift](controls/stability-shift/Positive.lean#L17) proves `certify corrupt 106 231 89 187 3 180 = false`.

**Mutation** · [Line 17](controls/stability-shift/Negative.lean#L17) asks for `certify corrupt 106 231 89 187 3 180 = true`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `stability` component in a fresh output directory.

## rings-boundary

Include equality in the strict negative branch. The endpoint witness refutes the universal rule only. Away from Q the tests agree.

**Witness** · [rings-boundary](controls/rings-boundary/Positive.lean#L11) proves `E q v < 0 ↔ Q < q`.

**Mutation** · [Line 11](controls/rings-boundary/Negative.lean#L11) asks for `E q v < 0 ↔ Q ≤ q`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `rings` component in a fresh output directory.

## rays-spacing

Exchange spacings 8 and 7 in the fixed box test. This tests only two pure competitors.

**Witness** · [rays-spacing](controls/rays-spacing/Positive.lean#L10) proves `wins ⟨182597999000000,182598001000000⟩ 8 7 4`.

**Mutation** · [Line 10](controls/rays-spacing/Negative.lean#L10) asks for `wins ⟨182597999000000,182598001000000⟩ 7 8 4`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `rays` component in a fresh output directory.

## obstructions-sign

Flip the polynomial value at the endpoint.

**Witness** · [obstructions-sign](controls/obstructions-sign/Positive.lean#L8) proves `(directPoly 1 ∅).eval 1 = -16`.

**Mutation** · [Line 8](controls/obstructions-sign/Negative.lean#L8) asks for `(directPoly 1 ∅).eval 1 = 16`. The expected error covers `exact witness`, columns 2–15 (exclusive end).

Run the `obstructions` component in a fresh output directory.
