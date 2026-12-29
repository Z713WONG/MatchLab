# Assumption register

Each hypothesis is local to its component. Linked source gives all binders and predicates. Boxes may be unverified.

## Local meanings

- **counts** uses H1 for the marked-edge limit and H2 for the density limit with levels fixed first. Both are needed for the same finite witness.
- **reversal** uses H1 for the eight 60-degree inputs and H2 for the eight 90-degree inputs. Each implication uses just its own box.
- **threshold** retains the older statements parametrized by H1 through H4. The later lens, pole continuity and contact substitutions discharge these inputs in the cosine coordinate model.
- **contact** uses H1 for decay at large length, H2 for a reference clamp box, H3 for radial moments, H4 for length coefficients and H5 for the moment bounds used in the loading comparison.
- **ensemble** assumes PoseBounds for H1 and three Cubic estimates for H2.
- **pools** uses H1 for the reference clamp, H2 for leading asymptotics, H3 and H4 for two remainders and H5 for four sector estimates.
- **clusters** uses H1 for separation kernels, H2 for continuity and endpoint signs and H3 for empirical contact coefficients.
- **obstructions** assumes uniform periodic upper bounds and lower semicontinuity (H1), differentiable lower supports for alternation and the wall (H2), and a flat error envelope for a selected period at each nearby scale (H3). The consistency example establishes no physical instance.
- Other components use the local assumptions in the linked types. Neither ideal loss tables nor a bare contrast provide a physical realization by themselves.

## [counts-04](../FORMALIZATION.md#counts-04)

Subset enumeration gives totals 15127 and 4876848 and minimum mismatch four. External calculation only. No additional Lean theorem.



## [counts-07](../FORMALIZATION.md#counts-07)

H1 assumes convergence of the edge at 10N for fixed positive levels. A predicate definition supplies no proof of the input.


- [MatchingEdgeResponse.Family.marginal](../lean/counts/MatchingEdgeResponse/Walls.lean#L110)
- [MatchingEdgeResponse.Family.edgeLimit](../lean/counts/MatchingEdgeResponse/Margins.lean#L12)
- [MatchingEdgeResponse.Family.MarkedConvergence](../lean/counts/MatchingEdgeResponse/Sharpness.lean#L28)

## [counts-08](../FORMALIZATION.md#counts-08)

H2 assumes convergence of the mean divided by 20N at the same levels. A predicate definition supplies no proof of the input.


- [MatchingEdgeResponse.Family.density](../lean/counts/MatchingEdgeResponse/Walls.lean#L114)
- [MatchingEdgeResponse.Family.meanLimit](../lean/counts/MatchingEdgeResponse/Margins.lean#L13)
- [MatchingEdgeResponse.Family.DensityConvergence](../lean/counts/MatchingEdgeResponse/Sharpness.lean#L33)

## [counts-09](../FORMALIZATION.md#counts-09)

H1 and H2 give one simultaneous witness per tolerance and supremum J. Marked and density convergence at fixed positive levels are inputs. Exclusion of equality is unconditional.

counts-07, counts-08, counts-06, counts-12, counts-05, counts-11

## [reversal-08](../FORMALIZATION.md#reversal-08)

H1 specifies eight input intervals at 60 degrees. A predicate definition supplies no proof of the input.


- [PHYS437.PoseCompetition.H1](../lean/reversal/PoseBoxes.lean#L34)

## [reversal-09](../FORMALIZATION.md#reversal-09)

Reference signs and roots assuming the respective pose boxes. Separate boxes for 60 and 90 degrees. Actual membership and the extra mask controls are outside the proof.

reversal-16, reversal-17
- [PHYS437.PoseCompetition.H1](../lean/reversal/PoseBoxes.lean#L34)
- [PHYS437.PoseCompetition.H2](../lean/reversal/PoseBoxes.lean#L81)

## [reversal-12](../FORMALIZATION.md#reversal-12)

Reduction of geometric pose integrals to the finite table. Physical geometry and the mask integral reduction remain on paper. Separate boxes for 60 and 90 degrees. Actual membership and the extra mask controls are outside the proof.



## [reversal-13](../FORMALIZATION.md#reversal-13)

H2 specifies eight input intervals at 90 degrees. A predicate definition supplies no proof of the input.


- [PHYS437.PoseCompetition.H2](../lean/reversal/PoseBoxes.lean#L81)

## [reversal-16](../FORMALIZATION.md#reversal-16)

H1 implies two positive simple crossings and a unique critical multiplier. Separate boxes for 60 and 90 degrees. Actual membership and the extra mask controls are outside the proof.

reversal-12, reversal-08, reversal-07
- [PHYS437.PoseCompetition.H1](../lean/reversal/PoseBoxes.lean#L34)

## [reversal-17](../FORMALIZATION.md#reversal-17)

H2 implies no positive crossing and a unique critical multiplier. Separate boxes for 60 and 90 degrees. Actual membership and the extra mask controls are outside the proof.

reversal-12, reversal-13, reversal-07
- [PHYS437.PoseCompetition.H2](../lean/reversal/PoseBoxes.lean#L81)

## [ensemble-09](../FORMALIZATION.md#ensemble-09)

H1 implies exactly two simple roots for the half-weight scan. The cap law and physical pose inequalities in ensemble H1 are additional inputs.

ensemble.H1

## [ensemble-12](../FORMALIZATION.md#ensemble-12)

H2 implies the local void expansion. The physical void expansion, uniform integration and finite-loading consequences are separate.

ensemble.H2

## [ensemble-13](../FORMALIZATION.md#ensemble-13)

Continuous differentiation and physical realization remain open. Continuous differentiation and physical realization remain open



## [ensemble-14](../FORMALIZATION.md#ensemble-14)

Continuous insertion and grand partition tails remain open. Continuous insertion and grand partition tails remain open



## [ensemble-15](../FORMALIZATION.md#ensemble-15)

Physical cap density and integral enclosures remain open. Physical cap density and integral enclosures remain open



## [ensemble-16](../FORMALIZATION.md#ensemble-16)

Continuous kernels, actual void expansions and integrated signs remain open. Continuous kernels, actual void expansions and integrated signs remain open



## [contact-02](../FORMALIZATION.md#contact-02)

H2 implies reference clamp intervals for q and s equal to two. Contact H2 assumes the reference volume boxes.

contact.H2
- [PHYS437.ContactSynergy.H2](../lean/contact/ContactSynergy/Reference.lean#L33)

## [contact-05](../FORMALIZATION.md#contact-05)

H1 implies the long-chain four-sector ratio. The rare-closure limit assumes contact H1 and numerical coefficient intervals assume H3.

contact.H1
- [PHYS437.ContactSynergy.H1](../lean/contact/ContactSynergy/Chain.lean#L53)

## [contact-06](../FORMALIZATION.md#contact-06)

H3 implies the radial coefficient intervals. The rare-closure limit assumes contact H1 and numerical coefficient intervals assume H3.

contact.H3
- [PHYS437.ContactSynergy.H3](../lean/contact/ContactSynergy/Checks.lean#L9)

## [contact-08](../FORMALIZATION.md#contact-08)

H4 implies the interval for the length ratio. Contact H4 assumes coefficient enclosures.

contact.H4
- [PHYS437.ContactSynergy.H4](../lean/contact/ContactSynergy/Checks.lean#L34)

## [contact-09](../FORMALIZATION.md#contact-09)

H5 implies concavity and endpoint ordering. Contact H5 needs the geometric moments for the prescribed geometry. Endpoint percentages require independent enclosures.

contact.H5
- [PHYS437.ContactSynergy.H5](../lean/contact/ContactSynergy/Loading.lean#L14)

## [threshold-03](../FORMALIZATION.md#threshold-03)

Initial conditional treatment of the sector integrals. Prior conditional form. Use the successor with the companion coordinate lemmas.

threshold.H1
- [PHYS437.BridgeThreshold.Bzero](../lean/threshold/BridgeThreshold/Weights.lean#L13)
- [PHYS437.BridgeThreshold.Nzero](../lean/threshold/BridgeThreshold/Weights.lean#L14)
- [PHYS437.BridgeThreshold.Bphi](../lean/threshold/BridgeThreshold/Weights.lean#L16)
- [PHYS437.BridgeThreshold.Nphi](../lean/threshold/BridgeThreshold/Weights.lean#L18)
- [PHYS437.BridgeThreshold.H1](../lean/threshold/BridgeThreshold/Pose.lean#L17)

## [threshold-05](../FORMALIZATION.md#threshold-05)

Initial capture comparison using H2. Prior conditional form. Use the successor with the companion coordinate lemmas.

threshold.H2
- [PHYS437.BridgeThreshold.H2](../lean/threshold/BridgeThreshold/Overlap.lean#L25)

## [threshold-07](../FORMALIZATION.md#threshold-07)

Initial contact formula under H4. Prior conditional form. Use the successor with the companion coordinate lemmas.

threshold.H4
- [PHYS437.BridgeThreshold.H4](../lean/threshold/BridgeThreshold/Contact.lean#L8)
- [PHYS437.BridgeThreshold.Y](../lean/threshold/BridgeThreshold/Contact.lean#L16)
- [PHYS437.BridgeThreshold.G](../lean/threshold/BridgeThreshold/Contact.lean#L17)

## [threshold-09](../FORMALIZATION.md#threshold-09)

Initial conditional reversal and pole approximation. Prior conditional form. Use the successor with the companion coordinate lemmas.

threshold.H2, threshold.H3, threshold.H4
- [PHYS437.BridgeThreshold.H3](../lean/threshold/BridgeThreshold/Threshold.lean#L11)

## [threshold-11](../FORMALIZATION.md#threshold-11)

Initial lower bounds assuming the lens identity. Prior conditional form. Use the successor with the companion coordinate lemmas.

threshold.H2
- [PHYS437.BridgeThreshold.C](../lean/threshold/BridgeThreshold/Thermodynamics.lean#L96)

## [pools-03](../FORMALIZATION.md#pools-03)

H2 implies the normalized Gaussian leading limit. The Gaussian integrals must supply the leading limits and the four uniform log errors.

pools.H2

## [pools-05](../FORMALIZATION.md#pools-05)

H5 combines four log expansions with remainder at most 4C/t⁴. The Gaussian integrals must supply the leading limits and the four uniform log errors.

pools.H5

## [pools-06](../FORMALIZATION.md#pools-06)

H3 and H4 with strictly ordered second coefficients imply eventual ordering. Derive strict coefficient order and the uniform asymptotics from the integrals.

pools.H3, pools.H4

## [pools-09](../FORMALIZATION.md#pools-09)

H1 gives the calibrated rounding interval at one fifth. Pools H1 requires physical clamp enclosures.

pools.H1

## [clusters-03](../FORMALIZATION.md#clusters-03)

Endpoint bounds and continuity in H2 imply two crossing brackets. Geometric integrals, continuity and endpoint boxes require separate estimates.

clusters.H2

## [clusters-06](../FORMALIZATION.md#clusters-06)

H3 implies two threshold intervals at specified accuracy. The empirical coefficient intervals are inputs. No systematic error guarantee.

clusters.H3

## [clusters-09](../FORMALIZATION.md#clusters-09)

H1 implies redistribution intervals at loading one fifth. The physical kernel and H1 values are external to the finite enumeration.

clusters.H1

## [transverse-06](../FORMALIZATION.md#transverse-06)

Finite counts and five fixed-scale comparisons by rational arithmetic. External calculation only. No additional Lean theorem.



## [obstructions-02](../FORMALIZATION.md#obstructions-02)

H1–H3 give the implication from P1 to L. Supply regularity and support from the actual strip. P1 implies L only with the three component inputs. General L and unrestricted P1 through P3 remain open.

obstructions.H1, obstructions.H2, obstructions.H3

## [obstructions-08](../FORMALIZATION.md#obstructions-08)

External five-cell enumeration and parity control. Related example without an identical numbered statement. External calculation only. No additional Lean theorem.


