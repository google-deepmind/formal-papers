module

public import PaperLib.Dynamics.Meromorphic.BaranskiSchubert

/-!
# Escaping-Set Dimension Corollaries, Pole-Infinitude Dichotomy, and McMullen's Theorem

This module derives structural consequences of the Barański–Schubert full-dimension theorem
(`Dynamics.dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty`) alongside monotonicity
transfers from escaping sets to threshold eventually-large sets, strictly under standard Lean
axioms:

1. **Monotonicity transfer to threshold eventually-large sets**:
   Because $\mathcal{I}(f) \subseteq \mathcal{I}_R(f) \subseteq \mathbb{C}$ for every
   $R \in \mathbb{R}$, $\dim_{\mathrm{H}}(\mathcal{I}(f)) \le \dim_{\mathrm{H}}(\mathcal{I}_R(f))
   \le 2$, so $\dim_{\mathrm{H}}(\mathcal{I}(f)) = 2$ forces
   $\dim_{\mathrm{H}}(\mathcal{I}_R(f)) = 2$ for all $R \in \mathbb{R}$
   (`Dynamics.dimH_meromorphicEventuallyLargeSet_ge_dimH_escapingSet`,
   `Dynamics.dimH_meromorphicEventuallyLargeSet_eq_two_of_dimH_escapingSet_eq_two`,
   `Dynamics.dimH_meromorphicEventuallyLargeSet_mul_two`).
2. **Consequences of the Barański–Schubert theorem**:
   - Full Hausdorff dimension $\dim_{\mathrm{H}}(\mathcal{I}_R(f)) = 2$ at every threshold
     $R \in \mathbb{R}$ when $\infty$ is a meromorphic asymptotic value
     (`Dynamics.dimH_meromorphicEventuallyLargeSet_eq_two_of_asymptoticValue_infty`).
   - **Asymptotic-value and pole-infinitude dichotomy for $\dim_{\mathrm{H}}(\mathcal{I}(f)) < 2$**:
     for every transcendental meromorphic function $f \in \mathcal{B}$ of finite Nevanlinna order,
     $\dim_{\mathrm{H}}(\mathcal{I}(f)) < 2$ rules out $\infty$ as a meromorphic asymptotic value
     (`Dynamics.not_isMeromorphicAsymptoticValue_infty_of_dimH_lt_two`) and forces $\mathcal{P}(f)$
     to be infinite via Iversen's theorem (`Dynamics.infinite_meromorphicPoles_of_dimH_lt_two`).
   - **Finite-pole and entire maps in class $\mathcal{B}$**: every transcendental meromorphic
     function $f \in \mathcal{B}$ of finite Nevanlinna order with finitely many poles — and in
     particular every transcendental entire function $f \in \mathcal{B}$ of finite Nevanlinna
     order — satisfies $\dim_{\mathrm{H}}(\mathcal{I}(f)) = \dim_{\mathrm{H}}(\mathcal{I}_R(f)) = 2$
     (`Dynamics.dimH_meromorphicEscapingSet_eq_two_of_finite_poles`,
     `Dynamics.dimH_meromorphicEventuallyLargeSet_eq_two_of_finite_poles`,
     `Dynamics.dimH_meromorphicEscapingSet_eq_two_of_differentiable`,
     `Dynamics.dimH_meromorphicEventuallyLargeSet_eq_two_of_differentiable`).
   - **McMullen's theorem for the complex exponential (1987)**:
     $\dim_{\mathrm{H}}(\mathcal{I}(\exp)) = \dim_{\mathrm{H}}(\mathcal{I}_R(\exp)) = 2$
     (`Dynamics.dimH_meromorphicEscapingSet_exp`,
     `Dynamics.dimH_meromorphicEventuallyLargeSet_exp`).

## Main declarations

* `Dynamics.dimH_meromorphicEventuallyLargeSet_ge_dimH_escapingSet`,
  `Dynamics.dimH_meromorphicEventuallyLargeSet_eq_two_of_dimH_escapingSet_eq_two`,
  `Dynamics.dimH_meromorphicEventuallyLargeSet_mul_two`
* `Dynamics.dimH_meromorphicEventuallyLargeSet_eq_two_of_asymptoticValue_infty`
* `Dynamics.not_isMeromorphicAsymptoticValue_infty_of_dimH_lt_two`,
  `Dynamics.infinite_meromorphicPoles_of_dimH_lt_two`
* `Dynamics.dimH_meromorphicEscapingSet_eq_two_of_finite_poles`,
  `Dynamics.dimH_meromorphicEventuallyLargeSet_eq_two_of_finite_poles`,
  `Dynamics.dimH_meromorphicEscapingSet_eq_two_of_differentiable`,
  `Dynamics.dimH_meromorphicEventuallyLargeSet_eq_two_of_differentiable`
* `Dynamics.dimH_meromorphicEscapingSet_exp`,
  `Dynamics.dimH_meromorphicEventuallyLargeSet_exp`

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace Dynamics

open Filter Metric OnePoint Real Set Topology ValueDistribution
open scoped ENNReal

/-! ### Section 1: Monotonicity Transfer to Eventually-Large Sets -/

section EventuallyLargeTransfer

/-- For every `f : ℂ → ℂ` and every threshold `R : ℝ`, the Hausdorff dimension of
`meromorphicEventuallyLargeSet f R` is at least `dimH (meromorphicEscapingSet f)`. -/
theorem dimH_meromorphicEventuallyLargeSet_ge_dimH_escapingSet (f : ℂ → ℂ) (R : ℝ) :
    dimH (meromorphicEscapingSet f) ≤ dimH (meromorphicEventuallyLargeSet f R) :=
  dimH_mono (meromorphicEscapingSet_subset_meromorphicEventuallyLargeSet f R)

/-- Dimension pinching: whenever `dimH (meromorphicEscapingSet f) = 2`, every threshold
eventually-large set `meromorphicEventuallyLargeSet f R` also has Hausdorff dimension `2`. -/
theorem dimH_meromorphicEventuallyLargeSet_eq_two_of_dimH_escapingSet_eq_two {f : ℂ → ℂ}
    (hdim : dimH (meromorphicEscapingSet f) = 2) (R : ℝ) :
    dimH (meromorphicEventuallyLargeSet f R) = 2 :=
  le_antisymm (dimH_meromorphicEventuallyLargeSet_le_two f R)
    (hdim ▸ dimH_meromorphicEventuallyLargeSet_ge_dimH_escapingSet f R)

/-- Active witness for threshold eventually-large sets: for every `R : ℝ`,
`dimH (meromorphicEventuallyLargeSet (fun z ↦ 2 * z) R) = 2`. -/
@[simp]
theorem dimH_meromorphicEventuallyLargeSet_mul_two (R : ℝ) :
    dimH (meromorphicEventuallyLargeSet (fun z : ℂ ↦ 2 * z) R) = 2 :=
  dimH_meromorphicEventuallyLargeSet_eq_two_of_dimH_escapingSet_eq_two
    dimH_meromorphicEscapingSet_mul_two R

end EventuallyLargeTransfer

/-! ### Section 2: Consequences of the Barański–Schubert Theorem -/

section BaranskiSchubertCorollaries

/-- Every threshold eventually-large set `meromorphicEventuallyLargeSet f R` (`R : ℝ`) of a
transcendental meromorphic function `f ∈ B` of finite Nevanlinna order admitting `∞` as a
meromorphic asymptotic value has full Hausdorff dimension `2`. -/
theorem dimH_meromorphicEventuallyLargeSet_eq_two_of_asymptoticValue_infty {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f)
    (hav : IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) (R : ℝ) :
    dimH (meromorphicEventuallyLargeSet f R) = 2 :=
  dimH_meromorphicEventuallyLargeSet_eq_two_of_dimH_escapingSet_eq_two
    (dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty f hf_tr hf_ord hfB hav) R

/-- Contrapositive of the Barański–Schubert full-dimension theorem: if `f ∈ B` is transcendental of
finite Nevanlinna order and `dimH (meromorphicEscapingSet f) < 2`, then `∞` is not a meromorphic
asymptotic value of `f`. -/
theorem not_isMeromorphicAsymptoticValue_infty_of_dimH_lt_two {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f)
    (hdim : dimH (meromorphicEscapingSet f) < 2) :
    ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) := fun hav ↦
  hdim.ne (dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty f hf_tr hf_ord hfB hav)

/-- **Pole-infinitude consequence of sub-maximal escaping dimension.** Every transcendental
meromorphic function `f ∈ B` of finite Nevanlinna order satisfying
`dimH (meromorphicEscapingSet f) < 2` has infinitely many poles. -/
theorem infinite_meromorphicPoles_of_dimH_lt_two {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f)
    (hdim : dimH (meromorphicEscapingSet f) < 2) :
    (meromorphicPoles f).Infinite :=
  infinite_meromorphicPoles_of_inClassB_of_not_asymptoticValue_infty hf_tr hfB
    (not_isMeromorphicAsymptoticValue_infty_of_dimH_lt_two hf_tr hf_ord hfB hdim)

/-- Every transcendental meromorphic function `f ∈ B` of finite Nevanlinna order with finitely many
poles has escaping set of full planar Hausdorff dimension `2`. -/
theorem dimH_meromorphicEscapingSet_eq_two_of_finite_poles {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f)
    (hfin : (meromorphicPoles f).Finite) :
    dimH (meromorphicEscapingSet f) = 2 :=
  dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty f hf_tr hf_ord hfB
    (isMeromorphicAsymptoticValue_infty_of_inClassB_of_finite_poles hf_tr hfB hfin)

/-- Every threshold eventually-large set `meromorphicEventuallyLargeSet f R` of a transcendental
meromorphic function `f ∈ B` of finite Nevanlinna order with finitely many poles has Hausdorff
dimension `2`. -/
theorem dimH_meromorphicEventuallyLargeSet_eq_two_of_finite_poles {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f)
    (hfin : (meromorphicPoles f).Finite) (R : ℝ) :
    dimH (meromorphicEventuallyLargeSet f R) = 2 :=
  dimH_meromorphicEventuallyLargeSet_eq_two_of_dimH_escapingSet_eq_two
    (dimH_meromorphicEscapingSet_eq_two_of_finite_poles hf_tr hf_ord hfB hfin) R

/-- **Barański–Schubert full-dimension theorem for entire functions in class $\mathcal{B}$.** Every
transcendental entire (`Differentiable ℂ f`) function of finite Nevanlinna order belonging to the
Eremenko–Lyubich class $\mathcal{B}$ has escaping set of Hausdorff dimension `2`. -/
theorem dimH_meromorphicEscapingSet_eq_two_of_differentiable {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f)
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f) :
    dimH (meromorphicEscapingSet f) = 2 :=
  dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty f hf_tr hf_ord hfB
    (isMeromorphicAsymptoticValue_infty_of_differentiable_of_inClassB hf_diff hf_tr hfB)

/-- Every threshold eventually-large set `meromorphicEventuallyLargeSet f R` of a transcendental
entire (`Differentiable ℂ f`) function of finite Nevanlinna order in class $\mathcal{B}$ has
Hausdorff dimension `2`. -/
theorem dimH_meromorphicEventuallyLargeSet_eq_two_of_differentiable {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f)
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f) (R : ℝ) :
    dimH (meromorphicEventuallyLargeSet f R) = 2 :=
  dimH_meromorphicEventuallyLargeSet_eq_two_of_dimH_escapingSet_eq_two
    (dimH_meromorphicEscapingSet_eq_two_of_differentiable hf_diff hf_tr hf_ord hfB) R

/-- **McMullen's theorem (1987).** The escaping set of the complex exponential `Complex.exp` has
full planar Hausdorff dimension `2`
(C. McMullen, *Area and Hausdorff dimension of Julia sets of entire functions*, Trans. Amer. Math.
Soc. **300**(1) (1987), 329–342). -/
theorem dimH_meromorphicEscapingSet_exp :
    dimH (meromorphicEscapingSet Complex.exp) = 2 :=
  dimH_meromorphicEscapingSet_eq_two_of_differentiable
    Complex.differentiable_exp isTranscendental_exp isFiniteNevanlinnaOrder_cexp inClassB_exp

/-- Every threshold eventually-large set `meromorphicEventuallyLargeSet Complex.exp R` (`R : ℝ`) of
the complex exponential has Hausdorff dimension `2`. -/
theorem dimH_meromorphicEventuallyLargeSet_exp (R : ℝ) :
    dimH (meromorphicEventuallyLargeSet Complex.exp R) = 2 :=
  dimH_meromorphicEventuallyLargeSet_eq_two_of_dimH_escapingSet_eq_two
    dimH_meromorphicEscapingSet_exp R

end BaranskiSchubertCorollaries

end Dynamics
