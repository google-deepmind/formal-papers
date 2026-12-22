module

public import PaperLib.Dynamics.Semigroup.DiscreteExponentialAttractor
public import PaperLib.Dynamics.Semigroup.EventualSemiflow
public import PaperLib.Dynamics.Semigroup.ExponentialAttraction

import PaperLib.Dynamics.Semigroup.GlobalAttractor

/-!
# Continuous-Time Exponential Attractors, Hölder Lifting, and Banach Existence

This module develops global and relative continuous-time exponential attractors (inertial sets) for
one-parameter dynamical families `S : ℝ → H → H` on pseudometric spaces, metric spaces, seminormed
additive commutative groups, and real seminormed and normed spaces:
1. Global exponential attractors (`Dynamics.Semigroup.IsExponentialAttractor`) and relative
   exponential attractors (`Dynamics.Semigroup.IsExponentialAttractorOn`), dissipativity
   consequences (`Dynamics.Semigroup.IsExponentialAttractor.hasCompactAttractingSet`,
   `Dynamics.Semigroup.IsExponentialAttractor.isUltimatelyDissipative`), real Hausdorff semidistance
   equivalences (`Dynamics.Semigroup.isExponentialAttractor_iff_hausdorffSemidist`,
   `Dynamics.Semigroup.isExponentialAttractorOn_iff_hausdorffSemidist`), and pushforward under
   Hölder semiconjugacies
   (`Dynamics.Semigroup.isExponentialAttractor_image_of_holder_semiconjugacy`,
   `Dynamics.Semigroup.IsExponentialAttractor.upperBoxDim_image_le`).
2. Inclusion $A \subseteq \mathfrak{E}$ and finite upper box-counting dimension inheritance for
   compact global attractors and relative compact global attractors on metric spaces
   (`Dynamics.Semigroup.IsCompactGlobalAttractor.subset_of_isExponentialAttractor`,
   `Dynamics.Semigroup.IsCompactGlobalAttractorOn.subset_of_isExponentialAttractorOn`), plus the
   monotone norm-radius equivalence
   (`Dynamics.Semigroup.isExponentialAttractor_iff_monotone_radius`) on seminormed additive
   commutative groups.
3. Continuous-time lifted exponential attractors `Dynamics.Semigroup.liftedExponentialAttractor`
   ($\mathfrak{E} = S([a, a + t^*] \times \mathfrak{E}_{\mathrm{d}})$), forward invariance via
   `Dynamics.Semigroup.semigroup_add_nat_mul_apply`, separate-to-joint $(\alpha, \beta)$-Hölder
   regularity (`Dynamics.Semigroup.dist_uncurry_le_of_holder_time_space`), compactness, explicit
   upper box-counting dimension bound
   (`Dynamics.Semigroup.upperBoxDim_liftedExponentialAttractor_le`), lifting to a relative
   exponential attractor (`Dynamics.Semigroup.isExponentialAttractorOn_liftedExponentialAttractor`),
   and global upgrade (`Dynamics.Semigroup.IsExponentialAttractorOn.to_isExponentialAttractor`).
4. The end-to-end Banach continuous-time smoothing-plus-contraction existence theorem on
   $[t^*, 2t^*]$ (`Dynamics.Semigroup.exists_isExponentialAttractor_of_decomposition`), accompanied
   by zero-dimensional, positive-dimensional ($[0, 1] \subseteq \mathbb{R}$), and `[Nontrivial]`
   negative witnesses via `PaperLib.Dynamics.Semigroup.expContractionFlow`.

## Main declarations

- `Dynamics.Semigroup.IsExponentialAttractor`, `Dynamics.Semigroup.IsExponentialAttractorOn`,
  `Dynamics.Semigroup.isExponentialAttractor_iff_hausdorffSemidist`,
  `Dynamics.Semigroup.isExponentialAttractorOn_iff_hausdorffSemidist`,
  `Dynamics.Semigroup.isExponentialAttractor_image_of_holder_semiconjugacy`,
  `Dynamics.Semigroup.IsExponentialAttractor.upperBoxDim_image_le`: global and relative exponential
  attractors, real Hausdorff semidistance characterizations, and Hölder semiconjugacy pushforward.
- `Dynamics.Semigroup.IsCompactGlobalAttractor.subset_of_isExponentialAttractor`,
  `Dynamics.Semigroup.IsCompactGlobalAttractor.hasFiniteUpperBoxDim_of_isExponentialAttractor`,
  `Dynamics.Semigroup.IsCompactGlobalAttractor.upperBoxDim_le_of_isExponentialAttractor`,
  `Dynamics.Semigroup.IsCompactGlobalAttractorOn.subset_of_isExponentialAttractorOn`,
  `Dynamics.Semigroup.IsCompactGlobalAttractorOn.hasFiniteUpperBoxDim_of_isExponentialAttractorOn`,
  `Dynamics.Semigroup.IsCompactGlobalAttractorOn.upperBoxDim_le_of_isExponentialAttractorOn`:
  inclusion and finite upper box-counting dimension inheritance for compact global attractors.
- `Dynamics.Semigroup.isExponentialAttractor_iff_monotone_radius`: monotone norm-radius
  characterization on seminormed additive commutative groups.
- `Dynamics.Semigroup.liftedExponentialAttractor`,
  `Dynamics.Semigroup.isForwardInvariant_liftedExponentialAttractor`,
  `Dynamics.Semigroup.isCompact_liftedExponentialAttractor`,
  `Dynamics.Semigroup.hasFiniteUpperBoxDim_liftedExponentialAttractor`,
  `Dynamics.Semigroup.upperBoxDim_liftedExponentialAttractor_le`,
  `Dynamics.Semigroup.isExponentialAttractorOn_liftedExponentialAttractor`,
  `Dynamics.Semigroup.IsExponentialAttractorOn.to_isExponentialAttractor`: continuous-time Hölder
  lifting over $[a, a + t^*]$ and global upgrade.
- `Dynamics.Semigroup.exists_isExponentialAttractor_of_decomposition`: end-to-end Banach
  continuous-time exponential attractor existence theorem.
- `Dynamics.Semigroup.isExponentialAttractor_singleton_zero_expContractionFlow`,
  `Dynamics.Semigroup.isExponentialAttractorOn_singleton_zero_expContractionFlow`,
  `Dynamics.Semigroup.isExponentialAttractor_Icc_expContractionFlow`,
  `Dynamics.Semigroup.not_isExponentialAttractorOn_singleton_zero_expContractionFlow_zero`,
  `Dynamics.Semigroup.not_isExponentialAttractor_singleton_zero_expContractionFlow_zero`: positive
  and `[Nontrivial]` negative witnesses on real normed spaces.

## References

* Radoslaw Czaja, Stefanie Sonner, *A panoramic view of exponential attractors*,
  arXiv:2506.10388 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Global and relative exponential attractors and Hölder semiconjugacy pushforward -/

section ExponentialAttractorPseudoMetric

open Set Bornology

variable {H : Type*} [PseudoMetricSpace H]

/-- An **exponential attractor** (or inertial set) for $S : \mathbb{R} \to H \to H$ on a
pseudometric space $H$ is a compact, nonempty subset $\mathfrak{E} \subseteq H$ of finite upper
box-counting dimension that is forward invariant under $S$ ($S_t(\mathfrak{E}) \subseteq
\mathfrak{E}$ for all $t \ge 0$) and is an exponentially attracting set for $S$. -/
def IsExponentialAttractor (S : ℝ → H → H) (E : Set H) : Prop :=
  IsCompact E ∧ E.Nonempty ∧ Metric.HasFiniteUpperBoxDim E ∧ IsForwardInvariant S E ∧
    IsExponentiallyAttractingSet S E

/-- Function-level definitional equality for `Dynamics.Semigroup.IsExponentialAttractor`. -/
lemma isExponentialAttractor_def :
    IsExponentialAttractor (H := H) =
      fun S E ↦ IsCompact E ∧ E.Nonempty ∧ Metric.HasFiniteUpperBoxDim E ∧
        IsForwardInvariant S E ∧ IsExponentiallyAttractingSet S E :=
  rfl

/-- Unfolding characterization of `Dynamics.Semigroup.IsExponentialAttractor`. -/
@[simp, grind =]
lemma isExponentialAttractor_iff {S : ℝ → H → H} {E : Set H} :
    IsExponentialAttractor S E ↔
      IsCompact E ∧ E.Nonempty ∧ Metric.HasFiniteUpperBoxDim E ∧ IsForwardInvariant S E ∧
        IsExponentiallyAttractingSet S E :=
  Iff.rfl

/-- Compactness of an exponential attractor. -/
lemma IsExponentialAttractor.isCompact {S : ℝ → H → H} {E : Set H}
    (hE : IsExponentialAttractor S E) : IsCompact E :=
  hE.1

/-- Nonemptiness of an exponential attractor. -/
lemma IsExponentialAttractor.nonempty {S : ℝ → H → H} {E : Set H}
    (hE : IsExponentialAttractor S E) : E.Nonempty :=
  hE.2.1

/-- Finite upper box-counting dimension of an exponential attractor. -/
lemma IsExponentialAttractor.hasFiniteUpperBoxDim {S : ℝ → H → H} {E : Set H}
    (hE : IsExponentialAttractor S E) : Metric.HasFiniteUpperBoxDim E :=
  hE.2.2.1

/-- Forward invariance of an exponential attractor. -/
lemma IsExponentialAttractor.isForwardInvariant {S : ℝ → H → H} {E : Set H}
    (hE : IsExponentialAttractor S E) : IsForwardInvariant S E :=
  hE.2.2.2.1

/-- Every exponential attractor is an exponentially attracting set. -/
lemma IsExponentialAttractor.isExponentiallyAttractingSet {S : ℝ → H → H} {E : Set H}
    (hE : IsExponentialAttractor S E) : IsExponentiallyAttractingSet S E :=
  hE.2.2.2.2

/-- Every exponential attractor uniformly attracts all bounded subsets of $H$. -/
theorem IsExponentialAttractor.uniformlyAttracts {S : ℝ → H → H} {E B : Set H}
    (hE : IsExponentialAttractor S E) (hB : IsBounded B) : UniformlyAttracts S E B :=
  hE.isExponentiallyAttractingSet.uniformlyAttracts hB

/-- Every dynamical family admitting an exponential attractor has a compact attracting set
(`PaperLib.Dynamics.Semigroup.HasCompactAttractingSet`). -/
theorem IsExponentialAttractor.hasCompactAttractingSet {S : ℝ → H → H} {E : Set H}
    (hE : IsExponentialAttractor S E) : HasCompactAttractingSet S :=
  hasCompactAttractingSet_iff.mpr
    ⟨E, hE.isCompact, fun D (hD : IsBounded D) ↦ hE.uniformlyAttracts hD⟩

/-- Every dynamical family admitting an exponential attractor is ultimately dissipative
(`PaperLib.Dynamics.Semigroup.IsUltimatelyDissipative`). -/
theorem IsExponentialAttractor.isUltimatelyDissipative {S : ℝ → H → H} {E : Set H}
    (hE : IsExponentialAttractor S E) : IsUltimatelyDissipative S :=
  hE.isExponentiallyAttractingSet.isUltimatelyDissipative hE.isCompact.isBounded hE.nonempty

/-- Real Hausdorff semidistance characterization of `Dynamics.Semigroup.IsExponentialAttractor`. -/
theorem isExponentialAttractor_iff_hausdorffSemidist {S : ℝ → H → H} {E : Set H} :
    IsExponentialAttractor S E ↔
      IsCompact E ∧ E.Nonempty ∧ Metric.HasFiniteUpperBoxDim E ∧ IsForwardInvariant S E ∧
        ∃ ω > 0, ∀ B : Set H, IsBounded B → ∃ C ≥ 0, ∀ ⦃t : ℝ⦄, 0 ≤ t →
          IsBounded (S t '' B) ∧
            Metric.hausdorffSemidist (S t '' B) E ≤ C * Real.exp (-ω * t) := by
  rw [isExponentialAttractor_iff]
  refine and_congr_right fun hcomp ↦ and_congr_right fun hne ↦
    and_congr_right' (and_congr_right' ?_)
  simp_rw [isExponentiallyAttractingSet_iff,
    exponentiallyAttractsAtRate_iff_hausdorffSemidist hcomp.isBounded hne]

/-- A subset $\mathfrak{E} \subseteq H$ of a pseudometric space $H$ is an **exponential attractor
relative to $X \subseteq H$** for $S : \mathbb{R} \to H \to H$ if $\mathfrak{E} \subseteq X$ is
compact, nonempty, has finite upper box-counting dimension, is forward invariant under $S$, and
exponentially attracts $X$ at some strictly positive rate $\omega > 0$. -/
def IsExponentialAttractorOn (S : ℝ → H → H) (X E : Set H) : Prop :=
  E ⊆ X ∧ IsCompact E ∧ E.Nonempty ∧ Metric.HasFiniteUpperBoxDim E ∧ IsForwardInvariant S E ∧
    ∃ ω > 0, ExponentiallyAttractsAtRate S E X ω

/-- Function-level definitional equality for `Dynamics.Semigroup.IsExponentialAttractorOn`. -/
lemma isExponentialAttractorOn_def :
    IsExponentialAttractorOn (H := H) =
      fun S X E ↦ E ⊆ X ∧ IsCompact E ∧ E.Nonempty ∧ Metric.HasFiniteUpperBoxDim E ∧
        IsForwardInvariant S E ∧ ∃ ω > 0, ExponentiallyAttractsAtRate S E X ω :=
  rfl

/-- Unfolding characterization of `Dynamics.Semigroup.IsExponentialAttractorOn`. -/
@[simp, grind =]
lemma isExponentialAttractorOn_iff {S : ℝ → H → H} {X E : Set H} :
    IsExponentialAttractorOn S X E ↔
      E ⊆ X ∧ IsCompact E ∧ E.Nonempty ∧ Metric.HasFiniteUpperBoxDim E ∧ IsForwardInvariant S E ∧
        ∃ ω > 0, ExponentiallyAttractsAtRate S E X ω :=
  Iff.rfl

/-- Subset inclusion $\mathfrak{E} \subseteq X$ for an exponential attractor relative to $X$. -/
lemma IsExponentialAttractorOn.subset {S : ℝ → H → H} {X E : Set H}
    (hE : IsExponentialAttractorOn S X E) : E ⊆ X :=
  hE.1

/-- Compactness of a relative exponential attractor. -/
lemma IsExponentialAttractorOn.isCompact {S : ℝ → H → H} {X E : Set H}
    (hE : IsExponentialAttractorOn S X E) : IsCompact E :=
  hE.2.1

/-- Nonemptiness of a relative exponential attractor. -/
lemma IsExponentialAttractorOn.nonempty {S : ℝ → H → H} {X E : Set H}
    (hE : IsExponentialAttractorOn S X E) : E.Nonempty :=
  hE.2.2.1

/-- Finite upper box-counting dimension of a relative exponential attractor. -/
lemma IsExponentialAttractorOn.hasFiniteUpperBoxDim {S : ℝ → H → H} {X E : Set H}
    (hE : IsExponentialAttractorOn S X E) : Metric.HasFiniteUpperBoxDim E :=
  hE.2.2.2.1

/-- Forward invariance of a relative exponential attractor. -/
lemma IsExponentialAttractorOn.isForwardInvariant {S : ℝ → H → H} {X E : Set H}
    (hE : IsExponentialAttractorOn S X E) : IsForwardInvariant S E :=
  hE.2.2.2.2.1

/-- Exponential attraction rate witness for an exponential attractor relative to $X$. -/
lemma IsExponentialAttractorOn.exists_rate {S : ℝ → H → H} {X E : Set H}
    (hE : IsExponentialAttractorOn S X E) : ∃ ω > 0, ExponentiallyAttractsAtRate S E X ω :=
  hE.2.2.2.2.2

/-- Every exponential attractor relative to $X$ uniformly attracts $X$. -/
theorem IsExponentialAttractorOn.uniformlyAttracts {S : ℝ → H → H} {X E : Set H}
    (hE : IsExponentialAttractorOn S X E) : UniformlyAttracts S E X :=
  let ⟨ω, hω, hattr⟩ := hE.exists_rate
  hattr.uniformlyAttracts (ω := ω) hω

/-- Real Hausdorff semidistance characterization of `Dynamics.Semigroup.IsExponentialAttractorOn`.
-/
theorem isExponentialAttractorOn_iff_hausdorffSemidist {S : ℝ → H → H} {X E : Set H} :
    IsExponentialAttractorOn S X E ↔
      E ⊆ X ∧ IsCompact E ∧ E.Nonempty ∧ Metric.HasFiniteUpperBoxDim E ∧ IsForwardInvariant S E ∧
        ∃ ω > 0, ∃ C ≥ 0, ∀ ⦃t : ℝ⦄, 0 ≤ t →
          IsBounded (S t '' X) ∧
            Metric.hausdorffSemidist (S t '' X) E ≤ C * Real.exp (-ω * t) := by
  rw [isExponentialAttractorOn_iff]
  refine and_congr_right' (and_congr_right fun hcomp ↦ and_congr_right fun hne ↦
    and_congr_right' (and_congr_right' ?_))
  simp_rw [exponentiallyAttractsAtRate_iff_hausdorffSemidist hcomp.isBounded hne]

/-- **Hölder semiconjugacy pushforward of an exponential attractor**: if $\mathfrak{E} \subseteq H$
is compact, nonempty, of finite upper box-counting dimension, and forward invariant under $S$,
$\Lambda : H \to V$ satisfies $d_V(\Lambda(x), \Lambda(y)) \le L d_H(x, y)^\theta$ on
$\mathfrak{E}$ ($L \ge 0$, $\theta > 0$) and $S'_t(\Lambda(z)) = \Lambda(S_t(z))$ for all $t \ge 0$
and $z \in \mathfrak{E}$, $S'_{t + s}(B) \subseteq S'_t(S'_s(B))$ on bounded sets $B \subseteq V$,
and every bounded subset of $V$ is exponentially attracted to $\Lambda(\mathfrak{E})$ under $S'$ at
some (possibly set-dependent) rate, then $\Lambda(\mathfrak{E})$ is an exponential attractor for
$S'$. -/
theorem isExponentialAttractor_image_of_holder_semiconjugacy {V : Type*} [PseudoMetricSpace V]
    {S : ℝ → H → H} {S' : ℝ → V → V} {Λ : H → V} {E : Set H}
    (hE_comp : IsCompact E) (hE_ne : E.Nonempty) (hE_dim : Metric.HasFiniteUpperBoxDim E)
    (hE_inv : IsForwardInvariant S E) {L θ : ℝ} (hL : 0 ≤ L) (hθ : 0 < θ)
    (hΛ : ∀ x ∈ E, ∀ y ∈ E, dist (Λ x) (Λ y) ≤ L * dist x y ^ θ)
    (hconj : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ z ∈ E, S' t (Λ z) = Λ (S t z))
    (hS'_sub : ∀ {B : Set V}, IsBounded B →
      ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → S' (t + s) '' B ⊆ S' t '' (S' s '' B))
    (hattr : ∀ B : Set V, IsBounded B → ∃ ω > 0, ExponentiallyAttractsAtRate S' (Λ '' E) B ω) :
    IsExponentialAttractor S' (Λ '' E) := by
  have himg_comp : IsCompact (Λ '' E) :=
    hE_comp.image_of_continuousOn (Metric.continuousOn_of_dist_le_mul_rpow hL hθ hΛ)
  have himg_ne : (Λ '' E).Nonempty := hE_ne.image Λ
  exact ⟨himg_comp, himg_ne, hE_dim.image_of_dist_le_mul_rpow hL hθ hΛ,
    isForwardInvariant_image_of_semiconjugacy hE_inv hconj,
    isExponentiallyAttractingSet_of_forall_isBounded_exists_rate hS'_sub
      himg_comp.isBounded himg_ne hattr⟩

/-- Upper box-counting dimension bound
$\overline{\dim}_{\mathrm{B}}(\Lambda(\mathfrak{E})) \le
\theta^{-1} \overline{\dim}_{\mathrm{B}}(\mathfrak{E})$ for the $(L, \theta)$-Hölder image
($L \ge 0$, $\theta > 0$) of an exponential attractor $\mathfrak{E} \subseteq H$. -/
theorem IsExponentialAttractor.upperBoxDim_image_le {V : Type*} [PseudoMetricSpace V]
    {S : ℝ → H → H} {E : Set H} (hE : IsExponentialAttractor S E) {Λ : H → V} {L θ : ℝ}
    (hL : 0 ≤ L) (hθ : 0 < θ) (hΛ : ∀ x ∈ E, ∀ y ∈ E, dist (Λ x) (Λ y) ≤ L * dist x y ^ θ) :
    Metric.realUpperBoxDim (Λ '' E) ≤ θ⁻¹ * Metric.realUpperBoxDim E :=
  Metric.realUpperBoxDim_image_le_of_dist_le_mul_rpow hL hθ hΛ hE.hasFiniteUpperBoxDim

end ExponentialAttractorPseudoMetric

/-! ### Global attractor inclusion and finite box-counting dimension inheritance -/

section ExponentialAttractorMetric

variable {H : Type*} [MetricSpace H]

/-- **Global attractor inclusion in any exponential attractor**: on a metric space $H$, if $A$ is a
compact global attractor of $S$ and $\mathfrak{E}$ is an exponential attractor of $S$, then
$A \subseteq \mathfrak{E}$. -/
theorem IsCompactGlobalAttractor.subset_of_isExponentialAttractor {S : ℝ → H → H}
    {A E : Set H} (hA : IsCompactGlobalAttractor S A) (hE : IsExponentialAttractor S E) :
    A ⊆ E :=
  subset_of_isStrictlyInvariant_of_uniformlyAttracts hA.isStrictlyInvariant hE.isCompact.isClosed
    (hE.uniformlyAttracts hA.isCompact.isBounded)

/-- **Finite upper box-counting dimension of the compact global attractor**: on a metric space $H$,
if $S$ admits both a compact global attractor $A$ and an exponential attractor $\mathfrak{E}$, then
$A$ has finite upper box-counting dimension. -/
theorem IsCompactGlobalAttractor.hasFiniteUpperBoxDim_of_isExponentialAttractor {S : ℝ → H → H}
    {A E : Set H} (hA : IsCompactGlobalAttractor S A) (hE : IsExponentialAttractor S E) :
    Metric.HasFiniteUpperBoxDim A :=
  hE.hasFiniteUpperBoxDim.mono (IsCompactGlobalAttractor.subset_of_isExponentialAttractor hA hE)

/-- Upper box-counting dimension bound
$\overline{\dim}_{\mathrm{B}}(A) \le \overline{\dim}_{\mathrm{B}}(\mathfrak{E})$ for a compact
global attractor $A$ and exponential attractor $\mathfrak{E}$ of $S$ on a metric space $H$. -/
theorem IsCompactGlobalAttractor.upperBoxDim_le_of_isExponentialAttractor {S : ℝ → H → H}
    {A E : Set H} (hA : IsCompactGlobalAttractor S A) (hE : IsExponentialAttractor S E) :
    Metric.realUpperBoxDim A ≤ Metric.realUpperBoxDim E :=
  Metric.realUpperBoxDim_mono_of_hasFiniteUpperBoxDim
    (IsCompactGlobalAttractor.subset_of_isExponentialAttractor hA hE) hE.hasFiniteUpperBoxDim

/-- Relative inclusion $A \subseteq \mathfrak{E}$ for a compact global attractor $A$ and exponential
attractor $\mathfrak{E}$ of $S$ relative to $X \subseteq H$ on a metric space $H$. -/
theorem IsCompactGlobalAttractorOn.subset_of_isExponentialAttractorOn {S : ℝ → H → H}
    {X A E : Set H} (hA : IsCompactGlobalAttractorOn S X A)
    (hE : IsExponentialAttractorOn S X E) : A ⊆ E :=
  subset_of_isStrictlyInvariant_of_uniformlyAttracts hA.isStrictlyInvariant hE.isCompact.isClosed
    (hE.uniformlyAttracts.mono_right hA.subset)

/-- Relative finite upper box-counting dimension inheritance for a compact global attractor $A$ of
$S$ relative to $X \subseteq H$ when $S$ admits an exponential attractor relative to $X$. -/
theorem IsCompactGlobalAttractorOn.hasFiniteUpperBoxDim_of_isExponentialAttractorOn
    {S : ℝ → H → H} {X A E : Set H} (hA : IsCompactGlobalAttractorOn S X A)
    (hE : IsExponentialAttractorOn S X E) : Metric.HasFiniteUpperBoxDim A :=
  hE.hasFiniteUpperBoxDim.mono (hA.subset_of_isExponentialAttractorOn hE)

/-- Relative upper box-counting dimension bound
$\overline{\dim}_{\mathrm{B}}(A) \le \overline{\dim}_{\mathrm{B}}(\mathfrak{E})$ for a compact
global attractor $A$ and exponential attractor $\mathfrak{E}$ of $S$ relative to $X \subseteq H$. -/
theorem IsCompactGlobalAttractorOn.upperBoxDim_le_of_isExponentialAttractorOn {S : ℝ → H → H}
    {X A E : Set H} (hA : IsCompactGlobalAttractorOn S X A)
    (hE : IsExponentialAttractorOn S X E) : Metric.realUpperBoxDim A ≤ Metric.realUpperBoxDim E :=
  Metric.realUpperBoxDim_mono_of_hasFiniteUpperBoxDim
    (hA.subset_of_isExponentialAttractorOn hE) hE.hasFiniteUpperBoxDim

end ExponentialAttractorMetric

/-! ### Monotone norm-radius characterization on seminormed additive commutative groups -/

section ExponentialAttractorNormed

open Set Bornology

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Normed-group characterization of `Dynamics.Semigroup.IsExponentialAttractor` via a monotone
positive norm-radius function $Q : \mathbb{R} \to \mathbb{R}$ controlling
$d_H(S_t(B), M) \le Q(\sup_{b \in B} \|b\|) e^{-\omega t}$ on bounded sets $B \subseteq E$ (where
$\sup_{b \in B} \|b\|$ is bounded above on bounded $B$ and equals $0$ on $B = \emptyset$). -/
theorem isExponentialAttractor_iff_monotone_radius {S : ℝ → E → E} {M : Set E} :
    IsExponentialAttractor S M ↔
      IsCompact M ∧ M.Nonempty ∧ Metric.HasFiniteUpperBoxDim M ∧ IsForwardInvariant S M ∧
        ∃ ω > 0, ∃ Q : ℝ → ℝ, Monotone Q ∧ (∀ r, 0 < Q r) ∧
          ∀ B : Set E, IsBounded B → ∀ ⦃t : ℝ⦄, 0 ≤ t →
            IsBounded (S t '' B) ∧
              Metric.hausdorffSemidist (S t '' B) M ≤
                Q (sSup (norm '' B)) * Real.exp (-ω * t) := by
  rw [isExponentialAttractor_iff]
  refine and_congr_right fun hcomp ↦ and_congr_right fun hne ↦
    and_congr_right' (and_congr_right' ?_)
  exact isExponentiallyAttractingSet_iff_monotone_radius hcomp.isBounded hne

end ExponentialAttractorNormed

/-! ### Continuous-time lifted exponential attractors and forward invariance -/

section SetLifting

open Set

variable {H : Type*}

/-- Iterated time-step identity $S(u + k t^*)(z) = S(u)((S(t^*))^{[k]}(z))$ on an
$S(t^*)$-invariant subset $X \subseteq H$ under the additive semigroup law on $X$ ($t^* \ge 0$). -/
lemma semigroup_add_nat_mul_apply {S : ℝ → H → H} {X : Set H} {tStar : ℝ}
    (htStar : 0 ≤ tStar) (hSX : MapsTo (S tStar) X X)
    (hS_add : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ z ∈ X, S (t + s) z = S t (S s z))
    (k : ℕ) {u : ℝ} (hu : 0 ≤ u) {z : H} (hz : z ∈ X) :
    S (u + (k : ℝ) * tStar) z = S u ((S tStar)^[k] z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have heq : u + ((k + 1 : ℕ) : ℝ) * tStar = (u + (k : ℝ) * tStar) + tStar := by push_cast; ring
    rw [heq, hS_add (by positivity) htStar z hz, ih (hSX hz), ← Function.iterate_succ_apply]

/-- Continuous-time lifted exponential attractor candidate
$\mathfrak{E} = S([a, a + t^*] \times \mathfrak{E}_{\mathrm{d}}) =
\{S_\tau(z) : \tau \in [a, a + t^*],\; z \in \mathfrak{E}_{\mathrm{d}}\}$ over the time window
$[a, a + t^*]$. -/
def liftedExponentialAttractor (S : ℝ → H → H) (a tStar : ℝ) (Ed : Set H) : Set H :=
  image2 S (Icc a (a + tStar)) Ed

/-- Definitional equality for `Dynamics.Semigroup.liftedExponentialAttractor`. -/
lemma liftedExponentialAttractor_def (S : ℝ → H → H) (a tStar : ℝ) (Ed : Set H) :
    liftedExponentialAttractor S a tStar Ed = image2 S (Icc a (a + tStar)) Ed :=
  rfl

/-- Membership characterization for `Dynamics.Semigroup.liftedExponentialAttractor`. -/
@[simp, grind =]
lemma mem_liftedExponentialAttractor_iff {S : ℝ → H → H} {a tStar : ℝ} {Ed : Set H} {y : H} :
    y ∈ liftedExponentialAttractor S a tStar Ed ↔
      ∃ τ ∈ Icc a (a + tStar), ∃ z ∈ Ed, S τ z = y :=
  mem_image2

/-- Product-image representation of `Dynamics.Semigroup.liftedExponentialAttractor` via
`Function.uncurry S`. -/
lemma liftedExponentialAttractor_eq_image_uncurry (S : ℝ → H → H) (a tStar : ℝ) (Ed : Set H) :
    liftedExponentialAttractor S a tStar Ed = Function.uncurry S '' (Icc a (a + tStar) ×ˢ Ed) :=
  (image_uncurry_prod S (Icc a (a + tStar)) Ed).symm

/-- Nonemptiness of `Dynamics.Semigroup.liftedExponentialAttractor` when $t^* \ge 0$ and
$\mathfrak{E}_{\mathrm{d}}$ is nonempty. -/
lemma nonempty_liftedExponentialAttractor {S : ℝ → H → H} {a tStar : ℝ} {Ed : Set H}
    (htStar : 0 ≤ tStar) (hEd : Ed.Nonempty) :
    (liftedExponentialAttractor S a tStar Ed).Nonempty :=
  ⟨S a hEd.some, mem_image2_of_mem ⟨le_rfl, by linarith⟩ hEd.some_mem⟩

/-- Inclusion `Dynamics.Semigroup.liftedExponentialAttractor S a tStar Ed ⊆ B` when
$\mathfrak{E}_{\mathrm{d}} \subseteq B$ and $S_\tau(B) \subseteq B$ for all
$\tau \in [a, a + t^*]$. -/
lemma liftedExponentialAttractor_subset {S : ℝ → H → H} {a tStar : ℝ} {Ed B : Set H}
    (hEd_sub : Ed ⊆ B) (hSB : ∀ τ ∈ Icc a (a + tStar), MapsTo (S τ) B B) :
    liftedExponentialAttractor S a tStar Ed ⊆ B := by
  rintro y hy
  rcases mem_liftedExponentialAttractor_iff.mp hy with ⟨τ, hτ, z, hz, rfl⟩
  exact hSB τ hτ (hEd_sub hz)

/-- **Forward invariance of `Dynamics.Semigroup.liftedExponentialAttractor`** over $[a, a + t^*]$
when $a \ge 0$, $t^* > 0$, $S_{t^*}(\mathfrak{E}_{\mathrm{d}}) \subseteq \mathfrak{E}_{\mathrm{d}}$,
and $S$ satisfies the additive semigroup law on $\mathfrak{E}_{\mathrm{d}}$. -/
theorem isForwardInvariant_liftedExponentialAttractor {S : ℝ → H → H} {a tStar : ℝ} {Ed : Set H}
    (ha : 0 ≤ a) (htStar : 0 < tStar) (hEd_maps : MapsTo (S tStar) Ed Ed)
    (hS_add : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ z ∈ Ed, S (t + s) z = S t (S s z)) :
    IsForwardInvariant S (liftedExponentialAttractor S a tStar Ed) := by
  rw [isForwardInvariant_iff_image_subset]
  rintro t ht y ⟨w, hw, rfl⟩
  rcases mem_liftedExponentialAttractor_iff.mp hw with ⟨τ, hτ, z, hz, rfl⟩
  have hsub_nn : 0 ≤ t + τ - a := by linarith [hτ.1]
  let k : ℕ := ⌊(t + τ - a) / tStar⌋₊
  have hk_le : (k : ℝ) * tStar ≤ t + τ - a :=
    (le_div_iff₀ htStar).mp (Nat.floor_le (div_nonneg hsub_nn htStar.le))
  have hk_lt : t + τ - a < ((k : ℝ) + 1) * tStar :=
    (div_lt_iff₀ htStar).mp (Nat.lt_floor_add_one _)
  let τ' : ℝ := t + τ - (k : ℝ) * tStar
  have hτ'_mem : τ' ∈ Icc a (a + tStar) := ⟨by dsimp [τ']; linarith, by dsimp [τ']; linarith⟩
  have heq : S t (S τ z) = S τ' ((S tStar)^[k] z) := by
    rw [← hS_add ht (ha.trans hτ.1) z hz, show t + τ = τ' + (k : ℝ) * tStar by dsimp [τ']; ring]
    exact semigroup_add_nat_mul_apply htStar.le hEd_maps hS_add k (ha.trans hτ'_mem.1) hz
  rw [heq]
  exact mem_liftedExponentialAttractor_iff.mpr
    ⟨τ', hτ'_mem, (S tStar)^[k] z, (hEd_maps.iterate k) hz, rfl⟩

end SetLifting

/-! ### Continuous-time Hölder lifting and global exponential attractor upgrade -/

section PseudoMetricLifting

open Set Bornology

/-- Real power comparison $d^\alpha \le M^{\alpha - \theta} d^\theta$ for $0 \le d \le M$,
$\alpha > 0$, and $\theta \le \alpha$. -/
lemma rpow_le_max_rpow_mul_rpow {d M α θ : ℝ} (hd0 : 0 ≤ d) (hdM : d ≤ M)
    (hα : 0 < α) (hθα : θ ≤ α) : d ^ α ≤ M ^ (α - θ) * d ^ θ := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · rw [Real.zero_rpow hα.ne']
    exact mul_nonneg (Real.rpow_nonneg (hd0.trans hdM) _) (Real.rpow_nonneg le_rfl θ)
  · have hsplit : d ^ α = d ^ (α - θ) * d ^ θ := by
      rw [← Real.rpow_add hd_pos]
      ring_nf
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hd0 hdM (sub_nonneg.mpr hθα)) (Real.rpow_nonneg hd0 θ)

variable {H : Type*} [PseudoMetricSpace H]

/-- Joint $\min(\alpha, \beta)$-Hölder estimate for $(t, z) \mapsto S_t(z)$ on
$[a, a + t^*] \times \mathfrak{E}_{\mathrm{d}}$ from separate time $\alpha$-Hölder and spatial
$\beta$-Hölder bounds on a bounded subset $\mathfrak{E}_{\mathrm{d}} \subseteq H$. -/
lemma dist_uncurry_le_of_holder_time_space {S : ℝ → H → H} {a tStar : ℝ} {Ed : Set H}
    (hEd_bdd : IsBounded Ed) {C₁ C₂ α β : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hα : 0 < α) (hβ : 0 < β)
    (ht_hold : ∀ t₁ ∈ Icc a (a + tStar), ∀ t₂ ∈ Icc a (a + tStar), ∀ z ∈ Ed,
      dist (S t₁ z) (S t₂ z) ≤ C₁ * dist t₁ t₂ ^ α)
    (hz_hold : ∀ t ∈ Icc a (a + tStar), ∀ z₁ ∈ Ed, ∀ z₂ ∈ Ed,
      dist (S t z₁) (S t z₂) ≤ C₂ * dist z₁ z₂ ^ β)
    {p₁ : ℝ × H} (hp₁ : p₁ ∈ Icc a (a + tStar) ×ˢ Ed)
    {p₂ : ℝ × H} (hp₂ : p₂ ∈ Icc a (a + tStar) ×ˢ Ed) :
    dist (Function.uncurry S p₁) (Function.uncurry S p₂) ≤
      (C₁ * max tStar 1 ^ (α - min α β) + C₂ * max (Metric.diam Ed) 1 ^ (β - min α β)) *
        dist p₁ p₂ ^ min α β := by
  rcases p₁ with ⟨t₁, z₁⟩
  rcases p₂ with ⟨t₂, z₂⟩
  rcases hp₁ with ⟨ht₁, hz₁⟩
  rcases hp₂ with ⟨ht₂, hz₂⟩
  let θ := min α β
  have hθ_pos : 0 < θ := lt_min hα hβ
  let Mt := max tStar 1
  let Mz := max (Metric.diam Ed) 1
  have hdt_le : dist t₁ t₂ ≤ Mt := by
    have hd : dist t₁ t₂ ≤ tStar := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
    exact hd.trans (le_max_left _ 1)
  have hdz_le : dist z₁ z₂ ≤ Mz :=
    (Metric.dist_le_diam_of_mem hEd_bdd hz₁ hz₂).trans (le_max_left _ 1)
  have h1 : dist (S t₁ z₁) (S t₂ z₁) ≤ C₁ * Mt ^ (α - θ) * dist (t₁, z₁) (t₂, z₂) ^ θ := by
    rw [Prod.dist_eq]
    have hr : dist t₁ t₂ ^ α ≤ Mt ^ (α - θ) * max (dist t₁ t₂) (dist z₁ z₂) ^ θ :=
      (rpow_le_max_rpow_mul_rpow dist_nonneg hdt_le hα (min_le_left α β)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (le_max_left (dist t₁ t₂) (dist z₁ z₂)) hθ_pos.le)
          (Real.rpow_nonneg (zero_le_one.trans (le_max_right tStar 1)) _))
    exact (ht_hold t₁ ht₁ t₂ ht₂ z₁ hz₁).trans
      ((mul_le_mul_of_nonneg_left hr hC₁).trans_eq (mul_assoc _ _ _).symm)
  have h2 : dist (S t₂ z₁) (S t₂ z₂) ≤ C₂ * Mz ^ (β - θ) * dist (t₁, z₁) (t₂, z₂) ^ θ := by
    rw [Prod.dist_eq]
    have hr : dist z₁ z₂ ^ β ≤ Mz ^ (β - θ) * max (dist t₁ t₂) (dist z₁ z₂) ^ θ :=
      (rpow_le_max_rpow_mul_rpow dist_nonneg hdz_le hβ (min_le_right α β)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (le_max_right (dist t₁ t₂) (dist z₁ z₂)) hθ_pos.le)
          (Real.rpow_nonneg (zero_le_one.trans (le_max_right (Metric.diam Ed) 1)) _))
    exact (hz_hold t₂ ht₂ z₁ hz₁ z₂ hz₂).trans
      ((mul_le_mul_of_nonneg_left hr hC₂).trans_eq (mul_assoc _ _ _).symm)
  dsimp only [Function.uncurry]
  linarith [dist_triangle (S t₁ z₁) (S t₂ z₁) (S t₂ z₂)]

/-- **Compactness of `Dynamics.Semigroup.liftedExponentialAttractor`** under separate
$(\alpha, \beta)$-Hölder continuity on $[a, a + t^*] \times \mathfrak{E}_{\mathrm{d}}$ when
$\mathfrak{E}_{\mathrm{d}}$ is compact ($C_1, C_2 \ge 0$, $\alpha, \beta > 0$). -/
theorem isCompact_liftedExponentialAttractor {S : ℝ → H → H} {a tStar : ℝ} {Ed : Set H}
    (hEd_comp : IsCompact Ed) {C₁ C₂ α β : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hα : 0 < α) (hβ : 0 < β)
    (ht_hold : ∀ t₁ ∈ Icc a (a + tStar), ∀ t₂ ∈ Icc a (a + tStar), ∀ z ∈ Ed,
      dist (S t₁ z) (S t₂ z) ≤ C₁ * dist t₁ t₂ ^ α)
    (hz_hold : ∀ t ∈ Icc a (a + tStar), ∀ z₁ ∈ Ed, ∀ z₂ ∈ Ed,
      dist (S t z₁) (S t z₂) ≤ C₂ * dist z₁ z₂ ^ β) :
    IsCompact (liftedExponentialAttractor S a tStar Ed) := by
  rw [liftedExponentialAttractor_eq_image_uncurry]
  exact (isCompact_Icc.prod hEd_comp).image_of_continuousOn
    (Metric.continuousOn_of_dist_le_mul_rpow (by positivity) (lt_min hα hβ)
      fun p₁ hp₁ p₂ hp₂ ↦ dist_uncurry_le_of_holder_time_space hEd_comp.isBounded hC₁ hC₂ hα hβ
        ht_hold hz_hold hp₁ hp₂)

/-- **Finite upper box-counting dimension of `Dynamics.Semigroup.liftedExponentialAttractor`**
under separate $(\alpha, \beta)$-Hölder continuity on
$[a, a + t^*] \times \mathfrak{E}_{\mathrm{d}}$ when $\mathfrak{E}_{\mathrm{d}}$ has finite upper
box-counting dimension ($C_1, C_2 \ge 0$, $\alpha, \beta > 0$). -/
theorem hasFiniteUpperBoxDim_liftedExponentialAttractor {S : ℝ → H → H} {a tStar : ℝ}
    {Ed : Set H} (hEd_dim : Metric.HasFiniteUpperBoxDim Ed) {C₁ C₂ α β : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hα : 0 < α) (hβ : 0 < β)
    (ht_hold : ∀ t₁ ∈ Icc a (a + tStar), ∀ t₂ ∈ Icc a (a + tStar), ∀ z ∈ Ed,
      dist (S t₁ z) (S t₂ z) ≤ C₁ * dist t₁ t₂ ^ α)
    (hz_hold : ∀ t ∈ Icc a (a + tStar), ∀ z₁ ∈ Ed, ∀ z₂ ∈ Ed,
      dist (S t z₁) (S t z₂) ≤ C₂ * dist z₁ z₂ ^ β) :
    Metric.HasFiniteUpperBoxDim (liftedExponentialAttractor S a tStar Ed) := by
  rw [liftedExponentialAttractor_eq_image_uncurry]
  exact ((Metric.hasFiniteUpperBoxDim_Icc a (a + tStar)).prod hEd_dim).image_of_dist_le_mul_rpow
    (by positivity) (lt_min hα hβ) fun p₁ hp₁ p₂ hp₂ ↦ dist_uncurry_le_of_holder_time_space
      hEd_dim.totallyBounded.isBounded hC₁ hC₂ hα hβ ht_hold hz_hold hp₁ hp₂

/-- **Upper box-counting dimension bound for `Dynamics.Semigroup.liftedExponentialAttractor`**:
$\overline{\dim}_{\mathrm{B}}(\mathfrak{E}) \le
\min(\alpha, \beta)^{-1}(1 + \overline{\dim}_{\mathrm{B}}(\mathfrak{E}_{\mathrm{d}}))$ under
separate $(\alpha, \beta)$-Hölder continuity on $[a, a + t^*] \times \mathfrak{E}_{\mathrm{d}}$. -/
theorem upperBoxDim_liftedExponentialAttractor_le {S : ℝ → H → H} {a tStar : ℝ} {Ed : Set H}
    (hEd_dim : Metric.HasFiniteUpperBoxDim Ed) {C₁ C₂ α β : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hα : 0 < α) (hβ : 0 < β)
    (ht_hold : ∀ t₁ ∈ Icc a (a + tStar), ∀ t₂ ∈ Icc a (a + tStar), ∀ z ∈ Ed,
      dist (S t₁ z) (S t₂ z) ≤ C₁ * dist t₁ t₂ ^ α)
    (hz_hold : ∀ t ∈ Icc a (a + tStar), ∀ z₁ ∈ Ed, ∀ z₂ ∈ Ed,
      dist (S t z₁) (S t z₂) ≤ C₂ * dist z₁ z₂ ^ β) :
    Metric.realUpperBoxDim (liftedExponentialAttractor S a tStar Ed) ≤
      (min α β)⁻¹ * (1 + Metric.realUpperBoxDim Ed) := by
  rw [liftedExponentialAttractor_eq_image_uncurry]
  have hθ_pos : 0 < min α β := lt_min hα hβ
  have hP_dim : Metric.HasFiniteUpperBoxDim (Icc a (a + tStar) ×ˢ Ed) :=
    (Metric.hasFiniteUpperBoxDim_Icc a (a + tStar)).prod hEd_dim
  have hIcc_le : Metric.realUpperBoxDim (Icc a (a + tStar)) ≤ 1 :=
    Metric.realUpperBoxDim_Icc_le_one a (a + tStar)
  have hdim_P : Metric.realUpperBoxDim (Icc a (a + tStar) ×ˢ Ed) ≤ 1 + Metric.realUpperBoxDim Ed :=
    (Metric.realUpperBoxDim_prod_le (Metric.hasFiniteUpperBoxDim_Icc a (a + tStar)) hEd_dim).trans
      (add_le_add hIcc_le le_rfl)
  exact (Metric.realUpperBoxDim_image_le_of_dist_le_mul_rpow (by positivity) hθ_pos
    (fun p₁ hp₁ p₂ hp₂ ↦ dist_uncurry_le_of_holder_time_space
      hEd_dim.totallyBounded.isBounded hC₁ hC₂ hα hβ ht_hold hz_hold hp₁ hp₂) hP_dim).trans
    (mul_le_mul_of_nonneg_left hdim_P (inv_nonneg.mpr hθ_pos.le))

/-- **Continuous-time Hölder lifting to `Dynamics.Semigroup.IsExponentialAttractorOn`**: lifts a
discrete exponential attractor $\mathfrak{E}_{\mathrm{d}} \subseteq B$ for $S_{t^*}$ on a bounded
set $B \subseteq H$ ($a \ge 0$, $t^* > 0$) to the continuous-time exponential attractor
$\mathfrak{E} = S([a, a + t^*] \times \mathfrak{E}_{\mathrm{d}}) \subseteq B$ relative to $B$. -/
theorem isExponentialAttractorOn_liftedExponentialAttractor {S : ℝ → H → H} {a tStar : ℝ}
    {B Ed : Set H} (ha : 0 ≤ a) (htStar : 0 < tStar) (hB_bdd : IsBounded B)
    (hSt_B : MapsTo (S tStar) B B) (hSB : ∀ τ ∈ Icc a (a + tStar), MapsTo (S τ) B B)
    (hS_add : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ z ∈ B, S (t + s) z = S t (S s z))
    (hEd : IsDiscreteExponentialAttractorOn (S tStar) B Ed)
    {C₁ C₂ α β L₀ κ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hα : 0 < α) (hβ : 0 < β)
    (hL₀ : 0 ≤ L₀) (hκ : 0 ≤ κ)
    (ht_hold : ∀ t₁ ∈ Icc a (a + tStar), ∀ t₂ ∈ Icc a (a + tStar), ∀ z ∈ Ed,
      dist (S t₁ z) (S t₂ z) ≤ C₁ * dist t₁ t₂ ^ α)
    (hz_hold : ∀ t ∈ Icc a (a + tStar), ∀ z₁ ∈ B, ∀ z₂ ∈ B,
      dist (S t z₁) (S t z₂) ≤ C₂ * dist z₁ z₂ ^ β)
    (h0_hold : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ a → ∀ x ∈ B, ∀ y ∈ B,
      dist (S t x) (S t y) ≤ L₀ * dist x y ^ κ) :
    IsExponentialAttractorOn S B (liftedExponentialAttractor S a tStar Ed) := by
  let E := liftedExponentialAttractor S a tStar Ed
  have hE_sub : E ⊆ B := liftedExponentialAttractor_subset hEd.subset hSB
  have hE_ne : E.Nonempty := nonempty_liftedExponentialAttractor htStar.le hEd.nonempty
  have hE_inv : IsForwardInvariant S E :=
    isForwardInvariant_liftedExponentialAttractor ha htStar hEd.mapsTo
      fun t s ht hs z hz ↦ hS_add ht hs z (hEd.subset hz)
  have hz_hold_Ed : ∀ t ∈ Icc a (a + tStar), ∀ z₁ ∈ Ed, ∀ z₂ ∈ Ed,
      dist (S t z₁) (S t z₂) ≤ C₂ * dist z₁ z₂ ^ β :=
    fun t ht z₁ hz₁ z₂ hz₂ ↦ hz_hold t ht z₁ (hEd.subset hz₁) z₂ (hEd.subset hz₂)
  have hE_comp : IsCompact E :=
    isCompact_liftedExponentialAttractor hEd.isCompact hC₁ hC₂ hα hβ ht_hold hz_hold_Ed
  have hE_dim : Metric.HasFiniteUpperBoxDim E :=
    hasFiniteUpperBoxDim_liftedExponentialAttractor hEd.hasFiniteUpperBoxDim hC₁ hC₂ hα hβ
      ht_hold hz_hold_Ed
  rcases hEd.exists_rate with ⟨ωd, hωd, Cd, hCd, hd_attr⟩
  let ω : ℝ := β * ωd / tStar
  have hω_pos : 0 < ω := div_pos (mul_pos hβ hωd) htStar
  let Ca : ℝ := C₂ * Cd ^ β * Real.exp (ω * (a + tStar))
  let C₀ : ℝ := L₀ * Metric.diam (B ∪ E) ^ κ * Real.exp (ω * a)
  refine ⟨hE_sub, hE_comp, hE_ne, hE_dim, hE_inv, ω, hω_pos,
    exponentiallyAttractsAtRate_iff.mpr ⟨max Ca C₀,
      le_trans (by dsimp [Ca]; positivity) (le_max_left _ _), fun t ht ↦ ?_⟩⟩
  rcases le_or_gt a t with hta | hlt
  · let n : ℕ := ⌊(t - a) / tStar⌋₊
    have hn_le : (n : ℝ) * tStar ≤ t - a :=
      (le_div_iff₀ htStar).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hta) htStar.le))
    have hn_lt : t - a < ((n : ℝ) + 1) * tStar := (div_lt_iff₀ htStar).mp (Nat.lt_floor_add_one _)
    let τ : ℝ := t - (n : ℝ) * tStar
    have hτ_mem : τ ∈ Icc a (a + tStar) := ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
    have himg : S t '' B = S τ '' ((S tStar)^[n] '' B) := by
      ext y
      simp only [mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(S tStar)^[n] z, ⟨z, hz, rfl⟩, ?_⟩
        rw [← semigroup_add_nat_mul_apply htStar.le hSt_B hS_add n (ha.trans hτ_mem.1) hz]
        congr 1
        dsimp [τ]
        ring
      · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨z, hz, ?_⟩
        rw [← semigroup_add_nat_mul_apply htStar.le hSt_B hS_add n (ha.trans hτ_mem.1) hz]
        congr 1
        dsimp [τ]
        ring
    have hSτ_Ed : S τ '' Ed ⊆ E := by
      rintro y ⟨z, hz, rfl⟩
      exact mem_liftedExponentialAttractor_iff.mpr ⟨τ, hτ_mem, z, hz, rfl⟩
    have hstep1 : Metric.hausdorffESemidist (S t '' B) E ≤
        ENNReal.ofReal C₂ * Metric.hausdorffESemidist ((S tStar)^[n] '' B) Ed ^ β := by
      rw [himg]
      exact (Metric.hausdorffESemidist_anti_right hSτ_Ed).trans
        (Metric.hausdorffESemidist_image_le_of_dist_le_mul_rpow hEd.nonempty hC₂ hβ
          fun z₁ hz₁ z₂ hz₂ ↦ hz_hold τ hτ_mem z₁
            ((hSt_B.iterate n).image_subset hz₁) z₂ (hEd.subset hz₂))
    have hstep2 : ENNReal.ofReal C₂ * Metric.hausdorffESemidist ((S tStar)^[n] '' B) Ed ^ β ≤
        ENNReal.ofReal (max Ca C₀ * Real.exp (-ω * t)) := by
      have hmul_le : ENNReal.ofReal C₂ * Metric.hausdorffESemidist ((S tStar)^[n] '' B) Ed ^ β ≤
          ENNReal.ofReal C₂ * ENNReal.ofReal (Cd * Real.exp (-ωd * (n : ℝ))) ^ β :=
        mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (hd_attr n) hβ.le) zero_le
      refine hmul_le.trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hβ.le, ← ENNReal.ofReal_mul hC₂]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow hCd (Real.exp_pos _).le, ← Real.exp_mul]
      have hexp_le : -ωd * (n : ℝ) * β ≤ ω * (a + tStar) + -ω * t := by
        have h1 : t - (a + tStar) < (n : ℝ) * tStar := by linarith
        have h2 : (t - (a + tStar)) / tStar < (n : ℝ) := (div_lt_iff₀ htStar).mpr h1
        dsimp [ω]
        field_simp [htStar.ne']
        nlinarith [mul_pos hβ hωd]
      calc
        C₂ * (Cd ^ β * Real.exp (-ωd * (n : ℝ) * β)) ≤
            C₂ * (Cd ^ β * Real.exp (ω * (a + tStar) + -ω * t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)) hC₂
        _ = Ca * Real.exp (-ω * t) := by
          dsimp [Ca]
          rw [Real.exp_add]
          ring
        _ ≤ max Ca C₀ * Real.exp (-ω * t) :=
          mul_le_mul_of_nonneg_right (le_max_left Ca C₀) (Real.exp_pos _).le
    exact hstep1.trans hstep2
  · have hpre := hausdorffESemidist_le_of_isForwardInvariant_of_holderOn hE_ne hE_comp.isBounded
      hE_inv hB_bdd hL₀ hκ (fun u hu0 hua x hx y hy ↦ h0_hold hu0 hua x hx y (hE_sub hy))
      ht hlt.le
    refine hpre.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : L₀ * Metric.diam (B ∪ E) ^ κ ≤ C₀ * Real.exp (-ω * t) := by
      have hid : L₀ * Metric.diam (B ∪ E) ^ κ =
          L₀ * Metric.diam (B ∪ E) ^ κ * Real.exp (ω * t) * Real.exp (-ω * t) := by
        rw [mul_assoc, ← Real.exp_add, show ω * t + -ω * t = 0 by ring, Real.exp_zero, mul_one]
      rw [hid]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      dsimp [C₀]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hω_pos.le))
        (mul_nonneg hL₀ (Real.rpow_nonneg Metric.diam_nonneg κ))
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right Ca C₀) (Real.exp_pos _).le)

/-- **Global `Dynamics.Semigroup.IsExponentialAttractor` upgrade from a relative exponential
attractor**: if $\mathfrak{E} \subseteq B$ is an exponential attractor relative to a bounded set
$B \subseteq H$, $S$ satisfies the additive semigroup law on $H$, every bounded set $D \subseteq H$
is exponentially attracted to $B$ at some (possibly $D$-dependent) rate $\omega_1(D) > 0$, and $S$
satisfies an exponentially growing spatial Hölder bound between every bounded set $U \subseteq H$
and $B$, then $\mathfrak{E}$ is a global exponential attractor for $S$. -/
theorem IsExponentialAttractorOn.to_isExponentialAttractor {S : ℝ → H → H} {B E : Set H}
    (hE : IsExponentialAttractorOn S B E) (hB_bdd : IsBounded B)
    (hS_add : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x))
    (hattr₁ : ∀ D : Set H, IsBounded D → ∃ ω₁ > 0, ExponentiallyAttractsAtRate S B D ω₁)
    (hS_holder : ∀ U : Set H, IsBounded U → ∃ L₀ ≥ 0, ∃ K ≥ 0, ∃ κ : ℝ, 0 < κ ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x ∈ U, ∀ y ∈ B,
        dist (S t x) (S t y) ≤ L₀ * Real.exp (K * t) * dist x y ^ κ) :
    IsExponentialAttractor S E := by
  rcases hE.exists_rate with ⟨ω₂, hω₂, hattr₂⟩
  exact ⟨hE.isCompact, hE.nonempty, hE.hasFiniteUpperBoxDim, hE.isForwardInvariant,
    isExponentiallyAttractingSet_trans_of_local_holder hS_add hB_bdd
      (hE.nonempty.mono hE.subset) hE.isCompact.isBounded hE.nonempty hattr₁ hω₂ hattr₂ hS_holder⟩

end PseudoMetricLifting

/-! ### End-to-end Banach continuous-time exponential attractor theorem -/

section NormedContinuousLifting

open Set Bornology

variable {H W : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- **End-to-end Banach continuous-time exponential attractor theorem** on $[t^*, 2t^*]$: on real
seminormed spaces $H, W$, if $S$ satisfies the additive semigroup law for $t, s \ge 0$,
$B \subseteq H$ is closed, complete, bounded, and nonempty, $S_t(B) \subseteq B$ for $t \ge t^*$
($t^* > 0$), every bounded set $D \subseteq H$ is exponentially attracted to $B$ at some rate
$\omega_1(D) > 0$, $S_{t^*}$ satisfies a Banach two-point smoothing-plus-contraction decomposition
on $B$ ($0 \le \vartheta < 1 / 2$, $\iota(\overline{B}_W(0, 1))$ totally bounded in $H$), $S$ is
time $\alpha$-Hölder on $[t^*, 2t^*] \times B$, and $S$ satisfies local spatial exponential Hölder
bounds relative to $B$, then there exists $\mathfrak{E} \subseteq B$ which is an exponential
attractor for $S$. -/
theorem exists_isExponentialAttractor_of_decomposition {S : ℝ → H → H} {B : Set H} {tStar : ℝ}
    (hS_add : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → ∀ x : H, S (t + s) x = S t (S s x))
    (htStar : 0 < tStar) (hB_closed : IsClosed B) (hB_comp : IsComplete B) (hB_bdd : IsBounded B)
    (hB_ne : B.Nonempty) (hSB : ∀ ⦃t : ℝ⦄, tStar ≤ t → MapsTo (S t) B B)
    (hattrB : ∀ D : Set H, IsBounded D → ∃ ω₁ > 0, ExponentiallyAttractsAtRate S B D ω₁)
    {ι : W →ₗ[ℝ] H} (hι_tb : TotallyBounded (ι '' Metric.closedBall 0 1))
    {K₀ : H → H → H} {K₁ : H → H → W} {ϑ M : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ < 1 / 2) (hM : 0 ≤ M)
    (hdecomp : ∀ z₁ ∈ B, ∀ z₂ ∈ B, S tStar z₁ - S tStar z₂ = K₀ z₁ z₂ + ι (K₁ z₁ z₂))
    (hK₀ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖K₀ z₁ z₂‖ ≤ ϑ * ‖z₁ - z₂‖)
    (hK₁ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖K₁ z₁ z₂‖ ≤ M * ‖z₁ - z₂‖)
    {Ct α : ℝ} (hCt : 0 ≤ Ct) (hα : 0 < α)
    (ht_hold : ∀ t₁ ∈ Icc tStar (2 * tStar), ∀ t₂ ∈ Icc tStar (2 * tStar), ∀ z ∈ B,
      ‖S t₁ z - S t₂ z‖ ≤ Ct * |t₁ - t₂| ^ α)
    (hS_holder : ∀ U : Set H, IsBounded U → ∃ L₀ ≥ 0, ∃ K ≥ 0, ∃ κ : ℝ, 0 < κ ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x ∈ U, ∀ y ∈ B,
        ‖S t x - S t y‖ ≤ L₀ * Real.exp (K * t) * ‖x - y‖ ^ κ) :
    ∃ E : Set H, E ⊆ B ∧ IsExponentialAttractor S E := by
  rcases exists_isDiscreteExponentialAttractorOn_of_decomposition hB_closed hB_comp hB_bdd hB_ne
    (hSB le_rfl) hι_tb hϑ0 hϑ hM hdecomp hK₀ hK₁ with ⟨Ed, hEd⟩
  have hS_holder_dist : ∀ U : Set H, IsBounded U → ∃ L₀ ≥ 0, ∃ K ≥ 0, ∃ κ : ℝ, 0 < κ ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x ∈ U, ∀ y ∈ B,
        dist (S t x) (S t y) ≤ L₀ * Real.exp (K * t) * dist x y ^ κ := fun U hU ↦ by
    rcases hS_holder U hU with ⟨L₀, hL₀, K, hK, κ, hκ, h_hold⟩
    refine ⟨L₀, hL₀, K, hK, κ, hκ, fun t ht x hx y hy ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact h_hold ht x hx y hy
  rcases hS_holder_dist B hB_bdd with ⟨L₀, hL₀, K, hK, κ, hκ, hB_hold⟩
  let C₂ : ℝ := L₀ * Real.exp (K * (tStar + tStar))
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg hL₀ (Real.exp_pos _).le
  have hC₂_le : ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ tStar + tStar → ∀ z₁ ∈ B, ∀ z₂ ∈ B,
      dist (S t z₁) (S t z₂) ≤ C₂ * dist z₁ z₂ ^ κ := fun t ht0 ht2 z₁ hz₁ z₂ hz₂ ↦
    (hB_hold ht0 z₁ hz₁ z₂ hz₂).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht2 hK)) hL₀)
      (Real.rpow_nonneg dist_nonneg κ))
  have ht_hold_dist : ∀ t₁ ∈ Icc tStar (tStar + tStar), ∀ t₂ ∈ Icc tStar (tStar + tStar),
      ∀ z ∈ Ed, dist (S t₁ z) (S t₂ z) ≤ Ct * dist t₁ t₂ ^ α := fun t₁ ht₁ t₂ ht₂ z hz ↦ by
    rw [dist_eq_norm, Real.dist_eq]
    rw [← two_mul] at ht₁ ht₂
    exact ht_hold t₁ ht₁ t₂ ht₂ z (hEd.subset hz)
  have hrel := isExponentialAttractorOn_liftedExponentialAttractor htStar.le htStar hB_bdd
    (hSB le_rfl) (fun τ hτ ↦ hSB hτ.1) (fun t s ht hs z _ ↦ hS_add ht hs z) hEd
    hCt hC₂_nn hα hκ hC₂_nn hκ.le ht_hold_dist
    (fun t ht ↦ hC₂_le (htStar.le.trans ht.1) ht.2)
    (fun t ht0 hta ↦ hC₂_le ht0 (by linarith))
  exact ⟨liftedExponentialAttractor S tStar tStar Ed, hrel.subset,
    hrel.to_isExponentialAttractor hB_bdd hS_add hattrB hS_holder_dist⟩

end NormedContinuousLifting

/-! ### Concrete positive and `[Nontrivial]` negative witnesses on real normed spaces -/

section ContinuousWitnesses

open Set

section NormedSpaceWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive witness for `Dynamics.Semigroup.IsExponentialAttractor`: on any real normed space $E$
and for every $\gamma > 0$, $\{0\}$ is an exponential attractor for
`PaperLib.Dynamics.Semigroup.expContractionFlow` $\gamma$. -/
theorem isExponentialAttractor_singleton_zero_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    IsExponentialAttractor (expContractionFlow (E := E) γ) {0} :=
  ⟨isCompact_singleton, singleton_nonempty 0, Metric.hasFiniteUpperBoxDim_singleton 0,
    (isStrictlyInvariant_singleton_zero_expContractionFlow γ).isForwardInvariant,
    isExponentiallyAttractingSet_singleton_zero_expContractionFlow hγ⟩

/-- Positive witness for `Dynamics.Semigroup.IsExponentialAttractorOn`: on any real normed space
$E$, for every $\gamma > 0$ and $R \ge 0$, $\{0\}$ is an exponential attractor for
`PaperLib.Dynamics.Semigroup.expContractionFlow` $\gamma$ relative to $\overline{B}_E(0, R)$. -/
theorem isExponentialAttractorOn_singleton_zero_expContractionFlow {γ R : ℝ} (hγ : 0 < γ)
    (hR : 0 ≤ R) :
    IsExponentialAttractorOn (expContractionFlow (E := E) γ) (Metric.closedBall 0 R) {0} :=
  ⟨singleton_subset_iff.mpr (Metric.mem_closedBall_self hR), isCompact_singleton,
    singleton_nonempty 0, Metric.hasFiniteUpperBoxDim_singleton 0,
    (isStrictlyInvariant_singleton_zero_expContractionFlow γ).isForwardInvariant,
    γ, hγ, exponentiallyAttractsAtRate_singleton_zero_expContractionFlow_closedBall γ hR⟩

/-- Negative witness on any nontrivial real normed space `[Nontrivial E]`: under the stationary
flow `PaperLib.Dynamics.Semigroup.expContractionFlow` $0$, $\{0\}$ is not an exponential attractor
relative to $\overline{B}_E(0, 1)$. -/
theorem not_isExponentialAttractorOn_singleton_zero_expContractionFlow_zero [Nontrivial E] :
    ¬ IsExponentialAttractorOn (expContractionFlow (E := E) 0) (Metric.closedBall 0 1) {0} :=
  fun h ↦
    let ⟨ω, hω, hattr⟩ := h.exists_rate
    not_exponentiallyAttractsAtRate_singleton_zero_expContractionFlow_zero (ω := ω) hω hattr

/-- Negative witness on any nontrivial real normed space `[Nontrivial E]`: under the stationary
flow `PaperLib.Dynamics.Semigroup.expContractionFlow` $0$, $\{0\}$ is not a global exponential
attractor. -/
theorem not_isExponentialAttractor_singleton_zero_expContractionFlow_zero [Nontrivial E] :
    ¬ IsExponentialAttractor (expContractionFlow (E := E) 0) {0} :=
  fun h ↦ not_isExponentiallyAttractingSet_singleton_zero_expContractionFlow_zero
    h.isExponentiallyAttractingSet

end NormedSpaceWitnesses

/-- Positive-dimensional witness: for every $\gamma > 0$, the unit interval
$[0, 1] \subseteq \mathbb{R}$ is an exponential attractor of
`PaperLib.Dynamics.Semigroup.expContractionFlow` $\gamma$ (with
$\overline{\dim}_{\mathrm{B}}([0, 1]) = 1 > 0 = \overline{\dim}_{\mathrm{B}}(\{0\})$). -/
theorem isExponentialAttractor_Icc_expContractionFlow {γ : ℝ} (hγ : 0 < γ) :
    IsExponentialAttractor (expContractionFlow (E := ℝ) γ) (Icc 0 1) := by
  have hinv : IsForwardInvariant (expContractionFlow (E := ℝ) γ) (Icc 0 1) := by
    rw [isForwardInvariant_iff_image_subset]
    rintro t ht y ⟨x, hx, rfl⟩
    rw [expContractionFlow_apply, smul_eq_mul]
    exact ⟨mul_nonneg (Real.exp_pos _).le hx.1,
      (mul_le_of_le_one_left hx.1 (Real.exp_le_one_iff.mpr (by nlinarith))).trans hx.2⟩
  exact ⟨isCompact_Icc, nonempty_Icc.mpr zero_le_one, Metric.hasFiniteUpperBoxDim_Icc 0 1, hinv,
    (isExponentiallyAttractingSet_singleton_zero_expContractionFlow hγ).mono
      (singleton_subset_iff.mpr ⟨le_rfl, zero_le_one⟩)⟩

end ContinuousWitnesses

end Dynamics.Semigroup
