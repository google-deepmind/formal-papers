module

public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Barycenter
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Topology.MetricSpace.Length.GeodesicallyConvex

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.FixedPoint

/-!
# Location-Scatter Families, Geodesic Convexity, and Quadratic Wasserstein Barycenters

This module builds reusable infrastructure for quadratic Wasserstein barycenters, geodesic
convexity, translation equivariance, affine pushforwards, normalized and radially symmetric laws,
location-scatter families, and the Bures matrix square-root fixed-point equation on top of
`Mathlib` and `TauCeti`:

1. **Barycenter closure, pairwise Agueh–Carlier, and geodesic convexity**: closure of subsets of
   `TauCeti.WassersteinSpace p X` under finite Fréchet barycenters
   (`MeasureTheory.IsClosedUnderBarycenters`), algebraic and extended-valued pairwise variance
   identities on real inner product spaces, the pairwise Agueh–Carlier multi-marginal
   characterization on separable real Hilbert spaces, exact equivalence between two-point quadratic
   Wasserstein barycenters and constant-speed minimizing geodesics, the implication from barycenter
   closure to `TauCeti.IsGeodesicallyConvexSet`, and existence-and-uniqueness of two-point
   barycenters when one endpoint is absolutely continuous with respect to an additive Haar measure.
2. **Translation equivariance of quadratic Wasserstein barycenters**: translation pushforward
   `MeasureTheory.translateWasserstein`, the exact quadratic translation shift formula for $W_2^2$,
   and translation equivariance of quadratic Wasserstein barycenters on separable real Hilbert
   spaces.
3. **Affine pushforwards, normalized and radially symmetric laws, location-scatter families, and
   the Bures square-root equation**: finite $L^2$ moment extraction,
   `MeasureTheory.affinePushforward` with joint continuity in $(A, m, \mu)$ and mean/covariance
   transformation formulas,
   `MeasureTheory.IsNormalizedLaw`, `MeasureTheory.IsRadiallySymmetric` (and equivalence with
   invariance under linear isometric equivalences), `MeasureTheory.locationScatterFamily`, existence
   and uniqueness of the positive-definite solution to
   $X^2 = \sum_j w_j (X A_j^2 X)^{1/2}$, and positive/negative witnesses on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `MeasureTheory.IsClosedUnderBarycenters`, `MeasureTheory.isClosedUnderBarycenters_def`,
  `MeasureTheory.isClosedUnderBarycenters_iff`,
  `MeasureTheory.isClosedUnderBarycenters_iff_fintype`,
  `MeasureTheory.isClosedUnderBarycenters_empty`, `MeasureTheory.isClosedUnderBarycenters_univ`,
  `MeasureTheory.IsClosedUnderBarycenters.inter`,
  `MeasureTheory.isClosedUnderBarycenters_singleton`.
- `MeasureTheory.sum_mul_norm_sub_sq_eq_half_sum_mul_mul_norm_sub_sq`,
  `MeasureTheory.sum_mul_edist_sq_eq_sum_sum_edist_sq_div_two`,
  `MeasureTheory.iInf_sum_mul_wassersteinEDist_sq_eq_pairwise`,
  `MeasureTheory.isFrechetBarycenter_two_iff_exists_isMinOn_pairwise`,
  `MeasureTheory.ofReal_smul_dirac_add_ofReal_smul_dirac_eq_sum_fin_two`,
  `MeasureTheory.isFrechetBarycenter_two_pair_iff_exists_isGeodesicSegment`,
  `MeasureTheory.IsClosedUnderBarycenters.isGeodesicallyConvex`,
  `MeasureTheory.existsUnique_isFrechetBarycenter_two_pair_of_absolutelyContinuous`.
- `MeasureTheory.translateWasserstein`, `MeasureTheory.translateWasserstein_def`,
  `MeasureTheory.translateWasserstein_toMeasure`, `MeasureTheory.translateWasserstein_zero`,
  `MeasureTheory.translateWasserstein_add`, `MeasureTheory.translateWasserstein_neg_add`,
  `MeasureTheory.translateWasserstein_injective`, `MeasureTheory.dist_translateWasserstein_sq`,
  `MeasureTheory.isFrechetBarycenter_two_translateWasserstein_apply_iff`,
  `MeasureTheory.isFrechetBarycenter_two_translateWasserstein_iff`.
- `MeasureTheory.memLp_two_id_of_wassersteinSpace`, `MeasureTheory.affinePushforward`,
  `MeasureTheory.affinePushforward_def`, `MeasureTheory.affinePushforward_toMeasure`,
  `MeasureTheory.affinePushforward_one_zero`,
  `MeasureTheory.affinePushforward_one_eq_translateWasserstein`,
  `MeasureTheory.affinePushforward_comp`, `MeasureTheory.dist_affinePushforward_le`,
  `MeasureTheory.tendsto_affinePushforward`, `MeasureTheory.integral_id_map_affine`,
  `MeasureTheory.covMatrix_map_affine`.
- `MeasureTheory.IsNormalizedLaw`, `MeasureTheory.isNormalizedLaw_def`,
  `MeasureTheory.isNormalizedLaw_iff`, `MeasureTheory.IsNormalizedLaw.integral_id_map_affine`,
  `MeasureTheory.IsNormalizedLaw.covMatrix_map_affine`,
  `MeasureTheory.IsNormalizedLaw.covMatrix_map_affine_of_isHermitian`.
- `MeasureTheory.IsRadiallySymmetric`, `MeasureTheory.isRadiallySymmetric_def`,
  `MeasureTheory.isRadiallySymmetric_iff`,
  `MeasureTheory.isRadiallySymmetric_iff_forall_linearIsometryEquiv`,
  `MeasureTheory.isRadiallySymmetric_dirac_zero`,
  `MeasureTheory.isRadiallySymmetric_uniformBallMeasure_zero`.
- `MeasureTheory.locationScatterFamily`, `MeasureTheory.locationScatterFamily_def`,
  `MeasureTheory.mem_locationScatterFamily_iff`, `MeasureTheory.self_mem_locationScatterFamily`,
  `MeasureTheory.affinePushforward_mem_locationScatterFamily`.
- `MeasureTheory.existsUnique_posDef_sq_eq_sum_smul_sqrt`.
- `MeasureTheory.diracWassersteinLaw`, `MeasureTheory.diracWassersteinLaw_def`,
  `MeasureTheory.diracWassersteinLaw_toMeasure`,
  `MeasureTheory.isNormalizedLaw_uniformBallMeasure_zero_two`,
  `MeasureTheory.isRadiallySymmetric_uniformBallMeasure_zero_two`,
  `MeasureTheory.not_isNormalizedLaw_dirac_single_zero_one`,
  `MeasureTheory.not_isRadiallySymmetric_dirac_single_zero_one`,
  `MeasureTheory.not_isGeodesicallyConvex_pair_dirac_fin_two`,
  `MeasureTheory.not_isClosedUnderBarycenters_pair_dirac_fin_two`.
-/

public section

noncomputable section

open Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Barycenter closure, pairwise Agueh–Carlier, and geodesic convexity -/

section BarycenterClosure

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [StandardBorelSpace X]
  [BorelSpace X] [SecondCountableTopology X]

/-- A subset `K` of `TauCeti.WassersteinSpace p X` is closed under finite `p`-Fréchet
barycenters if every `p`-Fréchet barycenter of any finite convex combination of point masses in `K`
remains in `K`. -/
def IsClosedUnderBarycenters (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Set (TauCeti.WassersteinSpace p X)) :
    Prop :=
  ∀ (N : ℕ) (w : Fin N → ℝ≥0), ∑ j, w j = 1 →
    ∀ μ : Fin N → TauCeti.WassersteinSpace p X, (∀ j, μ j ∈ K) →
      TauCeti.frechetBarycenters p (∑ j, w j • Measure.dirac (μ j)) ⊆ K

/-- Definitional equality for `MeasureTheory.IsClosedUnderBarycenters`. -/
theorem isClosedUnderBarycenters_def (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : Set (TauCeti.WassersteinSpace p X)) :
    IsClosedUnderBarycenters p K =
      (∀ (N : ℕ) (w : Fin N → ℝ≥0), ∑ j, w j = 1 →
        ∀ μ : Fin N → TauCeti.WassersteinSpace p X, (∀ j, μ j ∈ K) →
          TauCeti.frechetBarycenters p (∑ j, w j • Measure.dirac (μ j)) ⊆ K) :=
  (rfl)

/-- Characterization of `MeasureTheory.IsClosedUnderBarycenters`. -/
@[grind =]
theorem isClosedUnderBarycenters_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : Set (TauCeti.WassersteinSpace p X)} :
    IsClosedUnderBarycenters p K ↔
      ∀ (N : ℕ) (w : Fin N → ℝ≥0), ∑ j, w j = 1 →
        ∀ μ : Fin N → TauCeti.WassersteinSpace p X, (∀ j, μ j ∈ K) →
          TauCeti.frechetBarycenters p (∑ j, w j • Measure.dirac (μ j)) ⊆ K :=
  Iff.rfl

/-- Barycenter closure indexed by `Fin N` is equivalent to barycenter closure over arbitrary
`Fintype` index sets in any universe. -/
theorem isClosedUnderBarycenters_iff_fintype.{u} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : Set (TauCeti.WassersteinSpace p X)} :
    IsClosedUnderBarycenters p K ↔
      ∀ {J : Type u} [Fintype J] (w : J → ℝ≥0), ∑ j, w j = 1 →
        ∀ μ : J → TauCeti.WassersteinSpace p X, (∀ j, μ j ∈ K) →
          TauCeti.frechetBarycenters p (∑ j, w j • Measure.dirac (μ j)) ⊆ K := by
  constructor
  · intro hK J _ w hw μ hμ
    let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
    have hw' : ∑ k : Fin (Fintype.card J), w (e.symm k) = 1 :=
      (Equiv.sum_comp e.symm w).trans hw
    have hsum : ∑ j : J, w j • Measure.dirac (μ j) =
        ∑ k : Fin (Fintype.card J), w (e.symm k) • Measure.dirac (μ (e.symm k)) :=
      (Equiv.sum_comp e.symm (fun j ↦ w j • Measure.dirac (μ j))).symm
    rw [hsum]
    exact hK (Fintype.card J) (fun k ↦ w (e.symm k)) hw' (fun k ↦ μ (e.symm k)) fun k ↦ hμ _
  · intro hK N w hw μ hμ
    have hw' : ∑ j : ULift.{u} (Fin N), w j.down = 1 :=
      (Equiv.sum_comp Equiv.ulift w).trans hw
    have hsum : ∑ j : Fin N, w j • Measure.dirac (μ j) =
        ∑ j : ULift.{u} (Fin N), w j.down • Measure.dirac (μ j.down) :=
      (Equiv.sum_comp Equiv.ulift (fun j ↦ w j • Measure.dirac (μ j))).symm
    rw [hsum]
    exact hK (fun j : ULift.{u} (Fin N) ↦ w j.down) hw' (fun j ↦ μ j.down) fun j ↦ hμ _

/-- The empty set in `TauCeti.WassersteinSpace p X` is closed under barycenters. -/
@[simp]
theorem isClosedUnderBarycenters_empty (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosedUnderBarycenters p (∅ : Set (TauCeti.WassersteinSpace p X)) := by
  intro N w hw μ hμ
  obtain ⟨j₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.trans_ne one_ne_zero)
  exact (hμ j₀).elim

/-- The whole space `Set.univ` in `TauCeti.WassersteinSpace p X` is closed under barycenters. -/
@[simp]
theorem isClosedUnderBarycenters_univ (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosedUnderBarycenters p (univ : Set (TauCeti.WassersteinSpace p X)) :=
  fun _ _ _ _ _ ↦ subset_univ _

/-- The intersection of two sets closed under barycenters is closed under barycenters. -/
theorem IsClosedUnderBarycenters.inter {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K₁ K₂ : Set (TauCeti.WassersteinSpace p X)}
    (h₁ : IsClosedUnderBarycenters p K₁) (h₂ : IsClosedUnderBarycenters p K₂) :
    IsClosedUnderBarycenters p (K₁ ∩ K₂) :=
  fun N w hw μ hμ ↦
    subset_inter (h₁ N w hw μ fun j ↦ (hμ j).1) (h₂ N w hw μ fun j ↦ (hμ j).2)

/-- Every singleton `{μ₀}` in `TauCeti.WassersteinSpace p X` over a Polish metric space is closed
under `p`-Fréchet barycenters for `1 ≤ p < ∞`. -/
theorem isClosedUnderBarycenters_singleton {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (μ₀ : TauCeti.WassersteinSpace p Y) :
    IsClosedUnderBarycenters p ({μ₀} : Set (TauCeti.WassersteinSpace p Y)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  intro N w hw μ hμ ν hν
  have hμ_eq : ∀ j, μ j = μ₀ := fun j ↦ mem_singleton_iff.1 (hμ j)
  have hmin := (TauCeti.WassersteinSpace.isFrechetBarycenter_sum_smul_dirac_iff_isMinOn
    (w := w) hp_top μ ν).1 (TauCeti.mem_frechetBarycenters.1 hν)
  have hle := isMinOn_iff.1 hmin μ₀ (mem_univ _)
  have hsum : (∑ j : Fin N, (w j : ℝ≥0∞)) = 1 := by exact_mod_cast hw
  simp only [hμ_eq, TauCeti.wassersteinEDist_self,
    ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hp_top), mul_zero, Finset.sum_const_zero,
    ← Finset.sum_mul, hsum, one_mul, nonpos_iff_eq_zero] at hle
  have h0 : edist ν μ₀ = 0 := by
    rw [TauCeti.WassersteinSpace.edist_def]
    exact (ENNReal.rpow_eq_zero_iff_of_pos (ENNReal.toReal_pos hp0 hp_top)).1 hle
  exact mem_singleton_iff.2 (edist_eq_zero.1 h0)

end BarycenterClosure

/-! ### Pairwise variance identities and Agueh–Carlier characterization -/

section PairwiseVariance

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algebraic pairwise variance identity in a real inner product space: for weights summing to `1`,
the weighted squared deviation from the weighted mean equals half the double weighted sum of
pairwise squared distances. -/
theorem sum_mul_norm_sub_sq_eq_half_sum_mul_mul_norm_sub_sq {J : Type*} [Fintype J] {w : J → ℝ}
    (hw : ∑ j, w j = 1) (x : J → E) :
    ∑ i, w i * ‖(∑ j, w j • x j) - x i‖ ^ 2 =
      ∑ i, ∑ j, w i * w j * (‖x i - x j‖ ^ 2 / 2) := by
  set m := ∑ j, w j • x j
  have hdouble :
      ∑ i, ∑ j, w i * w j * ‖x i - x j‖ ^ 2 = 2 * ∑ i, w i * ‖m - x i‖ ^ 2 := by
    calc ∑ i, ∑ j, w i * w j * ‖x i - x j‖ ^ 2
        = ∑ i, w i * (∑ j, w j * ‖x i - x j‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ i, w i * (‖x i - m‖ ^ 2 + ∑ j, w j * ‖m - x j‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.univ.sum_mul_norm_sub_sq_eq hw (x i) x]
      _ = ∑ i, w i * ‖m - x i‖ ^ 2 + (∑ i, w i) * (∑ j, w j * ‖m - x j‖ ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, norm_sub_rev _ m]
      _ = 2 * ∑ i, w i * ‖m - x i‖ ^ 2 := by
          rw [hw, one_mul, two_mul]
  have hrhs :
      ∑ i, ∑ j, w i * w j * (‖x i - x j‖ ^ 2 / 2) =
        (∑ i, ∑ j, w i * w j * ‖x i - x j‖ ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrhs, hdouble]
  ring

/-- Extended-valued (`ℝ≥0∞`) pairwise variance identity in a real inner product space for
nonnegative weights summing to `1`. -/
theorem sum_mul_edist_sq_eq_sum_sum_edist_sq_div_two {J : Type*} [Fintype J] {w : J → ℝ≥0}
    (hw : ∑ j, w j = 1) (x : J → E) :
    ∑ i, (w i : ℝ≥0∞) * edist (∑ j, (w j : ℝ) • x j) (x i) ^ 2 =
      ∑ i, ∑ j, (w i : ℝ≥0∞) * (w j : ℝ≥0∞) * (edist (x i) (x j) ^ 2 / 2) := by
  have hreal := sum_mul_norm_sub_sq_eq_half_sum_mul_mul_norm_sub_sq
    (w := fun j ↦ (w j : ℝ)) (by exact_mod_cast hw) x
  have hlhs :
      ∑ i, (w i : ℝ≥0∞) * edist (∑ j, (w j : ℝ) • x j) (x i) ^ 2 =
        ENNReal.ofReal (∑ i, (w i : ℝ) * ‖(∑ j, (w j : ℝ) • x j) - x i‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (w i).coe_nonneg]
  have hrhs :
      ∑ i, ∑ j, (w i : ℝ≥0∞) * (w j : ℝ≥0∞) * (edist (x i) (x j) ^ 2 / 2) =
        ENNReal.ofReal (∑ i, ∑ j, (w i : ℝ) * (w j : ℝ) * (‖x i - x j‖ ^ 2 / 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_ofNat (2 : ℕ), ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (w i).coe_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg (w i).coe_nonneg (w j).coe_nonneg)]
  rw [hlhs, hrhs, hreal]

end PairwiseVariance

section HilbertBarycenters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Pairwise Agueh–Carlier value identity.** On a separable real Hilbert space, the quadratic
Wasserstein barycenter infimum equals the multi-marginal infimum with pairwise quadratic cost
`∑ i, ∑ j, w i * w j * (edist (x i) (x j) ^ 2 / 2)`. -/
theorem iInf_sum_mul_wassersteinEDist_sq_eq_pairwise {J : Type*} [Fintype J] {w : J → ℝ≥0}
    (hw : ∑ j, w j = 1) (μ : J → Measure E) [∀ j, IsProbabilityMeasure (μ j)] :
    ⨅ (ν : Measure E) (_ : IsProbabilityMeasure ν),
        ∑ j, (w j : ℝ≥0∞) * TauCeti.wassersteinEDist 2 ν (μ j) ^ 2 =
      ⨅ (γ : Measure (J → E)) (_ : TauCeti.Measure.IsMultiCoupling γ μ),
        ∫⁻ x, ∑ i, ∑ j, (w i : ℝ≥0∞) * (w j : ℝ≥0∞) * (edist (x i) (x j) ^ 2 / 2) ∂γ := by
  rw [TauCeti.iInf_sum_mul_wassersteinEDist_sq_eq hw μ]
  simp_rw [sum_mul_edist_sq_eq_sum_sum_edist_sq_div_two hw]

/-- **Pairwise Agueh–Carlier characterization of quadratic Wasserstein barycenters.** On a
separable real Hilbert space, a law `ν` in `P₂(E)` is a quadratic Fréchet barycenter of
`∑ j, w j • δ_{μ j}` if and only if it is the weighted-mean pushforward of a multi-coupling
minimizing the pairwise quadratic cost `∫⁻ x, ∑ i, ∑ j, w i * w j * (edist (x i) (x j) ^ 2 / 2)`.
-/
theorem isFrechetBarycenter_two_iff_exists_isMinOn_pairwise {J : Type*} [Fintype J]
    {w : J → ℝ≥0} (hw : ∑ j, w j = 1) (μ : J → TauCeti.WassersteinSpace 2 E)
    (ν : TauCeti.WassersteinSpace 2 E) :
    TauCeti.IsFrechetBarycenter 2 (∑ j, w j • Measure.dirac (μ j)) ν ↔
      ∃ γ : Measure (J → E),
        TauCeti.Measure.IsMultiCoupling γ (fun j ↦ ((μ j : ProbabilityMeasure E) : Measure E)) ∧
        IsMinOn
          (fun γ' ↦ ∫⁻ x, ∑ i, ∑ j,
            (w i : ℝ≥0∞) * (w j : ℝ≥0∞) * (edist (x i) (x j) ^ 2 / 2) ∂γ')
          {γ' | TauCeti.Measure.IsMultiCoupling γ'
            (fun j ↦ ((μ j : ProbabilityMeasure E) : Measure E))} γ ∧
        γ.map (fun x ↦ ∑ j, (w j : ℝ) • x j) =
          ((ν : ProbabilityMeasure E) : Measure E) := by
  rw [TauCeti.isFrechetBarycenter_two_iff_exists_isMinOn_lintegral_map_eq hw μ ν]
  simp_rw [sum_mul_edist_sq_eq_sum_sum_edist_sq_div_two hw]

/-- Bridge identity rewriting a two-point convex combination of Dirac measures in `ℝ≥0∞` scalar
form as a `Fin 2` weighted sum with `ℝ≥0` weights summing to `1`. -/
theorem ofReal_smul_dirac_add_ofReal_smul_dirac_eq_sum_fin_two {α : Type*} [MeasurableSpace α]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x₀ x₁ : α) :
    ENNReal.ofReal (1 - t) • Measure.dirac x₀ + ENNReal.ofReal t • Measure.dirac x₁ =
      ∑ j : Fin 2,
        (![⟨1 - t, sub_nonneg.2 ht.2⟩, ⟨t, ht.1⟩] : Fin 2 → ℝ≥0) j •
          Measure.dirac (![x₀, x₁] j) := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.2 ht.2), ENNReal.ofReal_eq_coe_nnreal ht.1]
  rfl

/-- Measurable equivalence identifying `Fin 2 → E` with `E × E`. -/
private def finTwoArrowMeasurableEquiv (X : Type*) [MeasurableSpace X] :
    (Fin 2 → X) ≃ᵐ X × X where
  toFun x := (x 0, x 1)
  invFun z := ![z.1, z.2]
  left_inv x := by
    funext j
    fin_cases j <;> rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  measurable_invFun := measurable_pi_iff.2 fun j ↦ by
    fin_cases j
    · exact measurable_fst
    · exact measurable_snd

private lemma isMultiCoupling_fin_two_iff {X : Type*} [MeasurableSpace X]
    {μ₀ μ₁ : Measure X} {γ : Measure (Fin 2 → X)} :
    TauCeti.Measure.IsMultiCoupling γ ![μ₀, μ₁] ↔
      TauCeti.IsCoupling (γ.map (finTwoArrowMeasurableEquiv X)) μ₀ μ₁ := by
  constructor
  · intro hγ
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst (finTwoArrowMeasurableEquiv X).measurable]
      exact hγ.marginal_eq 0
    · rw [Measure.snd, Measure.map_map measurable_snd (finTwoArrowMeasurableEquiv X).measurable]
      exact hγ.marginal_eq 1
  · intro hπ
    refine ⟨fun j ↦ ?_⟩
    fin_cases j
    · have h0 := hπ.fst_eq
      rw [Measure.fst, Measure.map_map measurable_fst
        (finTwoArrowMeasurableEquiv X).measurable] at h0
      exact h0
    · have h1 := hπ.snd_eq
      rw [Measure.snd, Measure.map_map measurable_snd
        (finTwoArrowMeasurableEquiv X).measurable] at h1
      exact h1

private lemma sum_fin_two_weights {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ j : Fin 2, (![⟨1 - t, sub_nonneg.2 ht.2⟩, ⟨t, ht.1⟩] : Fin 2 → ℝ≥0) j = 1 := by
  apply NNReal.coe_injective
  rw [Fin.sum_univ_two]
  exact sub_add_cancel 1 t

omit [InnerProductSpace ℝ E] in
private lemma isFrechetBarycenter_two_dirac_iff (μ₀ ν : TauCeti.WassersteinSpace 2 E) :
    TauCeti.IsFrechetBarycenter 2 (Measure.dirac μ₀) ν ↔ ν = μ₀ := by
  have hsum : Measure.dirac μ₀ =
      ∑ j : Fin 1, (1 : ℝ≥0) • Measure.dirac ((fun _ : Fin 1 ↦ μ₀) j) := by
    simp
  rw [hsum, TauCeti.WassersteinSpace.isFrechetBarycenter_sum_smul_dirac_iff_isMinOn
    (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top, isMinOn_univ_iff]
  simp only [Finset.univ_unique, Finset.sum_singleton, ENNReal.coe_one, one_mul,
    ENNReal.toReal_ofNat, ENNReal.rpow_two]
  constructor
  · intro h
    have h0 := h μ₀
    rw [TauCeti.wassersteinEDist_self, zero_pow two_ne_zero, nonpos_iff_eq_zero,
      sq_eq_zero_iff] at h0
    exact edist_eq_zero.1 (by rwa [TauCeti.WassersteinSpace.edist_def])
  · rintro rfl z
    rw [TauCeti.wassersteinEDist_self, zero_pow two_ne_zero]
    exact zero_le

/-- **Two-point quadratic Wasserstein barycenters are geodesic points.** On a separable real
Hilbert space, for `t ∈ [0, 1]` and `μ₀, μ₁, ν ∈ P₂(E)`, `ν` is a quadratic Fréchet barycenter of
`(1 - t) δ_{μ₀} + t δ_{μ₁}` if and only if `ν = γ t` for some constant-speed minimizing geodesic
segment `γ` from `μ₀` to `μ₁`. -/
theorem isFrechetBarycenter_two_pair_iff_exists_isGeodesicSegment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₁ ν : TauCeti.WassersteinSpace 2 E) :
    TauCeti.IsFrechetBarycenter 2
        (ENNReal.ofReal (1 - t) • Measure.dirac μ₀ + ENNReal.ofReal t • Measure.dirac μ₁) ν ↔
      ∃ γ : ℝ → TauCeti.WassersteinSpace 2 E, TauCeti.IsGeodesicSegment γ μ₀ μ₁ ∧ γ t = ν := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp only [sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul, add_zero,
      isFrechetBarycenter_two_dirac_iff]
    constructor
    · rintro rfl
      obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment ν μ₁
      exact ⟨γ, hγ, hγ.source⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact hγ.source
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp only [sub_self, ENNReal.ofReal_zero, zero_smul, ENNReal.ofReal_one, one_smul, zero_add,
      isFrechetBarycenter_two_dirac_iff]
    constructor
    · rintro rfl
      obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment μ₀ ν
      exact ⟨γ, hγ, hγ.target⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact hγ.target
  -- Strict interior case `0 < t < 1`: pairwise Agueh–Carlier identifies optimal multi-couplings
  -- with optimal two-marginal couplings, whose linear interpolations are the geodesics of `P₂(E)`.
  let w : Fin 2 → ℝ≥0 := ![⟨1 - t, sub_nonneg.2 ht.2⟩, ⟨t, ht.1⟩]
  have hw : ∑ j : Fin 2, w j = 1 := sum_fin_two_weights ht
  let c : ℝ≥0∞ := (w 0 : ℝ≥0∞) * (w 1 : ℝ≥0∞)
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (ENNReal.coe_ne_zero.2 ?_) (ENNReal.coe_ne_zero.2 ?_)
    · exact ne_of_gt (sub_pos.2 ht1)
    · exact ne_of_gt ht0
  have hctop : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  let e := finTwoArrowMeasurableEquiv E
  have hcost_pt (x : Fin 2 → E) :
      ∑ i : Fin 2, ∑ j : Fin 2,
          (w i : ℝ≥0∞) * (w j : ℝ≥0∞) * (edist (x i) (x j) ^ 2 / 2) =
        c * edist (x 0) (x 1) ^ 2 := by
    simp only [Fin.sum_univ_two, edist_self, zero_pow two_ne_zero, ENNReal.zero_div, mul_zero,
      zero_add, add_zero, edist_comm (x 1) (x 0)]
    have hmul : (w 1 : ℝ≥0∞) * (w 0 : ℝ≥0∞) = c := mul_comm _ _
    rw [hmul, ← mul_add, ENNReal.add_halves]
  have hlint_eq (γ : Measure (Fin 2 → E)) :
      ∫⁻ x, ∑ i : Fin 2, ∑ j : Fin 2,
          (w i : ℝ≥0∞) * (w j : ℝ≥0∞) * (edist (x i) (x j) ^ 2 / 2) ∂γ =
        c * ∫⁻ z, edist z.1 z.2 ^ 2 ∂(γ.map e) := by
    simp_rw [hcost_pt]
    rw [lintegral_const_mul' _ _ hctop,
      lintegral_map (measurable_edist.pow_const 2) e.measurable]
    rfl
  have hmean_eq (γ : Measure (Fin 2 → E)) :
      γ.map (fun x : Fin 2 → E ↦ ∑ j : Fin 2, (w j : ℝ) • x j) =
        (γ.map e).map (fun z : E × E ↦ (1 - t) • z.1 + t • z.2) := by
    rw [Measure.map_map (by fun_prop) e.measurable]
    congr 1
    funext x
    simp only [Fin.sum_univ_two]
    rfl
  have hμ_arr : (fun j : Fin 2 ↦ (((![μ₀, μ₁] j : TauCeti.WassersteinSpace 2 E) :
      ProbabilityMeasure E) : Measure E)) =
      ![((μ₀ : ProbabilityMeasure E) : Measure E), ((μ₁ : ProbabilityMeasure E) : Measure E)] := by
    funext j
    fin_cases j <;> rfl
  rw [ofReal_smul_dirac_add_ofReal_smul_dirac_eq_sum_fin_two ht,
    isFrechetBarycenter_two_iff_exists_isMinOn_pairwise hw]
  simp only [hμ_arr]
  constructor
  · rintro ⟨γ, hγ, hmin, hmap⟩
    have hπc : TauCeti.IsCoupling (γ.map e)
        ((μ₀ : ProbabilityMeasure E) : Measure E) ((μ₁ : ProbabilityMeasure E) : Measure E) :=
      isMultiCoupling_fin_two_iff.1 hγ
    have hπopt : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) (γ.map e)
        ((μ₀ : ProbabilityMeasure E) : Measure E) ((μ₁ : ProbabilityMeasure E) : Measure E) := by
      refine TauCeti.isOptimalCoupling_iff.2 ⟨hπc, fun σ hσ ↦ ?_⟩
      have hσ' : TauCeti.Measure.IsMultiCoupling (σ.map e.symm)
          ![((μ₀ : ProbabilityMeasure E) : Measure E),
            ((μ₁ : ProbabilityMeasure E) : Measure E)] := by
        rw [isMultiCoupling_fin_two_iff, e.map_map_symm]
        exact hσ
      have hle := isMinOn_iff.1 hmin (σ.map e.symm) hσ'
      rw [hlint_eq γ, hlint_eq (σ.map e.symm), e.map_map_symm] at hle
      simpa only [ENNReal.rpow_two] using (ENNReal.mul_le_mul_iff_right hc0 hctop).1 hle
    have hopt_lp :
        eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 (γ.map e) =
          TauCeti.wassersteinEDist 2 ((μ₀ : ProbabilityMeasure E) : Measure E)
            ((μ₁ : ProbabilityMeasure E) : Measure E) :=
      ((TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top).1 (by simpa only [ENNReal.toReal_ofNat] using hπopt)).2
    obtain ⟨g, hg, hgt⟩ :=
      TauCeti.WassersteinSpace.exists_isGeodesicSegment_map_smul_add_smul hπc hopt_lp
    refine ⟨g, hg, ?_⟩
    apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    rw [hgt t ht, ← hmean_eq γ, hmap]
  · rintro ⟨g, hg, rfl⟩
    have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
    obtain ⟨π, hπopt, hgt⟩ :=
      (TauCeti.WassersteinSpace.isGeodesicSegment_iff_exists_isOptimalCoupling h12
        ENNReal.ofNat_ne_top).1 hg
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hπopt
    refine ⟨π.map e.symm, ?_, ?_, ?_⟩
    · rw [isMultiCoupling_fin_two_iff, e.map_map_symm]
      exact hπopt.toIsCoupling
    · refine isMinOn_iff.2 fun γ' hγ' ↦ ?_
      rw [hlint_eq (π.map e.symm), hlint_eq γ', e.map_map_symm]
      exact mul_le_mul_right
        (hπopt.lintegral_le (isMultiCoupling_fin_two_iff.1 hγ')) c
    · rw [hmean_eq (π.map e.symm), e.map_map_symm, ← hgt t ht]

/-- **Barycenter closure implies geodesic convexity.** Every subset of `P₂(E)` over a separable
real Hilbert space `E` that is closed under finite quadratic Wasserstein barycenters is geodesically
convex. -/
theorem IsClosedUnderBarycenters.isGeodesicallyConvex {K : Set (TauCeti.WassersteinSpace 2 E)}
    (hK : IsClosedUnderBarycenters 2 K) : TauCeti.IsGeodesicallyConvexSet K := by
  rw [TauCeti.isGeodesicallyConvexSet_def]
  intro μ₀ hμ₀ μ₁ hμ₁ γ hγ t ht
  have hb : TauCeti.IsFrechetBarycenter 2
      (ENNReal.ofReal (1 - t) • Measure.dirac μ₀ + ENNReal.ofReal t • Measure.dirac μ₁) (γ t) :=
    (isFrechetBarycenter_two_pair_iff_exists_isGeodesicSegment ht μ₀ μ₁ (γ t)).2 ⟨γ, hγ, rfl⟩
  rw [ofReal_smul_dirac_add_ofReal_smul_dirac_eq_sum_fin_two ht] at hb
  exact hK 2 _ (sum_fin_two_weights ht) ![μ₀, μ₁] (Fin.forall_fin_two.2 ⟨hμ₀, hμ₁⟩)
    (TauCeti.mem_frechetBarycenters.2 hb)

/-- **Existence and uniqueness of two-point quadratic barycenters under an absolutely continuous
endpoint.** On a finite-dimensional real inner product space `E` equipped with an additive Haar
measure `ρ`, if `μ₀ ≪ ρ` and `t ∈ [0, 1]`, then `(1 - t) δ_{μ₀} + t δ_{μ₁}` has a unique quadratic
Fréchet barycenter in `P₂(E)`. -/
theorem existsUnique_isFrechetBarycenter_two_pair_of_absolutelyContinuous [FiniteDimensional ℝ E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {μ₀ : TauCeti.WassersteinSpace 2 E} (hμ₀ : ((μ₀ : ProbabilityMeasure E) : Measure E) ≪ ρ)
    (μ₁ : TauCeti.WassersteinSpace 2 E) :
    ∃! ν : TauCeti.WassersteinSpace 2 E,
      TauCeti.IsFrechetBarycenter 2
        (ENNReal.ofReal (1 - t) • Measure.dirac μ₀ + ENNReal.ofReal t • Measure.dirac μ₁) ν := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · refine ⟨μ₁, ?_, fun ν hν ↦ ?_⟩
    · simp [isFrechetBarycenter_two_dirac_iff]
    · simpa [isFrechetBarycenter_two_dirac_iff] using hν
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let w : Fin 2 → ℝ≥0 := ![⟨1 - t, sub_nonneg.2 ht.2⟩, ⟨t, ht.1⟩]
  have hw : ∑ j : Fin 2, w j = 1 := sum_fin_two_weights ht
  have hw0 : w 0 ≠ 0 := by
    intro h
    have h0 : (1 - t : ℝ) = 0 := congrArg NNReal.toReal h
    linarith
  rw [ofReal_smul_dirac_add_ofReal_smul_dirac_eq_sum_fin_two ht]
  obtain ⟨ν, hν⟩ :=
    TauCeti.WassersteinSpace.exists_isFrechetBarycenter_sum_smul_dirac (p := 2)
      ENNReal.ofNat_ne_top hw ![μ₀, μ₁]
  have hsub := TauCeti.WassersteinSpace.subsingleton_frechetBarycenters_two_sum_smul_dirac
    (ρ := ρ) (w := w) (μ := ![μ₀, μ₁]) (j := 0) hw0 hμ₀
  exact ⟨ν, hν, fun ν' hν' ↦
    hsub (TauCeti.mem_frechetBarycenters.2 hν') (TauCeti.mem_frechetBarycenters.2 hν)⟩

end HilbertBarycenters

/-! ### 2. Translation equivariance of quadratic Wasserstein barycenters -/

section MemLpId

/-- Every law in `TauCeti.WassersteinSpace 2 E` over a separable normed space has finite second
moment `MemLp id 2`. -/
theorem memLp_two_id_of_wassersteinSpace {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : TauCeti.WassersteinSpace 2 E) :
    MemLp id 2 ((μ : ProbabilityMeasure E) : Measure E) := by
  have hmom := (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E))
    measurable_edist_right.aestronglyMeasurable).1 μ.hasFiniteMoment
  refine (memLp_congr_eNorm (f := fun y : E ↦ edist (0 : E) y) (g := id)
    measurable_edist_right.aestronglyMeasurable aestronglyMeasurable_id (.of_forall fun y ↦ ?_)).1
    hmom
  simp [edist_zero_left, eNorm_eq_nnNorm]

end MemLpId

section Translation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Translation pushforward `μ ↦ (x ↦ x + m)_# μ` on the quadratic Wasserstein space `P₂(E)`. -/
def translateWasserstein (m : E) (μ : TauCeti.WassersteinSpace 2 E) :
    TauCeti.WassersteinSpace 2 E :=
  TauCeti.WassersteinSpace.map (fun x ↦ x + m) (fun _ ↦ measurable_edist_right)
    (continuous_add_const m).measurable (isometry_add_right m).lipschitzWith μ

/-- Definitional equality for `MeasureTheory.translateWasserstein`. -/
theorem translateWasserstein_def (m : E) (μ : TauCeti.WassersteinSpace 2 E) :
    translateWasserstein m μ =
      TauCeti.WassersteinSpace.map (fun x ↦ x + m) (fun _ ↦ measurable_edist_right)
        (continuous_add_const m).measurable (isometry_add_right m).lipschitzWith μ :=
  (rfl)

/-- The measure underlying `translateWasserstein m μ` is the pushforward of `μ` by `x ↦ x + m`. -/
@[simp]
theorem translateWasserstein_toMeasure (m : E) (μ : TauCeti.WassersteinSpace 2 E) :
    ((translateWasserstein m μ : ProbabilityMeasure E) : Measure E) =
      ((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ x + m) := by
  rw [translateWasserstein_def, TauCeti.WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map]

/-- Translating by `0` leaves a law in `P₂(E)` unchanged. -/
@[simp]
theorem translateWasserstein_zero (μ : TauCeti.WassersteinSpace 2 E) :
    translateWasserstein (0 : E) μ = μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simp only [translateWasserstein_toMeasure, add_zero, Measure.map_id']

/-- Composing two translations in `P₂(E)` adds their shift vectors. -/
theorem translateWasserstein_add (m₁ m₂ : E) (μ : TauCeti.WassersteinSpace 2 E) :
    translateWasserstein m₁ (translateWasserstein m₂ μ) = translateWasserstein (m₁ + m₂) μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [translateWasserstein_toMeasure, translateWasserstein_toMeasure,
    translateWasserstein_toMeasure,
    Measure.map_map (continuous_add_const m₁).measurable (continuous_add_const m₂).measurable]
  congr 1
  funext x
  simp only [Function.comp_apply]
  abel

/-- Translating by `m` and then by `-m` recovers the original law. -/
@[simp]
theorem translateWasserstein_neg_add (m : E) (μ : TauCeti.WassersteinSpace 2 E) :
    translateWasserstein (-m) (translateWasserstein m μ) = μ := by
  rw [translateWasserstein_add, neg_add_cancel, translateWasserstein_zero]

/-- Translation pushforward on `P₂(E)` is injective. -/
theorem translateWasserstein_injective (m : E) :
    Function.Injective (translateWasserstein (E := E) m) := fun μ ν h ↦ by
  simpa only [translateWasserstein_neg_add] using congrArg (translateWasserstein (-m)) h

end Translation

section TranslationEquivariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private lemma integral_id_translateWasserstein (a : E) (μ : TauCeti.WassersteinSpace 2 E) :
    ∫ x, x ∂((translateWasserstein a μ : ProbabilityMeasure E) : Measure E) =
      (∫ x, x ∂((μ : ProbabilityMeasure E) : Measure E)) + a := by
  have hμ : Integrable (fun x : E ↦ x) ((μ : ProbabilityMeasure E) : Measure E) :=
    (memLp_two_id_of_wassersteinSpace μ).integrable one_le_two
  rw [translateWasserstein_toMeasure,
    integral_map (continuous_add_const a).measurable.aemeasurable
      (f := fun x : E ↦ x) aestronglyMeasurable_id,
    integral_add hμ (integrable_const a), integral_const, probReal_univ, one_smul]

private lemma dist_translateWasserstein_sq_le (a b : E) (μ ν : TauCeti.WassersteinSpace 2 E) :
    dist (translateWasserstein a μ) (translateWasserstein b ν) ^ 2 ≤
      dist μ ν ^ 2 +
        2 * ⟪(∫ x, x ∂((μ : ProbabilityMeasure E) : Measure E)) -
          (∫ y, y ∂((ν : ProbabilityMeasure E) : Measure E)), a - b⟫ +
        ‖a - b‖ ^ 2 := by
  obtain ⟨π, hπ, hmem, hdist, -⟩ :=
    TauCeti.WassersteinSpace.exists_dist_sq_eq_integral_isGeodesicSegment_map_smul_add_smul μ ν
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have ha_m : Measurable (fun x : E ↦ x + a) := (continuous_add_const a).measurable
  have hb_m : Measurable (fun x : E ↦ x + b) := (continuous_add_const b).measurable
  have hπ' : TauCeti.IsCoupling (π.map (Prod.map (· + a) (· + b)))
      ((translateWasserstein a μ : ProbabilityMeasure E) : Measure E)
      ((translateWasserstein b ν : ProbabilityMeasure E) : Measure E) := by
    rw [translateWasserstein_toMeasure, translateWasserstein_toMeasure]
    exact hπ.map ha_m hb_m
  have h1 : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have h2 : Integrable (fun z : E × E ↦ 2 * ⟪z.1 - z.2, a - b⟫) π :=
    ((hmem.integrable one_le_two).inner_const (a - b)).const_mul 2
  have hfst : Integrable (Prod.fst : E × E → E) π :=
    ((memLp_two_id_of_wassersteinSpace μ).comp_measurePreserving
      hπ.measurePreserving_fst).integrable one_le_two
  have hsnd : Integrable (Prod.snd : E × E → E) π :=
    ((memLp_two_id_of_wassersteinSpace ν).comp_measurePreserving
      hπ.measurePreserving_snd).integrable one_le_two
  have hint_sub : ∫ z, (z.1 - z.2) ∂π =
      (∫ x, x ∂((μ : ProbabilityMeasure E) : Measure E)) -
        (∫ y, y ∂((ν : ProbabilityMeasure E) : Measure E)) := by
    rw [integral_sub hfst hsnd]
    have h1eq : ∫ z, z.1 ∂π = ∫ x, x ∂((μ : ProbabilityMeasure E) : Measure E) := by
      rw [← hπ.fst_eq, Measure.fst,
        integral_map measurable_fst.aemeasurable (f := fun x : E ↦ x) aestronglyMeasurable_id]
    have h2eq : ∫ z, z.2 ∂π = ∫ y, y ∂((ν : ProbabilityMeasure E) : Measure E) := by
      rw [← hπ.snd_eq, Measure.snd,
        integral_map measurable_snd.aemeasurable (f := fun x : E ↦ x) aestronglyMeasurable_id]
    rw [h1eq, h2eq]
  have hint_inner : ∫ z, 2 * ⟪z.1 - z.2, a - b⟫ ∂π =
      2 * ⟪(∫ x, x ∂((μ : ProbabilityMeasure E) : Measure E)) -
        (∫ y, y ∂((ν : ProbabilityMeasure E) : Measure E)), a - b⟫ := by
    rw [integral_const_mul, ← hint_sub]
    congr 1
    simpa only [real_inner_comm (a - b)] using
      integral_inner (hmem.integrable one_le_two) (c := a - b)
  calc dist (translateWasserstein a μ) (translateWasserstein b ν) ^ 2
      ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(π.map (Prod.map (· + a) (· + b))) :=
        TauCeti.WassersteinSpace.dist_sq_le_integral hπ'
    _ = ∫ z, (‖z.1 - z.2‖ ^ 2 + 2 * ⟪z.1 - z.2, a - b⟫ + ‖a - b‖ ^ 2) ∂π := by
        rw [integral_map (ha_m.prodMap hb_m).aemeasurable (by fun_prop)]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        have hre : (z.1 + a) - (z.2 + b) = (z.1 - z.2) + (a - b) := by abel
        simp only [Prod.map_fst, Prod.map_snd, hre, norm_add_sq_real]
    _ = (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) + (∫ z, 2 * ⟪z.1 - z.2, a - b⟫ ∂π) + ‖a - b‖ ^ 2 := by
        have h12 : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 + 2 * ⟪z.1 - z.2, a - b⟫) π :=
          h1.add h2
        rw [integral_add h12 (integrable_const _), integral_add h1 h2, integral_const,
          probReal_univ, one_smul]
    _ = dist μ ν ^ 2 +
          2 * ⟪(∫ x, x ∂((μ : ProbabilityMeasure E) : Measure E)) -
            (∫ y, y ∂((ν : ProbabilityMeasure E) : Measure E)), a - b⟫ +
          ‖a - b‖ ^ 2 := by
        rw [← hdist, hint_inner]

/-- **Quadratic translation shift identity.** Translating two laws in `P₂(E)` shifts their
squared `2`-Wasserstein distance by `2 ⟪mean(μ) - mean(ν), a - b⟫ + ‖a - b‖ ^ 2`. -/
theorem dist_translateWasserstein_sq (a b : E) (μ ν : TauCeti.WassersteinSpace 2 E) :
    dist (translateWasserstein a μ) (translateWasserstein b ν) ^ 2 =
      dist μ ν ^ 2 +
        2 * ⟪(∫ x, x ∂((μ : ProbabilityMeasure E) : Measure E)) -
          (∫ y, y ∂((ν : ProbabilityMeasure E) : Measure E)), a - b⟫ +
        ‖a - b‖ ^ 2 := by
  refine le_antisymm (dist_translateWasserstein_sq_le a b μ ν) ?_
  have hrev := dist_translateWasserstein_sq_le (-a) (-b)
    (translateWasserstein a μ) (translateWasserstein b ν)
  rw [translateWasserstein_neg_add, translateWasserstein_neg_add,
    integral_id_translateWasserstein, integral_id_translateWasserstein] at hrev
  have hdiff : ((∫ x, x ∂((μ : ProbabilityMeasure E) : Measure E)) + a) -
      ((∫ y, y ∂((ν : ProbabilityMeasure E) : Measure E)) + b) =
      ((∫ x, x ∂((μ : ProbabilityMeasure E) : Measure E)) -
        (∫ y, y ∂((ν : ProbabilityMeasure E) : Measure E))) + (a - b) := by abel
  have hneg : -a - -b = -(a - b) := by abel
  rw [hdiff, hneg, inner_neg_right, inner_add_left, real_inner_self_eq_norm_sq, norm_neg] at hrev
  linarith

omit [InnerProductSpace ℝ E] in
private lemma isFrechetBarycenter_two_sum_smul_dirac_iff_dist_sq {J : Type*} [Fintype J]
    {w : J → ℝ≥0} (μ : J → TauCeti.WassersteinSpace 2 E) (ν : TauCeti.WassersteinSpace 2 E) :
    TauCeti.IsFrechetBarycenter 2 (∑ j, w j • Measure.dirac (μ j)) ν ↔
      ∀ z : TauCeti.WassersteinSpace 2 E,
        ∑ j, (w j : ℝ) * dist ν (μ j) ^ 2 ≤ ∑ j, (w j : ℝ) * dist z (μ j) ^ 2 := by
  rw [TauCeti.WassersteinSpace.isFrechetBarycenter_sum_smul_dirac_iff_isMinOn (p := (2 : ℝ≥0∞))
      ENNReal.ofNat_ne_top,
    isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  have hrew (u : TauCeti.WassersteinSpace 2 E) :
      ∑ j, (w j : ℝ≥0∞) *
          TauCeti.wassersteinEDist 2 ((u : ProbabilityMeasure E) : Measure E)
            ((μ j : ProbabilityMeasure E) : Measure E) ^ (2 : ℝ≥0∞).toReal =
        ENNReal.ofReal (∑ j, (w j : ℝ) * dist u (μ j) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← TauCeti.WassersteinSpace.edist_def, edist_dist,
      ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (w j).coe_nonneg]
  rw [hrew ν, hrew z, ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ by positivity)]

/-- **Translation equivariance of quadratic Wasserstein barycenters (direct form).** Translating
input laws `μ j` by `m j` translates their quadratic Fréchet barycenters by the weighted mean
shift `∑ j, w j • m j`. -/
theorem isFrechetBarycenter_two_translateWasserstein_apply_iff {J : Type*} [Fintype J]
    {w : J → ℝ≥0} (hw : ∑ j, w j = 1) (μ : J → TauCeti.WassersteinSpace 2 E) (m : J → E)
    (μ_bar : TauCeti.WassersteinSpace 2 E) :
    TauCeti.IsFrechetBarycenter 2
        (∑ j, w j • Measure.dirac (translateWasserstein (m j) (μ j)))
        (translateWasserstein (∑ j, (w j : ℝ) • m j) μ_bar) ↔
      TauCeti.IsFrechetBarycenter 2 (∑ j, w j • Measure.dirac (μ j)) μ_bar := by
  set mbar : E := ∑ j, (w j : ℝ) • m j
  have hw_real : ∑ j, (w j : ℝ) = 1 := by exact_mod_cast hw
  have hzero : ∑ j, (w j : ℝ) • (mbar - m j) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_real, one_smul, mbar,
      sub_self]
  let C : ℝ := ∑ j, (w j : ℝ) *
    (2 * ⟪-(∫ y, y ∂((μ j : ProbabilityMeasure E) : Measure E)), mbar - m j⟫ +
      ‖mbar - m j‖ ^ 2)
  have hshift (z : TauCeti.WassersteinSpace 2 E) :
      ∑ j, (w j : ℝ) * dist (translateWasserstein mbar z) (translateWasserstein (m j) (μ j)) ^ 2 =
        (∑ j, (w j : ℝ) * dist z (μ j) ^ 2) + C := by
    have hcross : ∑ j, (w j : ℝ) *
        (2 * ⟪∫ x, x ∂((z : ProbabilityMeasure E) : Measure E), mbar - m j⟫) = 0 := by
      calc ∑ j, (w j : ℝ) *
            (2 * ⟪∫ x, x ∂((z : ProbabilityMeasure E) : Measure E), mbar - m j⟫)
          = 2 * ∑ j, ⟪∫ x, x ∂((z : ProbabilityMeasure E) : Measure E),
              (w j : ℝ) • (mbar - m j)⟫ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [real_inner_smul_right]
            ring
        _ = 2 * ⟪∫ x, x ∂((z : ProbabilityMeasure E) : Measure E),
              ∑ j, (w j : ℝ) • (mbar - m j)⟫ := by rw [inner_sum]
        _ = 0 := by rw [hzero, inner_zero_right, mul_zero]
    calc ∑ j, (w j : ℝ) *
            dist (translateWasserstein mbar z) (translateWasserstein (m j) (μ j)) ^ 2
        = ∑ j, ((w j : ℝ) * dist z (μ j) ^ 2 +
            (w j : ℝ) * (2 * ⟪∫ x, x ∂((z : ProbabilityMeasure E) : Measure E), mbar - m j⟫) +
            (w j : ℝ) *
              (2 * ⟪-(∫ y, y ∂((μ j : ProbabilityMeasure E) : Measure E)), mbar - m j⟫ +
                ‖mbar - m j‖ ^ 2)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dist_translateWasserstein_sq, inner_sub_left, inner_neg_left]
          ring
      _ = (∑ j, (w j : ℝ) * dist z (μ j) ^ 2) +
            (∑ j, (w j : ℝ) *
              (2 * ⟪∫ x, x ∂((z : ProbabilityMeasure E) : Measure E), mbar - m j⟫)) + C := by
          simp only [Finset.sum_add_distrib, C]
      _ = (∑ j, (w j : ℝ) * dist z (μ j) ^ 2) + C := by rw [hcross, add_zero]
  rw [isFrechetBarycenter_two_sum_smul_dirac_iff_dist_sq,
    isFrechetBarycenter_two_sum_smul_dirac_iff_dist_sq]
  constructor
  · intro h z
    have hz := h (translateWasserstein mbar z)
    rw [hshift μ_bar, hshift z] at hz
    linarith
  · intro h z
    have hrew : z = translateWasserstein mbar (translateWasserstein (-mbar) z) := by
      rw [translateWasserstein_add, add_neg_cancel, translateWasserstein_zero]
    rw [hrew, hshift μ_bar, hshift (translateWasserstein (-mbar) z)]
    linarith [h (translateWasserstein (-mbar) z)]

/-- **Translation equivariance of quadratic Wasserstein barycenters.** A law `ν` in `P₂(E)` is a
quadratic Fréchet barycenter of `∑ j, w j • δ_{translate (m j) (μ j)}` if and only if
`ν = translate (∑ j, w j • m j) μ_bar` for a quadratic Fréchet barycenter `μ_bar` of
`∑ j, w j • δ_{μ j}`. -/
theorem isFrechetBarycenter_two_translateWasserstein_iff {J : Type*} [Fintype J]
    {w : J → ℝ≥0} (hw : ∑ j, w j = 1) (μ : J → TauCeti.WassersteinSpace 2 E) (m : J → E)
    (ν : TauCeti.WassersteinSpace 2 E) :
    TauCeti.IsFrechetBarycenter 2
        (∑ j, w j • Measure.dirac (translateWasserstein (m j) (μ j))) ν ↔
      ∃ μ_bar : TauCeti.WassersteinSpace 2 E,
        TauCeti.IsFrechetBarycenter 2 (∑ j, w j • Measure.dirac (μ j)) μ_bar ∧
          ν = translateWasserstein (∑ j, (w j : ℝ) • m j) μ_bar := by
  set mbar : E := ∑ j, (w j : ℝ) • m j
  constructor
  · intro h
    refine ⟨translateWasserstein (-mbar) ν, ?_, ?_⟩
    · have hrew : translateWasserstein mbar (translateWasserstein (-mbar) ν) = ν := by
        rw [translateWasserstein_add, add_neg_cancel, translateWasserstein_zero]
      exact (isFrechetBarycenter_two_translateWasserstein_apply_iff hw μ m _).1 (hrew.symm ▸ h)
    · rw [translateWasserstein_add, add_neg_cancel, translateWasserstein_zero]
  · rintro ⟨μ_bar, hμ, rfl⟩
    exact (isFrechetBarycenter_two_translateWasserstein_apply_iff hw μ m μ_bar).2 hμ

end TranslationEquivariance

/-! ### 3. Affine pushforward, normalized and radially symmetric laws, location-scatter families -/

section AffinePushforward

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma lipschitzWith_affine (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    LipschitzWith ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖₊ (fun x ↦ A.toEuclideanLin x + m) := by
  simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using
    ((isometry_add_right m).lipschitzWith.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) A).lipschitzWith)
      |>.weaken (by simp)

private lemma continuous_affine (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x + m) :=
  (lipschitzWith_affine A m).continuous

/-- Affine pushforward `μ ↦ (x ↦ A x + m)_# μ` on `P₂(EuclideanSpace ℝ ι)`. -/
def affinePushforward (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι) :=
  TauCeti.WassersteinSpace.map (fun x ↦ A.toEuclideanLin x + m) (fun _ ↦ measurable_edist_right)
    (continuous_affine A m).measurable (lipschitzWith_affine A m) μ

/-- Definitional equality for `MeasureTheory.affinePushforward`. -/
theorem affinePushforward_def (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    affinePushforward A m μ =
      TauCeti.WassersteinSpace.map (K := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖₊)
        (fun x ↦ A.toEuclideanLin x + m) (fun _ ↦ measurable_edist_right)
        (by
          have hlip : LipschitzWith ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖₊
              (fun x ↦ A.toEuclideanLin x + m) := by
            simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using
              ((isometry_add_right m).lipschitzWith.comp
                (Matrix.toEuclideanCLM (𝕜 := ℝ) A).lipschitzWith).weaken (by simp)
          exact hlip.continuous.measurable)
        (by
          simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using
            ((isometry_add_right m).lipschitzWith.comp
              (Matrix.toEuclideanCLM (𝕜 := ℝ) A).lipschitzWith).weaken (by simp)) μ :=
  (rfl)

/-- The measure underlying `affinePushforward A m μ` is the pushforward along
`x ↦ A.toEuclideanLin x + m`. -/
@[simp]
theorem affinePushforward_toMeasure (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    ((affinePushforward A m μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
        Measure (EuclideanSpace ℝ ι)) =
      ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)).map
        (fun x ↦ A.toEuclideanLin x + m) := by
  rw [affinePushforward, TauCeti.WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map]

/-- The identity affine pushforward `(I, 0)` fixes every law in `P₂(EuclideanSpace ℝ ι)`. -/
@[simp]
theorem affinePushforward_one_zero (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    affinePushforward (1 : Matrix ι ι ℝ) 0 μ = μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simp only [affinePushforward_toMeasure, Matrix.toLpLin_one, LinearMap.id_apply, add_zero,
    Measure.map_id']

/-- Affine pushforward with the identity matrix equals `translateWasserstein`. -/
theorem affinePushforward_one_eq_translateWasserstein (m : EuclideanSpace ℝ ι)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    affinePushforward (1 : Matrix ι ι ℝ) m μ = translateWasserstein m μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simp only [affinePushforward_toMeasure, translateWasserstein_toMeasure, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- Composition law for affine pushforwards on `P₂(EuclideanSpace ℝ ι)`. -/
theorem affinePushforward_comp (A B : Matrix ι ι ℝ) (m n : EuclideanSpace ℝ ι)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    affinePushforward A m (affinePushforward B n μ) =
      affinePushforward (A * B) (A.toEuclideanLin n + m) μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [affinePushforward_toMeasure, affinePushforward_toMeasure, affinePushforward_toMeasure,
    Measure.map_map (continuous_affine A m).measurable (continuous_affine B n).measurable]
  congr 1
  funext x
  simp only [Function.comp_apply, map_add, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, add_assoc]

/-- Operator-norm Lipschitz bound for `affinePushforward A m` in the `2`-Wasserstein metric. -/
theorem dist_affinePushforward_le (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι)
    (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    dist (affinePushforward A m μ) (affinePushforward A m ν) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * dist μ ν := by
  have hlip := TauCeti.WassersteinSpace.lipschitzWith_map (p := 2)
    (continuous_affine A m).measurable (lipschitzWith_affine A m)
  simpa only [affinePushforward, NNReal.coe_mk, coe_nnNorm] using hlip.dist_le_mul μ ν

private lemma dist_affinePushforward_param_le (A A₀ : Matrix ι ι ℝ)
    (m m₀ : EuclideanSpace ℝ ι) (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    dist (affinePushforward A m μ₀) (affinePushforward A₀ m₀ μ₀) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - A₀)‖ *
          (eLpNorm (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
            ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
              Measure (EuclideanSpace ℝ ι))).toReal +
        ‖m - m₀‖ := by
  set ν₀ : Measure (EuclideanSpace ℝ ι) :=
    ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι))
  have hdiag_m : Measurable (fun x : EuclideanSpace ℝ ι ↦ (x, x)) := by fun_prop
  have hdiag : TauCeti.IsCoupling (ν₀.map fun x ↦ (x, x)) ν₀ ν₀ :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag_m]
        simp [Function.comp_def],
     by rw [Measure.snd, Measure.map_map measurable_snd hdiag_m]
        simp [Function.comp_def]⟩
  have hmem : MemLp id 2 ν₀ := memLp_two_id_of_wassersteinSpace μ₀
  have hW : edist (affinePushforward A m μ₀) (affinePushforward A₀ m₀ μ₀) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - A₀)‖ₑ * eLpNorm id 2 ν₀ + ‖m - m₀‖ₑ := by
    rw [TauCeti.WassersteinSpace.edist_def, affinePushforward_toMeasure,
      affinePushforward_toMeasure]
    have hed_cont : Continuous fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        edist (A.toEuclideanLin q.1 + m) (A₀.toEuclideanLin q.2 + m₀) :=
      ((continuous_affine A m).comp continuous_fst).edist
        ((continuous_affine A₀ m₀).comp continuous_snd)
    calc TauCeti.wassersteinEDist 2 (ν₀.map fun x ↦ A.toEuclideanLin x + m)
            (ν₀.map fun x ↦ A₀.toEuclideanLin x + m₀)
        ≤ eLpNorm (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
            edist (A.toEuclideanLin q.1 + m) (A₀.toEuclideanLin q.2 + m₀)) 2
            (ν₀.map fun x ↦ (x, x)) :=
          TauCeti.wassersteinEDist_map_le_eLpNorm hdiag
            (continuous_affine A m).aestronglyMeasurable
            (continuous_affine A₀ m₀).aestronglyMeasurable
      _ = eLpNorm (fun x : EuclideanSpace ℝ ι ↦
            Matrix.toEuclideanCLM (𝕜 := ℝ) (A - A₀) x + (m - m₀)) 2 ν₀ := by
          rw [eLpNorm_map_measure hed_cont.aestronglyMeasurable hdiag_m.aemeasurable]
          refine eLpNorm_congr_eNorm_ae
            (hed_cont.comp (continuous_id.prodMk continuous_id)).aestronglyMeasurable
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) (A - A₀)).continuous.add
              continuous_const).aestronglyMeasurable
            (.of_forall fun x ↦ ?_)
          simp only [Function.comp_apply, eNorm_eq_self, eDist_eq_eNorm_sub, map_sub,
            FunLike.coe_sub, Pi.sub_apply, Matrix.toEuclideanCLM_apply]
          congr 1
          abel
      _ ≤ eLpNorm (fun x : EuclideanSpace ℝ ι ↦
              Matrix.toEuclideanCLM (𝕜 := ℝ) (A - A₀) x) 2 ν₀ +
            eLpNorm (fun _ : EuclideanSpace ℝ ι ↦ m - m₀) 2 ν₀ :=
          eLpNorm_add_le one_le_two
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - A₀)‖ₑ * eLpNorm id 2 ν₀ + ‖m - m₀‖ₑ := by
          gcongr
          · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (A - A₀)).continuous.aestronglyMeasurable
              (.of_forall fun x ↦ ?_) 2
            simpa only [id_eq, eNorm_eq_nnNorm] using
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (A - A₀)).le_opENorm x
          · rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero ν₀)]
            simp
  have hfin : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - A₀)‖ₑ * eLpNorm id 2 ν₀ + ‖m - m₀‖ₑ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top eNorm_ne_top hmem.eLpNorm_ne_top, eNorm_ne_top⟩
  calc dist (affinePushforward A m μ₀) (affinePushforward A₀ m₀ μ₀)
      = (edist (affinePushforward A m μ₀) (affinePushforward A₀ m₀ μ₀)).toReal :=
        dist_edist _ _
    _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - A₀)‖ₑ * eLpNorm id 2 ν₀ + ‖m - m₀‖ₑ).toReal :=
        ENNReal.toReal_mono hfin hW
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - A₀)‖ * (eLpNorm id 2 ν₀).toReal + ‖m - m₀‖ := by
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top eNorm_ne_top hmem.eLpNorm_ne_top) eNorm_ne_top,
          ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]

/-- **Joint continuity of affine pushforwards in `P₂(EuclideanSpace ℝ ι)`.** If `A k → A₀`,
`m k → m₀`, and `μ k → μ₀` in `W₂`, then `affinePushforward (A k) (m k) (μ k)` converges to
`affinePushforward A₀ m₀ μ₀` in `W₂`. -/
theorem tendsto_affinePushforward {α : Type*} {l : Filter α}
    {A : α → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ} (hA : Tendsto A l (𝓝 A₀))
    {m : α → EuclideanSpace ℝ ι} {m₀ : EuclideanSpace ℝ ι} (hm : Tendsto m l (𝓝 m₀))
    {μ : α → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)}
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)} (hμ : Tendsto μ l (𝓝 μ₀)) :
    Tendsto (fun k ↦ affinePushforward (A k) (m k) (μ k)) l (𝓝 (affinePushforward A₀ m₀ μ₀)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  set M : ℝ := (eLpNorm (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
    ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι))).toReal
  have h1 : Tendsto (fun k ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A k)‖ * dist (μ k) μ₀) l (𝓝 0) := by
    have hnorm : Tendsto (fun k ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A k)‖) l
        (𝓝 ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A₀‖) :=
      ((Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℝ)).norm.tendsto A₀).comp hA
    have hdist := tendsto_iff_dist_tendsto_zero.1 hμ
    simpa only [mul_zero] using hnorm.mul hdist
  have h2 : Tendsto (fun k ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A k - A₀)‖ * M) l (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ A k - A₀) l (𝓝 0) := by
      simpa only [sub_self] using hA.sub (tendsto_const_nhds (x := A₀))
    have hnorm : Tendsto (fun k ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A k - A₀)‖) l (𝓝 0) := by
      have hcomp :=
        ((Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℝ)).norm.tendsto 0).comp hsub
      simpa only [Function.comp_def, map_zero, norm_zero] using hcomp
    simpa only [zero_mul] using hnorm.mul_const M
  have h3 : Tendsto (fun k ↦ ‖m k - m₀‖) l (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 hm
  have hsum : Tendsto
      (fun k ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A k)‖ * dist (μ k) μ₀ +
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A k - A₀)‖ * M + ‖m k - m₀‖)) l (𝓝 0) := by
    simpa only [add_zero] using h1.add (h2.add h3)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hsum
  exact (dist_triangle _ (affinePushforward (A k) (m k) μ₀) _).trans
    (add_le_add (dist_affinePushforward_le (A k) (m k) (μ k) μ₀)
      (dist_affinePushforward_param_le (A k) A₀ (m k) m₀ μ₀))

/-- Mean transformation law under an affine pushforward `x ↦ A x + m`. -/
theorem integral_id_map_affine {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    ∫ x, x ∂(μ.map (fun x ↦ A.toEuclideanLin x + m)) = A.toEuclideanLin (∫ x, x ∂μ) + m := by
  have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) μ := hμ.integrable one_le_two
  have hlin : Integrable (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x) μ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).integrable_comp hint
  rw [integral_map (continuous_affine A m).measurable.aemeasurable
      (f := fun x : EuclideanSpace ℝ ι ↦ x) aestronglyMeasurable_id,
    integral_add hlin (integrable_const m), integral_const, probReal_univ, one_smul]
  congr 1
  simpa only [Matrix.toEuclideanCLM_apply] using
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).integral_comp_comm hint

/-- Covariance matrix transformation law under an affine pushforward `x ↦ A x + m`:
`covMatrix ((A x + m)_# μ) = A * covMatrix μ * Aᵀ`. -/
theorem covMatrix_map_affine {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (μ.map (fun x ↦ A.toEuclideanLin x + m)) = A * TauCeti.covMatrix μ * Aᵀ := by
  set L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hmap_eq : μ.map (fun x ↦ A.toEuclideanLin x + m) = (μ.map L).map (m + ·) := by
    rw [Measure.map_map (f := L) (g := fun x ↦ m + x) (by fun_prop) L.continuous.measurable]
    congr 1
    funext x
    simp only [Function.comp_apply, L, Matrix.toEuclideanCLM_apply, add_comm]
  have hmem_map : MemLp id 2 (μ.map (fun x ↦ A.toEuclideanLin x + m)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id
      (continuous_affine A m).measurable.aemeasurable]
    have hL : MemLp (fun x ↦ L x) 2 μ := L.comp_memLp' hμ
    exact hL.add (memLp_const m)
  have hbilin (x y : EuclideanSpace ℝ ι) :
      ⟪x, (TauCeti.covMatrix (μ.map (fun x ↦ A.toEuclideanLin x + m))).toEuclideanLin y⟫ =
        ⟪x, (A * TauCeti.covMatrix μ * Aᵀ).toEuclideanLin y⟫ := by
    rw [← TauCeti.covarianceBilin_eq_covMatrix _ hmem_map, hmap_eq,
      covarianceBilin_map_const_add, covarianceBilin_map hμ L,
      TauCeti.covarianceBilin_eq_covMatrix μ hμ, Matrix.adjoint_toEuclideanCLM]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanCLM_apply] using
      (Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose (𝕜 := ℝ) A (TauCeti.covMatrix μ) x y).symm
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun y ↦ ?_)
  exact ext_inner_left ℝ fun x ↦ hbilin x y

end AffinePushforward

/-! ### Normalized laws, radially symmetric laws, and location-scatter families -/

section NormalizedAndRadial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Borel probability measure on `EuclideanSpace ℝ ι` is normalized if it has finite second
moment, mean `0`, and identity covariance matrix. -/
def IsNormalizedLaw (μ : Measure (EuclideanSpace ℝ ι)) : Prop :=
  IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ (∫ x, x ∂μ = 0) ∧ TauCeti.covMatrix μ = 1

/-- Definitional equality for `MeasureTheory.IsNormalizedLaw`. -/
theorem isNormalizedLaw_def (μ : Measure (EuclideanSpace ℝ ι)) :
    IsNormalizedLaw μ =
      (IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ (∫ x, x ∂μ = 0) ∧ TauCeti.covMatrix μ = 1) :=
  (rfl)

/-- Characterization of `MeasureTheory.IsNormalizedLaw`. -/
@[simp, grind =]
theorem isNormalizedLaw_iff {μ : Measure (EuclideanSpace ℝ ι)} :
    IsNormalizedLaw μ ↔
      IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧ (∫ x, x ∂μ = 0) ∧ TauCeti.covMatrix μ = 1 :=
  Iff.rfl

/-- An affine pushforward `(A x + m)_# μ` of a normalized law has mean `m`. -/
theorem IsNormalizedLaw.integral_id_map_affine {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : IsNormalizedLaw μ) (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    ∫ x, x ∂(μ.map (fun x ↦ A.toEuclideanLin x + m)) = m := by
  have := hμ.1
  rw [MeasureTheory.integral_id_map_affine hμ.2.1 A m, hμ.2.2.1, map_zero, zero_add]

/-- An affine pushforward `(A x + m)_# μ` of a normalized law has covariance matrix `A * Aᵀ`. -/
theorem IsNormalizedLaw.covMatrix_map_affine {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : IsNormalizedLaw μ) (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (μ.map (fun x ↦ A.toEuclideanLin x + m)) = A * Aᵀ := by
  have := hμ.1
  rw [MeasureTheory.covMatrix_map_affine hμ.2.1 A m, hμ.2.2.2, Matrix.mul_one]

/-- An affine pushforward `(A x + m)_# μ` of a normalized law by a symmetric (Hermitian) matrix
`A` has covariance matrix `A * A`. -/
theorem IsNormalizedLaw.covMatrix_map_affine_of_isHermitian {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : IsNormalizedLaw μ) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (m : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (μ.map (fun x ↦ A.toEuclideanLin x + m)) = A * A := by
  rw [hμ.covMatrix_map_affine A m, ← Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]

/-- A measure on `EuclideanSpace ℝ ι` is radially symmetric (orthogonally invariant) if it is
preserved by pushforward along every orthogonal matrix `R ∈ O(ι)`. -/
def IsRadiallySymmetric (μ : Measure (EuclideanSpace ℝ ι)) : Prop :=
  ∀ R ∈ Matrix.orthogonalGroup ι ℝ, μ.map R.toEuclideanLin = μ

/-- Definitional equality for `MeasureTheory.IsRadiallySymmetric`. -/
theorem isRadiallySymmetric_def (μ : Measure (EuclideanSpace ℝ ι)) :
    IsRadiallySymmetric μ =
      (∀ R ∈ Matrix.orthogonalGroup ι ℝ, μ.map R.toEuclideanLin = μ) :=
  (rfl)

/-- Characterization of `MeasureTheory.IsRadiallySymmetric`. -/
@[grind =]
theorem isRadiallySymmetric_iff {μ : Measure (EuclideanSpace ℝ ι)} :
    IsRadiallySymmetric μ ↔ ∀ R ∈ Matrix.orthogonalGroup ι ℝ, μ.map R.toEuclideanLin = μ :=
  Iff.rfl

/-- Orthogonal matrix invariance is equivalent to invariance under all linear isometric equivalences
of `EuclideanSpace ℝ ι`. -/
theorem isRadiallySymmetric_iff_forall_linearIsometryEquiv {μ : Measure (EuclideanSpace ℝ ι)} :
    IsRadiallySymmetric μ ↔ ∀ U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι, μ.map U = μ := by
  constructor
  · intro hμ U
    obtain ⟨R, hRU⟩ := (Matrix.UnitaryGroup.toLinearIsometryEquiv (ι := ι) (𝕜 := ℝ)).surjective U
    have hR : (R : Matrix ι ι ℝ) ∈ Matrix.orthogonalGroup ι ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        ← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.1 R.property
    have hfun : (U : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = (R : Matrix ι ι ℝ).toEuclideanLin :=
      funext fun x ↦ by
        rw [← hRU, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply]
    rw [hfun]
    exact hμ (R : Matrix ι ι ℝ) hR
  · intro hμ R hR
    have hRu : R ∈ Matrix.unitaryGroup ι ℝ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.mem_orthogonalGroup_iff ι ℝ).1 hR
    let U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
      Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R, hRu⟩
    have hfun : (R.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = U :=
      funext fun x ↦ by
        simp [U, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply]
    rw [hfun]
    exact hμ U

/-- The Dirac point mass at `0` is radially symmetric. -/
@[simp]
theorem isRadiallySymmetric_dirac_zero :
    IsRadiallySymmetric (Measure.dirac (0 : EuclideanSpace ℝ ι)) := by
  intro R _
  have hcont : Continuous (R.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) R).continuous
  rw [Measure.map_dirac' hcont.measurable, map_zero]

/-- Every uniform ball measure centered at `0` is radially symmetric. -/
theorem isRadiallySymmetric_uniformBallMeasure_zero (r : ℝ) :
    IsRadiallySymmetric (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ ι) r) := by
  rw [isRadiallySymmetric_iff_forall_linearIsometryEquiv]
  intro U
  simpa only [map_zero] using U.map_uniformBallMeasure (0 : EuclideanSpace ℝ ι) r

/-- The location-scatter family generated by `μ₀ ∈ P₂(EuclideanSpace ℝ ι)`: the set of all
positive-definite affine pushforwards `(A x + m)_# μ₀` with `A.PosDef` and `m ∈ ℝ^ι`. -/
def locationScatterFamily (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    Set (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :=
  {ν | ∃ A : Matrix ι ι ℝ, A.PosDef ∧ ∃ m : EuclideanSpace ℝ ι, ν = affinePushforward A m μ₀}

/-- Definitional equality for `MeasureTheory.locationScatterFamily`. -/
theorem locationScatterFamily_def (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    locationScatterFamily μ₀ =
      {ν | ∃ A : Matrix ι ι ℝ, A.PosDef ∧ ∃ m : EuclideanSpace ℝ ι, ν = affinePushforward A m μ₀} :=
  (rfl)

/-- Membership criterion for `MeasureTheory.locationScatterFamily`. -/
@[simp, grind =]
theorem mem_locationScatterFamily_iff {μ₀ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)} :
    ν ∈ locationScatterFamily μ₀ ↔
      ∃ A : Matrix ι ι ℝ, A.PosDef ∧ ∃ m : EuclideanSpace ℝ ι, ν = affinePushforward A m μ₀ :=
  Iff.rfl

/-- Every base law `μ₀` belongs to its own location-scatter family. -/
theorem self_mem_locationScatterFamily (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    μ₀ ∈ locationScatterFamily μ₀ :=
  ⟨1, Matrix.PosDef.one, 0, (affinePushforward_one_zero μ₀).symm⟩

/-- Every positive-definite affine pushforward of `μ₀` lies in `locationScatterFamily μ₀`. -/
theorem affinePushforward_mem_locationScatterFamily {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (m : EuclideanSpace ℝ ι) (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    affinePushforward A m μ₀ ∈ locationScatterFamily μ₀ :=
  ⟨A, hA, m, rfl⟩

end NormalizedAndRadial

/-! ### Bures matrix square-root fixed-point equation -/

section BuresSqrtFixedPoint

local instance instNonUnitalCFCMatrix {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  infer_instance

private lemma posDef_mul_self {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (A * A).PosDef := by
  classical
  exact Matrix.isStrictlyPositive_iff_posDef.1 <|
    CStarAlgebra.isStrictlyPositive_iff_exists_isStrictlyPositive_and_eq_mul_self.2
      ⟨A, hA.isStrictlyPositive, rfl⟩

private lemma posDef_cfcSqrt {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).PosDef := by
  classical
  exact Matrix.isStrictlyPositive_iff_posDef.1 <|
    (hS.isStrictlyPositive.isUnit_cfcSqrt S).isStrictlyPositive (CFC.sqrt_nonneg S)

/-- **Existence and uniqueness of the Bures matrix square-root fixed point.** For nonnegative
weights `w j` summing to `1` and positive-definite real matrices `A j`, there is a unique
positive-definite matrix `X` solving `X * X = ∑ j, w j • CFC.sqrt (X * (A j * A j) * X)`. -/
theorem existsUnique_posDef_sq_eq_sum_smul_sqrt {ι J : Type*} [Fintype ι] [Fintype J]
    {w : J → ℝ≥0} (hw : ∑ j, w j = 1) {A : J → Matrix ι ι ℝ} (hA : ∀ j, (A j).PosDef) :
    ∃! X : Matrix ι ι ℝ, X.PosDef ∧
      X * X = ∑ j, (w j : ℝ) • CFC.sqrt (X * (A j * A j) * X) := by
  classical
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.trans_ne one_ne_zero)
  let C : J → Matrix ι ι ℝ := fun j ↦ A j * A j
  have hC : ∀ j, (C j).PosDef := fun j ↦ posDef_mul_self (hA j)
  obtain ⟨S, ⟨hS, hSfix⟩, hSuniq⟩ :=
    TauCeti.existsUnique_posDef_eq_sum_smul_sqrt_sqrt_mul_mul_sqrt hw
      (fun j ↦ (hC j).posSemidef) hj₀ (hC j₀)
  refine ⟨CFC.sqrt S, ⟨posDef_cfcSqrt hS, ?_⟩, ?_⟩
  · rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
    exact hSfix
  · rintro Y ⟨hY, hYfix⟩
    have hT_pos : (Y * Y).PosDef := posDef_mul_self hY
    have hsqrt_T : CFC.sqrt (Y * Y) = Y := CFC.sqrt_mul_self Y hY.posSemidef.nonneg
    have hT_eq : Y * Y = S := hSuniq (Y * Y) ⟨hT_pos, by simpa only [hsqrt_T] using hYfix⟩
    rw [← hsqrt_T, hT_eq]

end BuresSqrtFixedPoint

/-! ### Non-vacuity and separation witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- The uniform law on the ball of radius `2` centered at `0` in `ℝ²` is normalized (mean `0` and
identity covariance matrix). -/
theorem isNormalizedLaw_uniformBallMeasure_zero_two :
    IsNormalizedLaw (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
  have hr : (0 : ℝ) ≤ 2 := by norm_num
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hr
  have hmem : MemLp id 2
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
    TauCeti.Probability.memLp_id_uniformBallMeasure 0 2 2
  have hmean : ∫ x, x ∂TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 2 =
      0 := TauCeti.Probability.integral_id_uniformBallMeasure 0 hr
  have hcov : TauCeti.covMatrix
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 2) = 1 := by
    have hbilin := TauCeti.Probability.covarianceBilin_uniformBallMeasure
      (0 : EuclideanSpace ℝ (Fin 2)) hr
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simp [finrank_euclideanSpace]
    rw [hdim] at hbilin
    have hcoeff : (2 : ℝ) ^ 2 / ((2 : ℕ) + 2) = 1 := by norm_num
    rw [hcoeff, one_smul] at hbilin
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_)
    have hxy := congrArg (fun B ↦ B x y) hbilin
    rw [TauCeti.covarianceBilin_eq_covMatrix _ hmem, innerSL_apply_apply] at hxy
    simpa only [Matrix.toLpLin_one, LinearMap.id_apply] using hxy
  exact ⟨hprob, hmem, hmean, hcov⟩

/-- The uniform law on the ball of radius `2` centered at `0` in `ℝ²` is radially symmetric. -/
theorem isRadiallySymmetric_uniformBallMeasure_zero_two :
    IsRadiallySymmetric
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
  isRadiallySymmetric_uniformBallMeasure_zero 2

/-- The Dirac mass at `e₀ = (1, 0) ∈ ℝ²` is not normalized (its mean is nonzero). -/
theorem not_isNormalizedLaw_dirac_single_zero_one :
    ¬ IsNormalizedLaw (Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  intro h
  have hmean : ∫ x, x ∂Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    simp
  have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := hmean.symm.trans h.2.2.1
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp at hcoord

/-- The Dirac mass at `e₀ = (1, 0) ∈ ℝ²` is not radially symmetric (negation moves its support). -/
theorem not_isRadiallySymmetric_dirac_single_zero_one :
    ¬ IsRadiallySymmetric (Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  intro h
  have hneg_mem : (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, Matrix.transpose_one, neg_mul_neg,
      Matrix.one_mul]
  have hmap := h (-1) hneg_mem
  have hcont : Continuous
      ((-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (-1)).continuous
  rw [Measure.map_dirac' hcont.measurable] at hmap
  have heq : (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    dirac_eq_dirac_iff.1 hmap
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp [Matrix.toEuclideanLin] at hcoord
  norm_num at hcoord

/-- Dirac point mass at `x` viewed as an element of `TauCeti.WassersteinSpace p X`. -/
def diracWassersteinLaw {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    [OpensMeasurableSpace X] (p : ℝ≥0∞) (x : X) : TauCeti.WassersteinSpace p X :=
  TauCeti.WassersteinSpace.mk (diracProba x) <|
    TauCeti.hasFiniteMoment_def.2 ⟨x,
      MeasureTheory.MemLp.of_eNorm_bound measurable_edist_right.aestronglyMeasurable
        (C := 0) ENNReal.zero_ne_top <| by
        simpa only [diracProba, ProbabilityMeasure.coe_mk, eNorm_eq_self, nonpos_iff_eq_zero,
          Set.mem_singleton_iff] using
          (ae_dirac_iff (measurable_edist_right (measurableSet_singleton 0))).2 (edist_self x)⟩

/-- Definitional equality for `MeasureTheory.diracWassersteinLaw`. -/
theorem diracWassersteinLaw_def {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    [OpensMeasurableSpace X] (p : ℝ≥0∞) (x : X) :
    diracWassersteinLaw p x =
      TauCeti.WassersteinSpace.mk (diracProba x)
        (TauCeti.hasFiniteMoment_def.2 ⟨x,
          MeasureTheory.MemLp.of_eNorm_bound measurable_edist_right.aestronglyMeasurable
            (C := 0) ENNReal.zero_ne_top <| by
            simpa only [diracProba, ProbabilityMeasure.coe_mk, eNorm_eq_self,
              nonpos_iff_eq_zero, Set.mem_singleton_iff] using
              (ae_dirac_iff (measurable_edist_right (measurableSet_singleton 0))).2
                (edist_self x)⟩) :=
  (rfl)

/-- The measure underlying `diracWassersteinLaw p x` is `Measure.dirac x`. -/
@[simp]
theorem diracWassersteinLaw_toMeasure {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    [OpensMeasurableSpace X] (p : ℝ≥0∞) (x : X) :
    ((diracWassersteinLaw p x : ProbabilityMeasure X) : Measure X) = Measure.dirac x := by
  rw [diracWassersteinLaw_def, TauCeti.WassersteinSpace.coe_mk]
  rfl

/-- The two-point set `{δ_0, δ_{e₀}}` in `P₂(ℝ²)` is not geodesically convex. -/
theorem not_isGeodesicallyConvex_pair_dirac_fin_two :
    ¬ TauCeti.IsGeodesicallyConvexSet
      ({diracWassersteinLaw 2 (0 : EuclideanSpace ℝ (Fin 2)),
        diracWassersteinLaw 2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))} :
        Set (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))) := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set μ₀ := diracWassersteinLaw 2 (0 : EuclideanSpace ℝ (Fin 2))
  set μ₁ := diracWassersteinLaw 2 e₀
  have hπc : TauCeti.IsCoupling (Measure.dirac ((0 : EuclideanSpace ℝ (Fin 2)), e₀))
      ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure (EuclideanSpace ℝ (Fin 2)))
      ((μ₁ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [diracWassersteinLaw_toMeasure, diracWassersteinLaw_toMeasure]
    exact ⟨by rw [Measure.fst, Measure.map_dirac' measurable_fst],
      by rw [Measure.snd, Measure.map_dirac' measurable_snd]⟩
  have hπopt : TauCeti.IsOptimalCoupling
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ edist z.1 z.2 ^ (2 : ℝ))
      (Measure.dirac ((0 : EuclideanSpace ℝ (Fin 2)), e₀))
      ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure (EuclideanSpace ℝ (Fin 2)))
      ((μ₁ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [diracWassersteinLaw_toMeasure] at hπc ⊢
    exact hπc.isOptimalCoupling_dirac_left
  have hopt_lp :
      eLpNorm (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ edist z.1 z.2) 2
          (Measure.dirac ((0 : EuclideanSpace ℝ (Fin 2)), e₀)) =
        TauCeti.wassersteinEDist 2
          ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
            Measure (EuclideanSpace ℝ (Fin 2)))
          ((μ₁ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
            Measure (EuclideanSpace ℝ (Fin 2))) :=
    ((TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top).1 (by simpa only [ENNReal.toReal_ofNat] using hπopt)).2
  obtain ⟨γ, hγ, hγt⟩ :=
    TauCeti.WassersteinSpace.exists_isGeodesicSegment_map_smul_add_smul hπc hopt_lp
  intro hconv
  have hmid := TauCeti.isGeodesicallyConvexSet_def.1 hconv (Or.inl rfl) (Or.inr rfl) hγ (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hmid_eq : ((γ (1 / 2) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
      Measure (EuclideanSpace ℝ (Fin 2))) = Measure.dirac ((1 / 2 : ℝ) • e₀) := by
    rw [hγt (1 / 2) ⟨by norm_num, by norm_num⟩, Measure.map_dirac' (by fun_prop)]
    simp
  rcases hmid with h | h <;>
  · have hm := congrArg (fun ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) ↦
      ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure (EuclideanSpace ℝ (Fin 2)))) h
    rw [hmid_eq, diracWassersteinLaw_toMeasure] at hm
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (dirac_eq_dirac_iff.1 hm)
    simp [e₀] at hc

/-- The two-point set `{δ_0, δ_{e₀}}` in `P₂(ℝ²)` is not closed under quadratic Wasserstein
barycenters. -/
theorem not_isClosedUnderBarycenters_pair_dirac_fin_two :
    ¬ IsClosedUnderBarycenters 2
      ({diracWassersteinLaw 2 (0 : EuclideanSpace ℝ (Fin 2)),
        diracWassersteinLaw 2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))} :
        Set (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))) :=
  fun h ↦ not_isGeodesicallyConvex_pair_dirac_fin_two h.isGeodesicallyConvex

end Witnesses

end MeasureTheory
