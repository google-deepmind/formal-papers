module

public import PaperLib.Geometry.Euclidean.ReachEstimates
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Local Prox-Regularity, Product Decompositions, and Local Projection Bounds

This module develops local prox-regularity (neighborhood membership in the unique-nearest-point
locus $\mathrm{Unp}(S)$), finite $\ell^2$-product and diagonal-duplication decompositions on
`PiLp 2`, linear-isometry invariance, localized normal-cone reach and almost-firm-nonexpansive
quadratic projection bounds in proper real inner product spaces, and concrete positive and negative
witnesses in the `Metric` namespace:

- **Local prox-regularity** (`Metric.IsLocallyProxRegularAt`, `Metric.IsLocallyProxRegularOn`),
  ball characterizations, closed-convex Hilbert-space global prox-regularity, and bridges from
  positive medial or Federer reach.
- **Linear-isometry equivalence invariance** (`Metric.metricProjSet_linearIsometryEquiv_image`,
  `Metric.unpSet_linearIsometryEquiv_image`, `Metric.nearestPointProj_linearIsometryEquiv_image`,
  `Metric.isLocallyProxRegularAt_linearIsometryEquiv_image_iff`).
- **Finite $\ell^2$-product decompositions** (`Metric.piLpSet`, `Metric.metricProjSet_piLpSet`,
  `Metric.unpSet_piLpSet`, `Metric.nearestPointProj_piLpSet`,
  `Metric.isLocallyProxRegularAt_piLpSet_iff`).
- **Diagonal subspace and duplication invariance** (`Metric.diagVec`, `Metric.diagSet`,
  `Metric.piLpAvg`, `Metric.dist_diagVec_sq`, `Metric.metricProjSet_diagSet`,
  `Metric.metricProjSet_diagSet_univ`, `Metric.unpSet_diagSet`,
  `Metric.isLocallyProxRegularAt_diagSet_iff`).
- **Localized reach and quadratic projection bounds**
  (`Metric.mem_metricProjSet_add_of_ball_subset_unpSet`, `Metric.inner_le_of_ball_subset_unpSet`,
  `Metric.norm_nearestPointProj_sub_sq_add_le_of_convex`,
  `Metric.norm_nearestPointProj_sub_sq_add_le_of_ball_subset_unpSet`,
  `Metric.IsLocallyProxRegularAt.exists_ball_norm_nearestPointProj_sub_sq_le`).
- **Spheres and planar witnesses** (`Metric.metricProjSet_sphere_of_ne`, `Metric.unpSet_sphere`,
  `Metric.isLocallyProxRegularOn_sphere`, `Metric.isLocallyProxRegularOn_unitCircle`,
  `Metric.not_isLocallyProxRegularAt_planarCornerSet_zero`).

## Main declarations

- `Metric.IsLocallyProxRegularAt`, `Metric.IsLocallyProxRegularOn`: pointwise and global local
  prox-regularity via $\mathrm{Unp}(S) \in \mathcal{N}(x_0)$.
- `Metric.piLpSet`, `Metric.metricProjSet_piLpSet`, `Metric.unpSet_piLpSet`,
  `Metric.isLocallyProxRegularAt_piLpSet_iff`: coordinatewise splitting of $\Pi$, $\mathrm{Unp}$,
  and local prox-regularity over `PiLp 2`.
- `Metric.diagVec`, `Metric.diagSet`, `Metric.piLpAvg`, `Metric.dist_diagVec_sq`,
  `Metric.metricProjSet_diagSet`, `Metric.unpSet_diagSet`,
  `Metric.isLocallyProxRegularAt_diagSet_iff`: Pythagorean variance--mean splitting and duplication
  invariance along the diagonal in `PiLp 2`.
- `Metric.mem_metricProjSet_add_of_ball_subset_unpSet`, `Metric.inner_le_of_ball_subset_unpSet`:
  localized normal-cone projection and localized normal-cone quadratic inequality on balls inside
  $\mathrm{Unp}(S)$.
- `Metric.norm_nearestPointProj_sub_sq_add_le_of_convex`,
  `Metric.norm_nearestPointProj_sub_sq_add_le_of_ball_subset_unpSet`,
  `Metric.IsLocallyProxRegularAt.exists_ball_norm_nearestPointProj_sub_sq_le`: global convex firm
  nonexpansiveness and local $(1 + \varepsilon)$ quadratic projection inequality.
- `Metric.unpSet_sphere`, `Metric.isLocallyProxRegularOn_unitCircle`,
  `Metric.not_isLocallyProxRegularAt_planarCornerSet_zero`: exact punctured-space
  unique-nearest-point locus of spheres and planar witnesses.

## References

* Nguyen Hieu Thao, Oleg Soloviev, Russell Luke, Michel Verhaegen, *Projection methods for high
  numerical aperture phase retrieval*, arXiv:2107.10062 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Metric

/-! ### Local prox-regularity -/

section LocalProxRegular

variable {X : Type*} [PseudoMetricSpace X]

/-- Pointwise local prox-regularity of $S \subseteq X$ at $x_0$: $x_0 \in S$ and the
unique-nearest-point locus $\mathrm{Unp}(S)$ is a neighborhood of $x_0$. -/
def IsLocallyProxRegularAt (S : Set X) (x₀ : X) : Prop :=
  x₀ ∈ S ∧ unpSet S ∈ 𝓝 x₀

/-- Definitional unfolding of `Metric.IsLocallyProxRegularAt`. -/
lemma isLocallyProxRegularAt_def (S : Set X) (x₀ : X) :
    IsLocallyProxRegularAt S x₀ = (x₀ ∈ S ∧ unpSet S ∈ 𝓝 x₀) := by rfl

lemma isLocallyProxRegularAt_iff {S : Set X} {x₀ : X} :
    IsLocallyProxRegularAt S x₀ ↔ x₀ ∈ S ∧ unpSet S ∈ 𝓝 x₀ :=
  Iff.rfl

/-- If $S$ is locally prox-regular at $x_0$, then $x_0 \in S$. -/
theorem IsLocallyProxRegularAt.mem {S : Set X} {x₀ : X} (h : IsLocallyProxRegularAt S x₀) :
    x₀ ∈ S :=
  h.1

/-- If $S$ is locally prox-regular at $x_0$, then $\mathrm{Unp}(S) \in \mathcal{N}(x_0)$. -/
theorem IsLocallyProxRegularAt.unpSet_mem_nhds {S : Set X} {x₀ : X}
    (h : IsLocallyProxRegularAt S x₀) : unpSet S ∈ 𝓝 x₀ :=
  h.2

/-- Metric-ball extraction from `IsLocallyProxRegularAt`: there exists $R > 0$ with
$B(x_0, R) \subseteq \mathrm{Unp}(S)$. -/
theorem IsLocallyProxRegularAt.exists_ball_subset_unpSet {S : Set X} {x₀ : X}
    (h : IsLocallyProxRegularAt S x₀) : ∃ R > 0, ball x₀ R ⊆ unpSet S :=
  Metric.mem_nhds_iff.mp h.unpSet_mem_nhds

/-- Open-ball characterization of `IsLocallyProxRegularAt`. -/
theorem isLocallyProxRegularAt_iff_exists_ball {S : Set X} {x₀ : X} :
    IsLocallyProxRegularAt S x₀ ↔ x₀ ∈ S ∧ ∃ R > 0, ball x₀ R ⊆ unpSet S := by
  rw [isLocallyProxRegularAt_iff, Metric.mem_nhds_iff]

/-- Global local prox-regularity of $S \subseteq X$: $S$ is locally prox-regular at every
point $x \in S$. -/
def IsLocallyProxRegularOn (S : Set X) : Prop :=
  ∀ x ∈ S, IsLocallyProxRegularAt S x

/-- Definitional unfolding of `Metric.IsLocallyProxRegularOn`. -/
lemma isLocallyProxRegularOn_def (S : Set X) :
    IsLocallyProxRegularOn S = ∀ x ∈ S, IsLocallyProxRegularAt S x := by rfl

lemma isLocallyProxRegularOn_iff {S : Set X} :
    IsLocallyProxRegularOn S ↔ ∀ x ∈ S, IsLocallyProxRegularAt S x :=
  Iff.rfl

lemma isLocallyProxRegularOn_empty : IsLocallyProxRegularOn (∅ : Set X) := by
  simp [isLocallyProxRegularOn_iff]

/-- In a proper pseudometric space, every closed subset $S$ with positive medial reach lower bound
$0 < R \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$ is locally prox-regular on $S$. -/
theorem isLocallyProxRegularOn_of_le_medialReachEdist [ProperSpace X] {S : Set X}
    (hS : IsClosed S) {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ medialReachEdist S) :
    IsLocallyProxRegularOn S := by
  intro x₀ hx₀
  rw [isLocallyProxRegularAt_iff_exists_ball]
  refine ⟨hx₀, R, hR, fun y hy ↦ ?_⟩
  refine (infDist_lt_subset_unpSet_iff ⟨x₀, hx₀⟩ hS R).mpr hreach ?_
  exact (infDist_le_dist_of_mem hx₀).trans_lt (mem_ball.mp hy)

end LocalProxRegular

section ConvexAndLinearIsometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every closed subset $S$ of a proper real inner product space with positive Federer reach lower
bound $0 < R \le \mathrm{reach}_{\mathrm{e}}(S)$ is locally prox-regular on $S$. -/
theorem isLocallyProxRegularOn_of_le_federerReachEdist [ProperSpace V] {S : Set V}
    (hS : IsClosed S) {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ federerReachEdist S) :
    IsLocallyProxRegularOn S :=
  isLocallyProxRegularOn_of_le_medialReachEdist hS hR
    (hreach.trans (federerReachEdist_le_medialReachEdist S))

/-- In a complete real inner product space, every closed convex subset $C$ is locally prox-regular
at each of its points $x_0 \in C$. -/
theorem isLocallyProxRegularAt_of_isClosed_convex [CompleteSpace V] {C : Set V}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x₀ : V} (hx₀ : x₀ ∈ C) :
    IsLocallyProxRegularAt C x₀ := by
  rw [isLocallyProxRegularAt_iff, unpSet_eq_univ_of_isClosed_convex ⟨x₀, hx₀⟩ hC_closed hC_conv]
  exact ⟨hx₀, univ_mem⟩

/-- In a complete real inner product space, every closed convex subset $C$ is locally prox-regular
on $C$. -/
theorem isLocallyProxRegularOn_of_isClosed_convex [CompleteSpace V] {C : Set V}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) : IsLocallyProxRegularOn C :=
  fun _ hx ↦ isLocallyProxRegularAt_of_isClosed_convex hC_closed hC_conv hx

end ConvexAndLinearIsometry

section LinearIsometryEquiv

variable {V W : Type*} [SeminormedAddCommGroup V] [Module ℝ V]
  [SeminormedAddCommGroup W] [Module ℝ W]

/-- Metric projection sets commute with real linear isometry equivalences
$e \colon V \simeq_{\ell i} W$: $\Pi_{e(S)}(y) = e(\Pi_S(e^{-1}(y)))$. -/
theorem metricProjSet_linearIsometryEquiv_image (e : V ≃ₗᵢ[ℝ] W) (S : Set V) (y : W) :
    metricProjSet (e '' S) y = e '' metricProjSet S (e.symm y) := by
  ext q
  simp only [mem_metricProjSet_iff, mem_image]
  constructor
  · rintro ⟨⟨p, hpS, rfl⟩, hmin⟩
    refine ⟨p, ⟨hpS, fun p' hp' ↦ ?_⟩, rfl⟩
    have h := hmin (e p') ⟨p', hp', rfl⟩
    rwa [← e.dist_map (e.symm y) p, e.apply_symm_apply,
      ← e.dist_map (e.symm y) p', e.apply_symm_apply]
  · rintro ⟨p, ⟨hpS, hmin⟩, rfl⟩
    refine ⟨⟨p, hpS, rfl⟩, ?_⟩
    rintro _ ⟨p', hp', rfl⟩
    have h := hmin p' hp'
    rwa [← e.dist_map (e.symm y) p, e.apply_symm_apply,
      ← e.dist_map (e.symm y) p', e.apply_symm_apply] at h

/-- Unique-nearest-point loci commute with real linear isometry equivalences:
$\mathrm{Unp}(e(S)) = e(\mathrm{Unp}(S))$. -/
theorem unpSet_linearIsometryEquiv_image (e : V ≃ₗᵢ[ℝ] W) (S : Set V) :
    unpSet (e '' S) = e '' unpSet S := by
  ext y
  simp only [mem_unpSet_iff, hasUniqueNearestPoint_iff, metricProjSet_linearIsometryEquiv_image,
    mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, huniq⟩
    refine ⟨e.symm y, ⟨p, hp, fun p' hp' ↦ e.injective ?_⟩, e.apply_symm_apply y⟩
    exact huniq (e p') ⟨p', hp', rfl⟩
  · rintro ⟨x, ⟨p, hp, huniq⟩, rfl⟩
    rw [e.symm_apply_apply]
    refine ⟨e p, ⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨p', hp', rfl⟩
    exact congrArg e (huniq p' hp')

/-- On $\mathrm{Unp}(S)$, nearest-point projections commute with real linear isometry equivalences:
$\pi_{e(S)}(e(x)) = e(\pi_S(x))$. -/
theorem nearestPointProj_linearIsometryEquiv_image (e : V ≃ₗᵢ[ℝ] W) {S : Set V} {x : V}
    (hx : x ∈ unpSet S) :
    nearestPointProj (e '' S) (e x) = e (nearestPointProj S x) := by
  have hx' : e x ∈ unpSet (e '' S) := by
    rw [unpSet_linearIsometryEquiv_image]
    exact ⟨x, hx, rfl⟩
  refine (eq_nearestPointProj_of_mem_unpSet hx' ?_).symm
  rw [metricProjSet_linearIsometryEquiv_image, e.symm_apply_apply]
  exact ⟨nearestPointProj S x, nearestPointProj_mem_metricProjSet_of_mem_unpSet hx, rfl⟩

/-- Pointwise local prox-regularity is invariant under real linear isometry equivalences. -/
theorem isLocallyProxRegularAt_linearIsometryEquiv_image_iff (e : V ≃ₗᵢ[ℝ] W) {S : Set V}
    {x₀ : V} :
    IsLocallyProxRegularAt (e '' S) (e x₀) ↔ IsLocallyProxRegularAt S x₀ := by
  rw [isLocallyProxRegularAt_iff, isLocallyProxRegularAt_iff, e.injective.mem_set_image,
    unpSet_linearIsometryEquiv_image]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpre := e.continuous.continuousAt.preimage_mem_nhds h
    rwa [e.injective.preimage_image] at hpre
  · have hpre := e.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [e.symm_apply_apply])
    exact mem_of_superset hpre fun y hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩

/-- Global local prox-regularity is invariant under real linear isometry equivalences. -/
theorem isLocallyProxRegularOn_linearIsometryEquiv_image_iff (e : V ≃ₗᵢ[ℝ] W) {S : Set V} :
    IsLocallyProxRegularOn (e '' S) ↔ IsLocallyProxRegularOn S := by
  simp only [isLocallyProxRegularOn_iff, forall_mem_image,
    isLocallyProxRegularAt_linearIsometryEquiv_image_iff]

end LinearIsometryEquiv

/-! ### Product decompositions on `PiLp 2` -/

section PiLpSetDefs

/-- Coordinatewise product subset $\{x \in \mathrm{PiLp}(2, X) \mid \forall i,\; x_i \in S_i\}$ in
an $\ell^2$-product space. -/
def piLpSet {ι : Type*} {X : ι → Type*} (S : ∀ i : ι, Set (X i)) : Set (PiLp 2 X) :=
  {x | ∀ i, x i ∈ S i}

/-- Definitional unfolding of `Metric.piLpSet`. -/
lemma piLpSet_def {ι : Type*} {X : ι → Type*} (S : ∀ i : ι, Set (X i)) :
    piLpSet S = {x | ∀ i, x i ∈ S i} := by rfl

@[simp, grind =]
lemma mem_piLpSet_iff {ι : Type*} {X : ι → Type*} {S : ∀ i : ι, Set (X i)} {x : PiLp 2 X} :
    x ∈ piLpSet S ↔ ∀ i, x i ∈ S i :=
  Iff.rfl

private lemma piLpSet_mem_nhds_iff {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {A : ∀ i, Set (X i)} {x₀ : PiLp 2 X} :
    piLpSet A ∈ 𝓝 x₀ ↔ ∀ i, A i ∈ 𝓝 (x₀ i) := by
  have heq1 : WithLp.toLp 2 ⁻¹' piLpSet A = Set.univ.pi A := by
    ext f; simp [mem_piLpSet_iff]
  have heq2 : piLpSet A = WithLp.ofLp ⁻¹' Set.univ.pi A := by
    ext y; simp [mem_piLpSet_iff]
  have hpi : Set.univ.pi A ∈ 𝓝 (WithLp.ofLp x₀) ↔ ∀ i, A i ∈ 𝓝 (x₀ i) := by
    simpa only [Set.mem_univ, forall_true_left] using
      set_pi_mem_nhds_iff (Set.finite_univ (α := ι)) (WithLp.ofLp x₀) (s := A)
  rw [← hpi]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpre := (PiLp.continuous_toLp 2 X).continuousAt.preimage_mem_nhds (by simpa using h)
    rwa [heq1] at hpre
  · rw [heq2]
    exact (PiLp.continuous_ofLp 2 X).continuousAt.preimage_mem_nhds h

end PiLpSetDefs

section PiLpProduct

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

private lemma piLp2_dist_sq_eq_sum (f g : PiLp 2 X) :
    dist f g ^ 2 = ∑ i, dist (f i) (g i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero, Real.rpow_one]

/-- Coordinatewise decomposition of the metric projection set onto a finite $\ell^2$-product set:
$\Pi_{\prod_i S_i}(x) = \prod_i \Pi_{S_i}(x_i)$. -/
theorem metricProjSet_piLpSet (S : ∀ i, Set (X i)) (x : PiLp 2 X) :
    metricProjSet (piLpSet S) x = piLpSet fun i ↦ metricProjSet (S i) (x i) := by
  classical
  ext p
  simp only [mem_metricProjSet_iff, mem_piLpSet_iff]
  constructor
  · rintro ⟨hpS, hmin⟩ i
    refine ⟨hpS i, fun qi hqi ↦ ?_⟩
    let q : PiLp 2 X := WithLp.toLp 2 (Function.update (WithLp.ofLp p) i qi)
    have hqS : ∀ j, q j ∈ S j := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [q] using hqi
      · simpa [q, hj] using hpS j
    have hle_sq : dist x p ^ 2 ≤ dist x q ^ 2 := by
      have hle := hmin q hqS
      gcongr
    rw [piLp2_dist_sq_eq_sum, piLp2_dist_sq_eq_sum] at hle_sq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ dist (x j) (q j) ^ 2) (Finset.mem_univ i)] at hle_sq
    have htail : ∑ j ∈ Finset.univ.erase i, dist (x j) (q j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, dist (x j) (p j) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [q, hji]
    rw [htail] at hle_sq
    have hqi_eq : q i = qi := by simp [q]
    rw [hqi_eq] at hle_sq
    have hcoord_sq : dist (x i) (p i) ^ 2 ≤ dist (x i) qi ^ 2 := by linarith
    nlinarith [dist_nonneg (x := x i) (y := p i), dist_nonneg (x := x i) (y := qi)]
  · intro hp
    refine ⟨fun i ↦ (hp i).1, fun q hq ↦ ?_⟩
    have hsum : dist x p ^ 2 ≤ dist x q ^ 2 := by
      rw [piLp2_dist_sq_eq_sum, piLp2_dist_sq_eq_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle := (hp i).2 (q i) (hq i)
      gcongr
    nlinarith [dist_nonneg (x := x) (y := p), dist_nonneg (x := x) (y := q)]

/-- Coordinatewise decomposition of the unique-nearest-point locus of a finite $\ell^2$-product set:
$\mathrm{Unp}(\prod_i S_i) = \prod_i \mathrm{Unp}(S_i)$. -/
theorem unpSet_piLpSet (S : ∀ i, Set (X i)) :
    unpSet (piLpSet S) = piLpSet fun i ↦ unpSet (S i) := by
  classical
  ext x
  simp only [mem_unpSet_iff, hasUniqueNearestPoint_iff, metricProjSet_piLpSet, mem_piLpSet_iff]
  constructor
  · rintro ⟨p, hp, huniq⟩ i
    refine ⟨p i, hp i, fun qi hqi ↦ ?_⟩
    let q : PiLp 2 X := WithLp.toLp 2 (Function.update (WithLp.ofLp p) i qi)
    have hq : ∀ j, q j ∈ metricProjSet (S j) (x j) := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [q] using hqi
      · simpa [q, hj] using hp j
    have heq := congrArg (fun z : PiLp 2 X ↦ z i) (huniq q hq)
    simpa [q] using heq
  · intro hx
    refine ⟨WithLp.toLp 2 (fun i ↦ (hx i).choose), fun i ↦ (hx i).choose_spec.1, fun q hq ↦ ?_⟩
    ext i
    exact (hx i).choose_spec.2 (q i) (hq i)

/-- On $\prod_i \mathrm{Unp}(S_i)$, the nearest-point projection onto $\prod_i S_i$ factors
coordinatewise: $\pi_{\prod_i S_i}(x) = (\pi_{S_i}(x_i))_i$. -/
theorem nearestPointProj_piLpSet {S : ∀ i, Set (X i)} {x : PiLp 2 X}
    (hx : ∀ i, x i ∈ unpSet (S i)) :
    nearestPointProj (piLpSet S) x = WithLp.toLp 2 fun i ↦ nearestPointProj (S i) (x i) := by
  have hx_prod : x ∈ unpSet (piLpSet S) := by
    rw [unpSet_piLpSet, mem_piLpSet_iff]
    exact hx
  refine (eq_nearestPointProj_of_mem_unpSet hx_prod ?_).symm
  rw [metricProjSet_piLpSet, mem_piLpSet_iff]
  exact fun i ↦ nearestPointProj_mem_metricProjSet_of_mem_unpSet (hx i)

/-- Coordinate evaluation of `nearestPointProj` on a finite $\ell^2$-product set at a point with
coordinatewise unique nearest points. -/
theorem nearestPointProj_piLpSet_apply {S : ∀ i, Set (X i)} {x : PiLp 2 X}
    (hx : ∀ i, x i ∈ unpSet (S i)) (i : ι) :
    nearestPointProj (piLpSet S) x i = nearestPointProj (S i) (x i) := by
  rw [nearestPointProj_piLpSet hx]

/-- Pointwise local prox-regularity of a finite $\ell^2$-product set splits coordinatewise:
$\prod_i S_i$ is locally prox-regular at $x_0$ if and only if each $S_i$ is locally prox-regular at
$(x_0)_i$. -/
theorem isLocallyProxRegularAt_piLpSet_iff {S : ∀ i, Set (X i)} {x₀ : PiLp 2 X} :
    IsLocallyProxRegularAt (piLpSet S) x₀ ↔ ∀ i, IsLocallyProxRegularAt (S i) (x₀ i) := by
  rw [isLocallyProxRegularAt_iff, mem_piLpSet_iff, unpSet_piLpSet, piLpSet_mem_nhds_iff,
    ← forall_and]
  rfl

/-- If each factor $S_i$ is locally prox-regular on $S_i$, then $\prod_i S_i$ is locally
prox-regular on $\prod_i S_i$. -/
theorem isLocallyProxRegularOn_piLpSet {S : ∀ i, Set (X i)}
    (h : ∀ i, IsLocallyProxRegularOn (S i)) : IsLocallyProxRegularOn (piLpSet S) := by
  intro x hx
  rw [isLocallyProxRegularAt_piLpSet_iff]
  exact fun i ↦ h i (x i) (mem_piLpSet_iff.mp hx i)

/-- For nonempty factors $S_i$, $\prod_i S_i$ is locally prox-regular on $\prod_i S_i$ if and only
if each $S_i$ is locally prox-regular on $S_i$. -/
theorem isLocallyProxRegularOn_piLpSet_iff {S : ∀ i, Set (X i)} (hne : ∀ i, (S i).Nonempty) :
    IsLocallyProxRegularOn (piLpSet S) ↔ ∀ i, IsLocallyProxRegularOn (S i) := by
  classical
  refine ⟨fun h i xi hxi ↦ ?_, isLocallyProxRegularOn_piLpSet⟩
  let x : PiLp 2 X := WithLp.toLp 2 (Function.update (fun j ↦ (hne j).some) i xi)
  have hxS : x ∈ piLpSet S := by
    rw [mem_piLpSet_iff]
    intro j
    by_cases hj : j = i
    · subst hj; simpa [x] using hxi
    · simpa [x, hj] using (hne j).some_mem
  have hcoord := (isLocallyProxRegularAt_piLpSet_iff.mp (h x hxS)) i
  simpa [x] using hcoord

end PiLpProduct

/-! ### Diagonal subspace and duplication invariance on `PiLp 2` -/

section DiagonalDefs

/-- The constant diagonal vector $(x)_{i \in \iota} \in \mathrm{PiLp}(2, \fun \_ \mapsto V)$. -/
def diagVec (ι : Type*) {V : Type*} (x : V) : PiLp 2 (fun _ : ι ↦ V) :=
  WithLp.toLp 2 (fun _ ↦ x)

/-- Definitional unfolding of `Metric.diagVec`. -/
lemma diagVec_def (ι : Type*) {V : Type*} (x : V) :
    diagVec ι x = WithLp.toLp 2 (fun _ ↦ x) := by rfl

@[simp, grind =]
lemma diagVec_apply (ι : Type*) {V : Type*} (x : V) (i : ι) : diagVec ι x i = x := by rfl

lemma diagVec_injective (ι : Type*) [Nonempty ι] {V : Type*} :
    Function.Injective (diagVec ι (V := V)) := by
  intro x y hxy
  inhabit ι
  exact congrArg (fun w : PiLp 2 (fun _ : ι ↦ V) ↦ w default) hxy

@[simp]
lemma diagVec_inj (ι : Type*) [Nonempty ι] {V : Type*} {x y : V} :
    diagVec ι x = diagVec ι y ↔ x = y :=
  (diagVec_injective ι).eq_iff

/-- The diagonal image $\Delta_\iota(S) = \{\mathrm{diagVec}_\iota(x) \mid x \in S\}$ of $S$ in
$\mathrm{PiLp}(2, \fun \_ \mapsto V)$. -/
def diagSet (ι : Type*) {V : Type*} (S : Set V) : Set (PiLp 2 (fun _ : ι ↦ V)) :=
  diagVec ι '' S

/-- Definitional unfolding of `Metric.diagSet`. -/
lemma diagSet_def (ι : Type*) {V : Type*} (S : Set V) :
    diagSet ι S = diagVec ι '' S := by rfl

@[simp, grind =]
lemma mem_diagSet_iff (ι : Type*) {V : Type*} {S : Set V} {w : PiLp 2 (fun _ : ι ↦ V)} :
    w ∈ diagSet ι S ↔ ∃ x ∈ S, diagVec ι x = w :=
  Iff.rfl

lemma diagVec_mem_diagSet_iff (ι : Type*) [Nonempty ι] {V : Type*} {S : Set V} {x : V} :
    diagVec ι x ∈ diagSet ι S ↔ x ∈ S := by
  simp

private lemma continuous_diagVec {ι : Type*} {V : Type*} [TopologicalSpace V] :
    Continuous (diagVec ι (V := V)) := by
  rw [show diagVec ι (V := V) = fun x ↦ WithLp.toLp 2 (fun _ : ι ↦ x) from funext (diagVec_def ι)]
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ V)).comp (continuous_pi fun _ ↦ continuous_id)

end DiagonalDefs

section DiagonalPythagorean

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Coordinate average $\overline{w} = |\iota|^{-1} \sum_{i \in \iota} w_i$ of a vector
$w \in \mathrm{PiLp}(2, \fun \_ \mapsto V)$. -/
noncomputable def piLpAvg (w : PiLp 2 (fun _ : ι ↦ V)) : V :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, w i

/-- Definitional unfolding of `Metric.piLpAvg`. -/
lemma piLpAvg_def (w : PiLp 2 (fun _ : ι ↦ V)) :
    piLpAvg w = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, w i := by rfl

@[simp]
lemma piLpAvg_zero : piLpAvg (0 : PiLp 2 (fun _ : ι ↦ V)) = 0 := by
  simp [piLpAvg_def]

@[simp, grind =]
lemma piLpAvg_diagVec [Nonempty ι] (x : V) : piLpAvg (diagVec ι x) = x := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [piLpAvg_def]
  simp_rw [diagVec_apply]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hcard]

/-- Additivity of `piLpAvg`. -/
theorem piLpAvg_add (w₁ w₂ : PiLp 2 (fun _ : ι ↦ V)) :
    piLpAvg (w₁ + w₂) = piLpAvg w₁ + piLpAvg w₂ := by
  simp only [piLpAvg_def, PiLp.add_apply, Finset.sum_add_distrib, smul_add]

/-- Real scalar homogeneity of `piLpAvg`. -/
theorem piLpAvg_smul (c : ℝ) (w : PiLp 2 (fun _ : ι ↦ V)) :
    piLpAvg (c • w) = c • piLpAvg w := by
  rw [piLpAvg_def, piLpAvg_def]
  simp_rw [PiLp.smul_apply]
  rw [← Finset.smul_sum, smul_comm]

/-- Continuity of the coordinate average `piLpAvg`. -/
theorem continuous_piLpAvg : Continuous (piLpAvg (ι := ι) (V := V)) := by
  rw [show piLpAvg (ι := ι) (V := V) = fun w ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, w i from
    funext piLpAvg_def]
  refine continuous_const.smul ?_
  classical
  exact Finset.induction_on Finset.univ continuous_const fun i s hi ih ↦ by
    simp_rw [Finset.sum_insert hi]
    exact (PiLp.continuous_apply 2 (fun _ : ι ↦ V) i).add ih

private lemma sum_sub_piLpAvg [Nonempty ι] (w : PiLp 2 (fun _ : ι ↦ V)) :
    ∑ i : ι, (w i - piLpAvg w) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    piLpAvg_def, smul_inv_smul₀ hcard, sub_self]

/-- Master Pythagorean variance--mean splitting for diagonal vectors in `PiLp 2`:
$d(w, \mathrm{diagVec}_\iota(x))^2 = d(w, \mathrm{diagVec}_\iota(\overline{w}))^2 +
|\iota|\,\|\overline{w} - x\|^2$. -/
theorem dist_diagVec_sq [Nonempty ι] (w : PiLp 2 (fun _ : ι ↦ V)) (x : V) :
    dist w (diagVec ι x) ^ 2 =
      dist w (diagVec ι (piLpAvg w)) ^ 2 + (Fintype.card ι : ℝ) * ‖piLpAvg w - x‖ ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2]
  simp only [diagVec_apply, dist_eq_norm]
  have hterm : ∀ i : ι, ‖w i - x‖ ^ 2 =
      ‖w i - piLpAvg w‖ ^ 2 + 2 * ⟪w i - piLpAvg w, piLpAvg w - x⟫ + ‖piLpAvg w - x‖ ^ 2 := by
    intro i
    rw [show w i - x = (w i - piLpAvg w) + (piLpAvg w - x) by abel, norm_add_sq_real]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hcross : ∑ i : ι, 2 * ⟪w i - piLpAvg w, piLpAvg w - x⟫ = 0 := by
    rw [← Finset.mul_sum, ← sum_inner, sum_sub_piLpAvg, inner_zero_left, mul_zero]
  rw [hcross, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Metric projection onto the duplicated diagonal set $\Delta_\iota(S)$ reduces to metric
projection of the coordinate average $\overline{w}$ onto $S$:
$\Pi_{\Delta_\iota(S)}(w) = \mathrm{diagVec}_\iota(\Pi_S(\overline{w}))$. -/
theorem metricProjSet_diagSet [Nonempty ι] (S : Set V) (w : PiLp 2 (fun _ : ι ↦ V)) :
    metricProjSet (diagSet ι S) w = diagVec ι '' metricProjSet S (piLpAvg w) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  ext u
  simp only [mem_metricProjSet_iff, mem_diagSet_iff, mem_image]
  have hdist_iff : ∀ x y : V,
      dist w (diagVec ι x) ≤ dist w (diagVec ι y) ↔ dist (piLpAvg w) x ≤ dist (piLpAvg w) y := by
    intro x y
    constructor
    · intro hle
      have hsq : dist w (diagVec ι x) ^ 2 ≤ dist w (diagVec ι y) ^ 2 := by gcongr
      rw [dist_diagVec_sq w x, dist_diagVec_sq w y] at hsq
      have hnorm_sq : ‖piLpAvg w - x‖ ^ 2 ≤ ‖piLpAvg w - y‖ ^ 2 := by nlinarith
      rw [← dist_eq_norm, ← dist_eq_norm] at hnorm_sq
      nlinarith [dist_nonneg (x := piLpAvg w) (y := x), dist_nonneg (x := piLpAvg w) (y := y)]
    · intro hle
      have hnorm_sq : ‖piLpAvg w - x‖ ^ 2 ≤ ‖piLpAvg w - y‖ ^ 2 := by
        rw [← dist_eq_norm, ← dist_eq_norm]; gcongr
      have hsq : dist w (diagVec ι x) ^ 2 ≤ dist w (diagVec ι y) ^ 2 := by
        rw [dist_diagVec_sq w x, dist_diagVec_sq w y]; nlinarith
      nlinarith [dist_nonneg (x := w) (y := diagVec ι x), dist_nonneg (x := w) (y := diagVec ι y)]
  constructor
  · rintro ⟨⟨x, hxS, rfl⟩, hmin⟩
    exact ⟨x, ⟨hxS, fun y hyS ↦ (hdist_iff x y).mp (hmin (diagVec ι y) ⟨y, hyS, rfl⟩)⟩, rfl⟩
  · rintro ⟨x, ⟨hxS, hmin⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    rintro _ ⟨y, hyS, rfl⟩
    exact (hdist_iff x y).mpr (hmin y hyS)

/-- Orthogonal projection onto the full diagonal subspace $\Delta_\iota(V)$ sends $w$ to the
singleton $\{\mathrm{diagVec}_\iota(\overline{w})\}$. -/
theorem metricProjSet_diagSet_univ [Nonempty ι] (w : PiLp 2 (fun _ : ι ↦ V)) :
    metricProjSet (diagSet ι (Set.univ : Set V)) w = {diagVec ι (piLpAvg w)} := by
  rw [metricProjSet_diagSet, metricProjSet_eq_singleton_of_mem (mem_univ (piLpAvg w)),
    image_singleton]

/-- The unique-nearest-point locus of the duplicated diagonal set $\Delta_\iota(S)$ is the
preimage of $\mathrm{Unp}(S)$ under the coordinate average `piLpAvg`. -/
theorem unpSet_diagSet [Nonempty ι] (S : Set V) :
    unpSet (diagSet ι S) = piLpAvg ⁻¹' unpSet S := by
  ext w
  simp only [mem_unpSet_iff, hasUniqueNearestPoint_iff, metricProjSet_diagSet, mem_preimage,
    mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, huniq⟩
    exact ⟨x, hx, fun y hy ↦ diagVec_injective ι (huniq (diagVec ι y) ⟨y, hy, rfl⟩)⟩
  · rintro ⟨x, hx, huniq⟩
    refine ⟨diagVec ι x, ⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact congrArg (diagVec ι) (huniq y hy)

/-- When $\overline{w} \in \mathrm{Unp}(S)$, $\pi_{\Delta_\iota(S)}(w) =
\mathrm{diagVec}_\iota(\pi_S(\overline{w}))$. -/
theorem nearestPointProj_diagSet [Nonempty ι] {S : Set V} {w : PiLp 2 (fun _ : ι ↦ V)}
    (hw : piLpAvg w ∈ unpSet S) :
    nearestPointProj (diagSet ι S) w = diagVec ι (nearestPointProj S (piLpAvg w)) := by
  have hw' : w ∈ unpSet (diagSet ι S) := by
    rwa [unpSet_diagSet, mem_preimage]
  refine (eq_nearestPointProj_of_mem_unpSet hw' ?_).symm
  rw [metricProjSet_diagSet]
  exact ⟨nearestPointProj S (piLpAvg w), nearestPointProj_mem_metricProjSet_of_mem_unpSet hw, rfl⟩

/-- Duplication invariance of pointwise local prox-regularity: $\Delta_\iota(S)$ is locally
prox-regular at $\mathrm{diagVec}_\iota(x_0)$ if and only if $S$ is locally prox-regular at
$x_0$. -/
theorem isLocallyProxRegularAt_diagSet_iff [Nonempty ι] {S : Set V} {x₀ : V} :
    IsLocallyProxRegularAt (diagSet ι S) (diagVec ι x₀) ↔ IsLocallyProxRegularAt S x₀ := by
  rw [isLocallyProxRegularAt_iff, isLocallyProxRegularAt_iff, diagVec_mem_diagSet_iff,
    unpSet_diagSet]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpre := continuous_diagVec.continuousAt.preimage_mem_nhds h
    have heq : diagVec ι ⁻¹' (piLpAvg ⁻¹' unpSet S) = unpSet S := by
      ext y
      simp
    rwa [heq] at hpre
  · exact continuous_piLpAvg.continuousAt.preimage_mem_nhds (by simpa using h)

/-- Duplication invariance of global local prox-regularity: $\Delta_\iota(S)$ is locally
prox-regular on $\Delta_\iota(S)$ if and only if $S$ is locally prox-regular on $S$. -/
theorem isLocallyProxRegularOn_diagSet_iff [Nonempty ι] {S : Set V} :
    IsLocallyProxRegularOn (diagSet ι S) ↔ IsLocallyProxRegularOn S := by
  rw [isLocallyProxRegularOn_iff, isLocallyProxRegularOn_iff]
  nth_rw 1 [diagSet_def]
  rw [forall_mem_image]
  simp_rw [isLocallyProxRegularAt_diagSet_iff]

end DiagonalPythagorean

/-! ### Localized reach and quadratic projection inequalities -/

section ConvexFirmNonexpansive

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma norm_sub_sq_add_norm_sub_sub_sq_eq (p q y z : V) :
    ‖p - q‖ ^ 2 + ‖(p - y) - (q - z)‖ ^ 2 =
      ‖y - z‖ ^ 2 + 2 * ⟪z - q, p - q⟫ + 2 * ⟪y - p, q - p⟫ := by
  have h1 : ‖(p - y) - (q - z)‖ ^ 2 = ‖(p - q) - (y - z)‖ ^ 2 := by
    congr 2; abel
  have h2 : 2 * ⟪z - q, p - q⟫ + 2 * ⟪y - p, q - p⟫ =
      2 * ‖p - q‖ ^ 2 - 2 * ⟪p - q, y - z⟫ := by
    have hc1 : ⟪z - q, p - q⟫ = ⟪p - q, z - q⟫ := real_inner_comm _ _
    have hc2 : ⟪y - p, q - p⟫ = -⟪p - q, y - p⟫ := by
      rw [show q - p = -(p - q) by abel, inner_neg_right, real_inner_comm]
    rw [hc1, hc2, show 2 * ⟪p - q, z - q⟫ + 2 * -⟪p - q, y - p⟫ =
        2 * (⟪p - q, z - q⟫ - ⟪p - q, y - p⟫) by ring,
      ← inner_sub_right, show (z - q) - (y - p) = (p - q) - (y - z) by abel,
      inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  rw [h1, norm_sub_sq_real (p - q) (y - z)]
  linarith [h2]

/-- Global firm nonexpansiveness of the nearest-point projection onto a closed convex subset $C$
of a complete real inner product space: for all $y, z \in V$, writing $p = \pi_C(y)$ and
$q = \pi_C(z)$, $\|p - q\|^2 + \|(p - y) - (q - z)\|^2 \le \|y - z\|^2$. -/
theorem norm_nearestPointProj_sub_sq_add_le_of_convex [CompleteSpace V] {C : Set V}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (y z : V) :
    ‖nearestPointProj C y - nearestPointProj C z‖ ^ 2 +
        ‖(nearestPointProj C y - y) - (nearestPointProj C z - z)‖ ^ 2 ≤
      ‖y - z‖ ^ 2 := by
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · simp
  have hunp := unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv
  have hp := (mem_metricProjSet_iff_inner_le_zero hC_conv).mp
    (nearestPointProj_mem_metricProjSet_of_mem_unpSet (hunp ▸ mem_univ y))
  have hq := (mem_metricProjSet_iff_inner_le_zero hC_conv).mp
    (nearestPointProj_mem_metricProjSet_of_mem_unpSet (hunp ▸ mem_univ z))
  set p := nearestPointProj C y
  set q := nearestPointProj C z
  rw [norm_sub_sq_add_norm_sub_sub_sq_eq p q y z]
  linarith [hp.2 q hq.1, hq.2 p hp.1]

end ConvexFirmNonexpansive

section LocalizedReachAndProjBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]

omit [ProperSpace V] in
private lemma eq_smul_of_forall_inner_lt_zero_local {a b : V} (hb : b ≠ 0)
    (h : ∀ v : V, ⟪v, b⟫ < 0 → ⟪a, v⟫ ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ a = c • b := by
  have hb2 : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  set c : ℝ := ⟪a, b⟫ / ‖b‖ ^ 2
  set v₀ : V := a - c • b
  have hv₀_orth : ⟪v₀, b⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hb2.ne', sub_self]
  have hav₀ : ⟪a, v₀⟫ = ‖v₀‖ ^ 2 := by
    have ha_eq : a = v₀ + c • b := by simp [v₀]
    nth_rw 1 [ha_eq]
    rw [inner_add_left, real_inner_smul_left, real_inner_comm v₀ b, hv₀_orth, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have hv₀_zero : v₀ = 0 := by
    by_contra hv₀_ne
    have hpos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)
    set δ : ℝ := ‖v₀‖ ^ 2 / (2 * (|⟪a, b⟫| + 1))
    have hδ_pos : 0 < δ := div_pos hpos (by positivity)
    have hlt : ⟪v₀ - δ • b, b⟫ < 0 := by
      rw [inner_sub_left, hv₀_orth, real_inner_smul_left, real_inner_self_eq_norm_sq, zero_sub]
      nlinarith
    have hle := h (v₀ - δ • b) hlt
    rw [inner_sub_right, hav₀, real_inner_smul_right] at hle
    have hab : δ * ⟪a, b⟫ ≤ δ * |⟪a, b⟫| := mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
    have hstrict : δ * |⟪a, b⟫| < ‖v₀‖ ^ 2 := by
      rw [show δ * |⟪a, b⟫| = (‖v₀‖ ^ 2 * |⟪a, b⟫|) / (2 * (|⟪a, b⟫| + 1)) by ring,
        div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg ⟪a, b⟫]
    linarith
  have hc_nonneg : 0 ≤ c := by
    have hneg_lt : ⟪-b, b⟫ < 0 := by rw [inner_neg_left, real_inner_self_eq_norm_sq]; linarith
    have hab_nonneg : 0 ≤ ⟪a, b⟫ := by
      have hneg := h (-b) hneg_lt
      rw [inner_neg_right] at hneg
      linarith
    exact div_nonneg hab_nonneg hb2.le
  exact ⟨c, hc_nonneg, sub_eq_zero.mp hv₀_zero⟩

private lemma inner_nonpos_of_isMaxOn_infDist_sq_local {S : Set V} (hS_ne : S.Nonempty)
    (hS : IsClosed S) {B : Set V} {w v : V} (hw_unp : w ∈ unpSet S)
    (hw_max : IsMaxOn (fun y ↦ infDist y S ^ 2) B w)
    (hray : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, w + t • v ∈ B) :
    ⟪w - nearestPointProj S w, v⟫ ≤ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hray
  have hγ : HasDerivAt (fun t : ℝ ↦ w + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have hf_w : HasFDerivAt (fun y ↦ infDist y S ^ 2)
      ((2 : ℝ) • innerSL ℝ (w - nearestPointProj S w)) (w + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_infDist_sq hS_ne hS hw_unp
  have hf := hf_w.comp_hasDerivAt 0 hγ
  have hnonpos : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (((fun y ↦ infDist y S ^ 2) ∘ fun s : ℝ ↦ w + s • v) (0 + t) -
        ((fun y ↦ infDist y S ^ 2) ∘ fun s : ℝ ↦ w + s • v) 0) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
      (sub_nonpos.mpr (hw_max (hδ t ht)))
  have hle := le_of_tendsto hf.tendsto_slope_zero_right hnonpos
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul] at hle
  linarith

private lemma local_ray_extension_step {S : Set V} (hS : IsClosed S) {r ε : ℝ} {p u : V}
    (hp : p ∈ S) (hu : ‖u‖ = 1) (hε_pos : 0 < ε) (hε_lt_r : ε < r)
    (hB_sub : closedBall (p + r • u) ε ⊆ unpSet S)
    (hproj : p ∈ metricProjSet S (p + r • u)) :
    p ∈ metricProjSet S (p + (r + ε) • u) := by
  have hr_pos : 0 < r := hε_pos.trans hε_lt_r
  have hS_ne : S.Nonempty := ⟨p, hp⟩
  set z : V := p + r • u
  have hz_inf : infDist z S = r := by
    rw [← (mem_metricProjSet_iff_dist_eq_infDist.mp hproj).2, dist_eq_norm,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le, hu, mul_one]
  obtain ⟨w, hwB, hw_max⟩ := (isCompact_closedBall z ε).exists_isMaxOn
    (nonempty_closedBall.mpr hε_pos.le) ((continuous_infDist_pt S).pow 2).continuousOn
  have hw_unp : w ∈ unpSet S := hB_sub hwB
  set q : V := nearestPointProj S w
  have hq_proj : q ∈ metricProjSet S w := nearestPointProj_mem_metricProjSet_of_mem_unpSet hw_unp
  have hwq_norm : ‖w - q‖ = infDist w S := by
    rw [← dist_eq_norm]; exact dist_nearestPointProj_of_mem_unpSet hw_unp
  have hwq_ge : r ≤ ‖w - q‖ := by
    have hsq : infDist z S ^ 2 ≤ infDist w S ^ 2 := hw_max (mem_closedBall_self hε_pos.le)
    rw [hz_inf, ← hwq_norm] at hsq
    nlinarith [norm_nonneg (w - q)]
  have hwz_eq : ‖w - z‖ = ε := by
    refine le_antisymm (by simpa [mem_closedBall, dist_eq_norm] using hwB) ?_
    by_contra! hlt
    have hray : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, w + t • (w - q) ∈ closedBall z ε := by
      refine ⟨(ε - ‖w - z‖) / (‖w - q‖ + 1), div_pos (sub_pos.mpr hlt) (by positivity),
        fun t ht ↦ ?_⟩
      rw [mem_closedBall, dist_eq_norm, show w + t • (w - q) - z = (w - z) + t • (w - q) by abel]
      have h1 : ‖(w - z) + t • (w - q)‖ ≤ ‖w - z‖ + t * ‖w - q‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg ht.1.le] using norm_add_le (w - z) (t • (w - q))
      have h2 := (lt_div_iff₀ (by positivity : 0 < ‖w - q‖ + 1)).mp ht.2
      nlinarith [ht.1]
    have hle0 := inner_nonpos_of_isMaxOn_infDist_sq_local hS_ne hS hw_unp hw_max hray
    rw [real_inner_self_eq_norm_sq] at hle0
    nlinarith
  have hwz_ne : w - z ≠ 0 := by intro h; rw [h, norm_zero] at hwz_eq; linarith
  have hcone : ∀ v : V, ⟪v, w - z⟫ < 0 → ⟪w - q, v⟫ ≤ 0 := fun v hv ↦
    inner_nonpos_of_isMaxOn_infDist_sq_local hS_ne hS hw_unp hw_max
      ⟨(-2 * ⟪v, w - z⟫) / (‖v‖ ^ 2 + 1), div_pos (by linarith) (by positivity), fun t ht ↦ by
        rw [mem_closedBall, dist_eq_norm, show w + t • v - z = (w - z) + t • v by abel]
        have hmul := (lt_div_iff₀ (by positivity : 0 < ‖v‖ ^ 2 + 1)).mp ht.2
        have hsq : ‖(w - z) + t • v‖ ^ 2 ≤ ε ^ 2 := by
          rw [norm_add_sq_real, hwz_eq, real_inner_smul_right, real_inner_comm v (w - z),
            norm_smul, Real.norm_of_nonneg ht.1.le]
          nlinarith [ht.1]
        nlinarith [norm_nonneg ((w - z) + t • v)]⟩
  obtain ⟨c, hc_nonneg, hcol⟩ := eq_smul_of_forall_inner_lt_zero_local hwz_ne hcone
  have hc_gt : 1 < c := by
    have hnorm_wq : ‖w - q‖ = c * ε := by
      rw [hcol, norm_smul, Real.norm_of_nonneg hc_nonneg, hwz_eq]
    nlinarith
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  have hz_combo : z = (1 - (1 - c⁻¹)) • q + (1 - c⁻¹) • w := by
    have h1 : w - z = c⁻¹ • (w - q) := by rw [hcol, inv_smul_smul₀ hc_pos.ne']
    have h2 : z = w - c⁻¹ • (w - q) := by rw [← h1]; abel
    rw [h2, sub_sub_cancel, smul_sub, sub_smul, one_smul]; abel
  have hproj_z : nearestPointProj S z = q := by
    rw [hz_combo]
    exact nearestPointProj_combo_eq hq_proj
      ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hc_gt.le), sub_lt_self 1 (inv_pos.mpr hc_pos)⟩
  have hqp : q = p :=
    hproj_z.symm.trans (eq_nearestPointProj_of_mem_unpSet (hB_sub (mem_closedBall_self hε_pos.le))
      hproj).symm
  have hcm1_pos : 0 < c - 1 := sub_pos.mpr hc_gt
  have hcm1_smul : (c - 1) • (w - z) = r • u := by
    rw [sub_smul, one_smul, ← hcol, hqp]; simp [z]
  have hcm1_eq : c - 1 = r / ε := by
    have hnorm := congrArg (‖·‖) hcm1_smul
    simp only [norm_smul, Real.norm_of_nonneg hcm1_pos.le, Real.norm_of_nonneg hr_pos.le,
      hwz_eq, hu, mul_one] at hnorm
    exact eq_div_of_mul_eq hε_pos.ne' hnorm
  have hwz_vec : w - z = ε • u := by
    have h1 := congrArg ((c - 1)⁻¹ • ·) hcm1_smul
    rw [inv_smul_smul₀ hcm1_pos.ne', smul_smul, hcm1_eq,
      show (r / ε)⁻¹ * r = ε by field_simp [hr_pos.ne', hε_pos.ne']] at h1
    exact h1
  have hw_eq : w = p + (r + ε) • u := by
    calc w = z + (w - z) := by abel
      _ = (p + r • u) + ε • u := by rw [hwz_vec]
      _ = p + (r + ε) • u := by rw [add_smul, add_assoc]
  rwa [hqp, hw_eq] at hq_proj

private lemma mem_metricProjSet_add_smul_of_ball_subset_unpSet {S : Set V} (hS : IsClosed S)
    {ρ r₀ : ℝ} {p u : V} (hp : p ∈ S) (hu : ‖u‖ = 1) (hball : ball p ρ ⊆ unpSet S)
    (hr₀ : r₀ ∈ Ioo 0 ρ) (hproj : p ∈ metricProjSet S (p + r₀ • u))
    {t : ℝ} (ht : t ∈ Ico 0 ρ) :
    p ∈ metricProjSet S (p + t • u) := by
  have hshrink : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ < s₂ →
      p ∈ metricProjSet S (p + s₂ • u) → p ∈ metricProjSet S (p + s₁ • u) := by
    intro s₁ s₂ hs₁ hlt hs₂
    have hs₂_pos : 0 < s₂ := hs₁.trans_lt hlt
    have hcombo : p + s₁ • u = (1 - s₁ / s₂) • p + (s₁ / s₂) • (p + s₂ • u) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hs₂_pos.ne', sub_smul, one_smul]; abel
    rw [hcombo, metricProjSet_combo_eq_singleton hs₂
      ⟨div_nonneg hs₁ hs₂_pos.le, (div_lt_one hs₂_pos).mpr hlt⟩]
    exact mem_singleton p
  set A : Set ℝ := {s ∈ Ioo 0 ρ | p ∈ metricProjSet S (p + s • u)}
  have hA_ne : A.Nonempty := ⟨r₀, hr₀, hproj⟩
  have hA_bdd : BddAbove A := ⟨ρ, fun _ hs ↦ hs.1.2.le⟩
  have hsup_eq : sSup A = ρ := by
    refine le_antisymm (csSup_le hA_ne fun _ hs ↦ hs.1.2.le) ?_
    by_contra! hlt
    have hsup_pos : 0 < sSup A := hr₀.1.trans_le (le_csSup hA_bdd ⟨hr₀, hproj⟩)
    let δ : ℝ := min (sSup A / 3) ((ρ - sSup A) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_le1 : δ ≤ sSup A / 3 := min_le_left _ _
    have hδ_le2 : δ ≤ (ρ - sSup A) / 2 := min_le_right _ _
    let r : ℝ := sSup A - δ / 2
    obtain ⟨s, hsA, hr_lt_s⟩ := exists_lt_of_lt_csSup hA_ne (show r < sSup A by dsimp [r]; linarith)
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hδ_lt_r : δ < r := by dsimp [r]; linarith
    have hrδ_lt : r + δ < ρ := by dsimp [r]; linarith
    have hB_sub : closedBall (p + r • u) δ ⊆ unpSet S := fun w hw ↦ hball <| by
      rw [mem_ball, dist_eq_norm, show w - p = (w - (p + r • u)) + r • u by abel]
      have h1 : ‖(w - (p + r • u)) + r • u‖ ≤ ‖w - (p + r • u)‖ + r := by
        simpa only [norm_smul, Real.norm_of_nonneg hr_pos.le, hu, mul_one] using
          norm_add_le (w - (p + r • u)) (r • u)
      have h2 : ‖w - (p + r • u)‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm] using hw
      linarith
    have hext := local_ray_extension_step hS hp hu hδ_pos hδ_lt_r hB_sub
      (hshrink r s hr_pos.le hr_lt_s hsA.2)
    have hmem : r + δ ∈ A := ⟨⟨by linarith, hrδ_lt⟩, hext⟩
    have hle := le_csSup hA_bdd hmem
    dsimp only [r] at hle; linarith
  obtain ⟨s, hsA, ht_lt_s⟩ := exists_lt_of_lt_csSup hA_ne (hsup_eq.symm ▸ ht.2)
  exact hshrink t s ht.1 ht_lt_s hsA.2

/-- Localized normal-cone projection theorem: if $S \subseteq V$ is closed, $R > 0$, and
$B(x_0, R) \subseteq \mathrm{Unp}(S)$, then for every $p \in S \cap \overline{B}(x_0, R / 4)$ and
$v \in N(S, p)$ with $\|v\| < R / 4$, one has $p \in \Pi_S(p + v)$. -/
theorem mem_metricProjSet_add_of_ball_subset_unpSet {S : Set V} (hS : IsClosed S) {x₀ : V}
    {R : ℝ} (hR : 0 < R) (hball : ball x₀ R ⊆ unpSet S) {p v : V}
    (hp : p ∈ S ∩ closedBall x₀ (R / 4)) (hv : v ∈ federerNormalCone S p) (hlt : ‖v‖ < R / 4) :
    p ∈ metricProjSet S (p + v) := by
  obtain ⟨hpS, hp_cb⟩ := hp
  have hp_dist : dist p x₀ ≤ R / 4 := mem_closedBall.mp hp_cb
  by_cases hv0 : v = 0
  · subst hv0; simpa using self_mem_metricProjSet hpS
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set u : V := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv0
  have hu_cone : u ∈ federerNormalCone S p := by
    rw [federerNormalCone_def] at hv ⊢
    exact smul_mem_polarCone (inv_nonneg.mpr hv_pos.le) hv
  rw [show p + v = p + ‖v‖ • u by simp [u, smul_inv_smul₀ hv_pos.ne']]
  have hball_p : ball p (R / 2) ⊆ unpSet S := fun w hw ↦ hball <| by
    rw [mem_ball] at hw ⊢
    linarith [dist_triangle w p x₀]
  let ε : ℕ → ℝ := fun k ↦ (R / 8) / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ div_pos (by linarith) (by positivity)
  have hε_lt : ∀ k, ε k < R / 8 := fun k ↦
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul (R / 8)
    rw [mul_zero] at h2
    exact h2.congr fun k ↦ by
      simp only [ε, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
      ring
  let y : ℕ → V := fun k ↦ p + ε k • u
  let q : ℕ → V := fun k ↦ nearestPointProj S (y k)
  have hyp_norm : ∀ k, ‖y k - p‖ = ε k := fun k ↦ by
    simp [y, norm_smul, Real.norm_of_nonneg (hε_pos k).le, hu_norm]
  have hy_unp : ∀ k, y k ∈ unpSet S := fun k ↦ hball_p <| by
    rw [mem_ball, dist_eq_norm, hyp_norm k]
    linarith [hε_lt k]
  have hq_proj : ∀ k, q k ∈ metricProjSet S (y k) := fun k ↦
    nearestPointProj_mem_metricProjSet_of_mem_unpSet (hy_unp k)
  by_cases hex : ∃ k, q k = p
  · obtain ⟨k, hk⟩ := hex
    have hp_proj : p ∈ metricProjSet S (p + ε k • u) := by
      have h := hq_proj k; dsimp only [y] at h; rwa [hk] at h
    exact mem_metricProjSet_add_smul_of_ball_subset_unpSet hS hpS hu_norm hball_p
      ⟨hε_pos k, by linarith [hε_lt k]⟩ hp_proj ⟨hv_pos.le, by linarith⟩
  push Not at hex
  have hyq_lt : ∀ k, ‖y k - q k‖ < ε k := fun k ↦ by
    have hle : ‖y k - q k‖ ≤ ε k := hyp_norm k ▸ (mem_metricProjSet_iff_norm.mp (hq_proj k)).2 p hpS
    refine lt_of_le_of_ne hle fun heq ↦ hex k ?_
    have hp_mem : p ∈ metricProjSet S (y k) := mem_metricProjSet_iff_norm.mpr ⟨hpS, fun z hz ↦ by
      rw [hyp_norm k, ← heq]; exact (mem_metricProjSet_iff_norm.mp (hq_proj k)).2 z hz⟩
    exact (eq_nearestPointProj_of_mem_unpSet (hy_unp k) hp_mem).symm
  have hqp_pos : ∀ k, 0 < ‖q k - p‖ := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hex k))
  have hqp_lt : ∀ k, ‖q k - p‖ < 2 * ε k := fun k ↦ by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (q k) (y k) p
    rw [norm_sub_rev (q k) (y k)] at h1; linarith [hyq_lt k, hyp_norm k]
  have hball_q : ∀ k, ball (q k) (R / 2) ⊆ unpSet S := fun k w hw ↦ hball <| by
    rw [mem_ball] at hw ⊢
    have hdist_qp : dist (q k) p < R / 4 := by
      rw [dist_eq_norm]
      linarith [hqp_lt k, hε_lt k]
    linarith [dist_triangle w (q k) p, dist_triangle w p x₀]
  let r : ℕ → ℝ := fun k ↦ ‖q k - p‖ / ε k
  obtain ⟨L, hL_mem, φ, hφ_mono, hr_tend⟩ := isCompact_Icc.tendsto_subseq (x := r) fun k ↦
    ⟨div_nonneg (norm_nonneg _) (hε_pos k).le, (div_le_iff₀ (hε_pos k)).mpr (hqp_lt k).le⟩
  have hq_tend : Tendsto (fun k ↦ q (φ k)) atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hqp_lt (φ k)).le)
      (by simpa only [Function.comp_def, mul_zero] using
        (hε_tend.comp hφ_mono.tendsto_atTop).const_mul 2)
  rcases hL_mem.1.eq_or_lt with hL0 | hL_pos
  · rw [← hL0] at hr_tend
    let d : ℕ → V := fun k ↦ (ε (φ k))⁻¹ • (y (φ k) - q (φ k))
    have hd_tend : Tendsto d atTop (𝓝 u) := by
      have hsub_zero : Tendsto (fun k ↦ (ε (φ k))⁻¹ • (q (φ k) - p)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact hr_tend.congr fun k ↦ by
          dsimp only [Function.comp_def, r]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos (φ k)).le), div_eq_inv_mul]
      have htmp : Tendsto (fun k ↦ u - (ε (φ k))⁻¹ • (q (φ k) - p)) atTop (𝓝 u) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := u)).sub hsub_zero
      refine htmp.congr fun k ↦ ?_
      dsimp only [d, y]
      rw [show p + ε (φ k) • u - q (φ k) = ε (φ k) • u - (q (φ k) - p) by abel,
        smul_sub (ε (φ k))⁻¹ (ε (φ k) • u) (q (φ k) - p),
        inv_smul_smul₀ (hε_pos (φ k)).ne']
    have hd_norm : Tendsto (fun k ↦ ‖d k‖) atTop (𝓝 1) := by simpa only [hu_norm] using hd_tend.norm
    let uSeq : ℕ → V := fun k ↦ ‖d k‖⁻¹ • d k
    have huSeq_tend : Tendsto uSeq atTop (𝓝 u) := by
      simpa only [inv_one, one_smul] using (hd_norm.inv₀ one_ne_zero).smul hd_tend
    have hproj_ev : ∀ᶠ k in atTop, q (φ k) ∈ metricProjSet S (q (φ k) + ‖v‖ • uSeq k) := by
      filter_upwards [hd_norm.eventually (lt_mem_nhds zero_lt_one)] with k hk_pos
      set ρ : ℝ := ‖y (φ k) - q (φ k)‖
      have hρ_eq : ρ = ε (φ k) * ‖d k‖ := by
        simp only [ρ, d, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos (φ k)).le)]
        rw [← mul_assoc, mul_inv_cancel₀ (hε_pos (φ k)).ne', one_mul]
      have hρ_pos : 0 < ρ := by rw [hρ_eq]; exact mul_pos (hε_pos (φ k)) hk_pos
      have hy_eq : y (φ k) = q (φ k) + ρ • uSeq k := by
        have h1 : ρ • uSeq k = y (φ k) - q (φ k) := by
          simp only [uSeq, hρ_eq, smul_smul]
          rw [mul_assoc, mul_inv_cancel₀ hk_pos.ne', mul_one]
          simp only [d, smul_inv_smul₀ (hε_pos (φ k)).ne']
        rw [h1]; abel
      exact mem_metricProjSet_add_smul_of_ball_subset_unpSet hS
        (metricProjSet_subset S _ (hq_proj (φ k))) (norm_smul_inv_norm (norm_pos_iff.mp hk_pos))
        (hball_q (φ k)) ⟨hρ_pos, by linarith [hyq_lt (φ k), hε_lt (φ k)]⟩
        (hy_eq ▸ hq_proj (φ k)) ⟨hv_pos.le, by linarith⟩
    refine mem_metricProjSet_iff_norm.mpr ⟨hpS, fun z hz ↦ le_of_tendsto_of_tendsto
      (by simpa only [add_sub_cancel_left] using (huSeq_tend.const_smul ‖v‖).norm)
      (((hq_tend.add (huSeq_tend.const_smul ‖v‖)).sub tendsto_const_nhds).norm) ?_⟩
    filter_upwards [hproj_ev] with k hk
    simpa only [add_sub_cancel_left] using (mem_metricProjSet_iff_norm.mp hk).2 z hz
  · let wSeq : ℕ → V := fun k ↦ ‖q (φ k) - p‖⁻¹ • (q (φ k) - p)
    obtain ⟨w, _, ψ, hψ_mono, hw_tend⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq (x := wSeq)
      fun k ↦ by rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (sub_ne_zero.mpr (hex _))
    let cSeq : ℕ → ℝ≥0 := fun k ↦ ⟨‖q (φ (ψ k)) - p‖⁻¹, inv_nonneg.mpr (norm_nonneg _)⟩
    have hw_tan : w ∈ tangentConeAt ℝ≥0 S p := mem_tangentConeAt_of_seq atTop
      cSeq (fun k ↦ q (φ (ψ k)) - p)
      (by rw [tendsto_sub_nhds_zero_iff]; exact hq_tend.comp hψ_mono.tendsto_atTop)
      (Eventually.of_forall fun k ↦ by
        simpa only [add_sub_cancel] using metricProjSet_subset S _ (hq_proj (φ (ψ k))))
      (hw_tend.congr fun k ↦ (NNReal.smul_def (cSeq k) (q (φ (ψ k)) - p)).symm)
    have hinner_ge : ∀ k, r (φ (ψ k)) / 2 ≤ ⟪u, wSeq (ψ k)⟫ := fun k ↦ by
      set m := φ (ψ k)
      have hsq_lt : ‖y m - q m‖ ^ 2 < ε m ^ 2 := by
        have hlt_m := hyq_lt m
        nlinarith [norm_nonneg (y m - q m), hε_pos m]
      have hexp : ‖y m - q m‖ ^ 2 = ε m ^ 2 - 2 * ε m * ⟪u, q m - p⟫ + ‖q m - p‖ ^ 2 := by
        rw [show y m - q m = ε m • u - (q m - p) by simp [y]; abel, norm_sub_sq_real,
          norm_smul, Real.norm_of_nonneg (hε_pos m).le, hu_norm, mul_one, real_inner_smul_left]
        ring
      have hdiv : ‖q m - p‖ / (2 * ε m) < ‖q m - p‖⁻¹ * ⟪u, q m - p⟫ := by
        rw [div_lt_iff₀ (by positivity : 0 < 2 * ε m)]
        have h3 : ‖q m - p‖ = ‖q m - p‖⁻¹ * ‖q m - p‖ ^ 2 := by field_simp [(hqp_pos m).ne']
        nlinarith [inv_pos.mpr (hqp_pos m)]
      have hrew : ⟪u, wSeq (ψ k)⟫ = ‖q m - p‖⁻¹ * ⟪u, q m - p⟫ := by
        simp [wSeq, m, real_inner_smul_right]
      rw [hrew]; simpa only [r, div_div, mul_comm (ε m) 2] using hdiv.le
    have hge : L / 2 ≤ ⟪u, w⟫ := le_of_tendsto_of_tendsto
      ((hr_tend.comp hψ_mono.tendsto_atTop).div_const 2)
      ((continuous_const.inner continuous_id).tendsto w |>.comp hw_tend)
      (Eventually.of_forall hinner_ge)
    linarith [mem_federerNormalCone_iff.mp hu_cone w hw_tan]

/-- Localized normal-cone quadratic inequality: if $S \subseteq V$ is closed, $R > 0$, and
$B(x_0, R) \subseteq \mathrm{Unp}(S)$, then for all $p \in S \cap B(x_0, R / 4)$, $q \in S$, and
$v \in N(S, p)$, $2 \langle v, q - p \rangle \le \frac{\|v\|}{R / 4} \|q - p\|^2$. -/
theorem inner_le_of_ball_subset_unpSet {S : Set V} (hS : IsClosed S) {x₀ : V} {R : ℝ}
    (hR : 0 < R) (hball : ball x₀ R ⊆ unpSet S) {p q v : V}
    (hp : p ∈ S ∩ ball x₀ (R / 4)) (hq : q ∈ S) (hv : v ∈ federerNormalCone S p) :
    2 * ⟪v, q - p⟫ ≤ (‖v‖ / (R / 4)) * ‖q - p‖ ^ 2 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hR4 : 0 < R / 4 := by linarith
  have hp_cb : p ∈ S ∩ closedBall x₀ (R / 4) := ⟨hp.1, ball_subset_closedBall hp.2⟩
  have hfor_r : ∀ r ∈ Ioo 0 (R / 4), 2 * ⟪v, q - p⟫ ≤ (‖v‖ / r) * ‖q - p‖ ^ 2 := by
    rintro r ⟨hr_pos, hr_lt⟩
    set w : V := (r / ‖v‖) • v
    have hw_cone : w ∈ federerNormalCone S p := by
      rw [federerNormalCone_def] at hv ⊢
      exact smul_mem_polarCone (div_nonneg hr_pos.le hvn.le) hv
    have hw_norm : ‖w‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hvn.le), div_mul_cancel₀ _ hvn.ne']
    have hp_proj := mem_metricProjSet_add_of_ball_subset_unpSet hS hR hball hp_cb hw_cone
      (hw_norm.trans_lt hr_lt)
    have hinner := (mem_metricProjSet_iff_inner_le_norm_sq.mp hp_proj).2 q hq
    rw [add_sub_cancel_left, real_inner_smul_left] at hinner
    have hmul := mul_le_mul_of_nonneg_left hinner (div_nonneg hvn.le hr_pos.le)
    linarith [show (‖v‖ / r) * (2 * (r / ‖v‖ * ⟪v, q - p⟫)) = 2 * ⟪v, q - p⟫ by
      field_simp [hvn.ne', hr_pos.ne']]
  let rseq : ℕ → ℝ := fun n ↦ (R / 4) * (1 - (((n + 1 : ℕ) : ℝ) + 1)⁻¹)
  have hr_mem : ∀ n : ℕ, rseq n ∈ Ioo 0 (R / 4) := fun n ↦ by
    set m : ℝ := ((n + 1 : ℕ) : ℝ) + 1
    have hm : 1 < m := by simp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨mul_pos hR4 (sub_pos.mpr (inv_lt_one_of_one_lt₀ hm)),
      by rw [show rseq n = (R / 4) * (1 - m⁻¹) from rfl]
         nlinarith [inv_pos.mpr (zero_lt_one.trans hm)]⟩
  have hr_tend : Tendsto rseq atTop (𝓝 (R / 4)) := by
    have ht₂ : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [rseq, sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ht₂).const_mul (R / 4)
  exact ge_of_tendsto ((tendsto_const_nhds.div hr_tend hR4.ne').mul tendsto_const_nhds)
    (Eventually.of_forall fun n ↦ hfor_r (rseq n) (hr_mem n))

/-- Quantitative local quadratic projection inequality on $B(x_0, \delta)$ when $x_0 \in S$,
$B(x_0, R) \subseteq \mathrm{Unp}(S)$, and $0 < \delta < R / 8$: for all $y, z \in B(x_0, \delta)$,
putting $p = \pi_S(y)$ and $q = \pi_S(z)$,
$\|p - q\|^2 + \|(p - y) - (q - z)\|^2 \le \frac{R}{R - 8 \delta} \|y - z\|^2$. -/
theorem norm_nearestPointProj_sub_sq_add_le_of_ball_subset_unpSet {S : Set V} (hS : IsClosed S)
    {x₀ : V} (hx₀ : x₀ ∈ S) {R δ : ℝ} (hR : 0 < R) (hball : ball x₀ R ⊆ unpSet S)
    (hδ_pos : 0 < δ) (hδ_lt : 8 * δ < R) {y z : V} (hy : y ∈ ball x₀ δ) (hz : z ∈ ball x₀ δ) :
    ‖nearestPointProj S y - nearestPointProj S z‖ ^ 2 +
        ‖(nearestPointProj S y - y) - (nearestPointProj S z - z)‖ ^ 2 ≤
      (R / (R - 8 * δ)) * ‖y - z‖ ^ 2 := by
  have hy_unp : y ∈ unpSet S := hball (mem_ball.mpr ((mem_ball.mp hy).trans (by linarith)))
  have hz_unp : z ∈ unpSet S := hball (mem_ball.mpr ((mem_ball.mp hz).trans (by linarith)))
  set p := nearestPointProj S y
  set q := nearestPointProj S z
  have hp_proj : p ∈ metricProjSet S y := nearestPointProj_mem_metricProjSet_of_mem_unpSet hy_unp
  have hq_proj : q ∈ metricProjSet S z := nearestPointProj_mem_metricProjSet_of_mem_unpSet hz_unp
  have hpS : p ∈ S := metricProjSet_subset S y hp_proj
  have hqS : q ∈ S := metricProjSet_subset S z hq_proj
  have hyp_lt : ‖y - p‖ < δ := by
    rw [← dist_eq_norm]
    exact ((mem_metricProjSet_iff.mp hp_proj).2 x₀ hx₀).trans_lt (mem_ball.mp hy)
  have hzq_lt : ‖z - q‖ < δ := by
    rw [← dist_eq_norm]
    exact ((mem_metricProjSet_iff.mp hq_proj).2 x₀ hx₀).trans_lt (mem_ball.mp hz)
  have hyp_dist : dist p y < δ := by rw [dist_comm, dist_eq_norm]; exact hyp_lt
  have hzq_dist : dist q z < δ := by rw [dist_comm, dist_eq_norm]; exact hzq_lt
  have hp_ball : p ∈ S ∩ ball x₀ (R / 4) :=
    ⟨hpS, mem_ball.mpr (by linarith [dist_triangle p y x₀, mem_ball.mp hy])⟩
  have hq_ball : q ∈ S ∩ ball x₀ (R / 4) :=
    ⟨hqS, mem_ball.mpr (by linarith [dist_triangle q z x₀, mem_ball.mp hz])⟩
  have h1 := inner_le_of_ball_subset_unpSet hS hR hball hp_ball hqS
    (sub_mem_federerNormalCone_of_mem_metricProjSet hp_proj)
  have h2 := inner_le_of_ball_subset_unpSet hS hR hball hq_ball hpS
    (sub_mem_federerNormalCone_of_mem_metricProjSet hq_proj)
  rw [norm_sub_rev q p] at h1
  have hb1 : 2 * ⟪y - p, q - p⟫ ≤ ((4 * δ) / R) * ‖p - q‖ ^ 2 := by
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [show (4 * δ) / R = δ / (R / 4) by field_simp [hR.ne']]
    exact div_le_div_of_nonneg_right hyp_lt.le (by linarith)
  have hb2 : 2 * ⟪z - q, p - q⟫ ≤ ((4 * δ) / R) * ‖p - q‖ ^ 2 := by
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [show (4 * δ) / R = δ / (R / 4) by field_simp [hR.ne']]
    exact div_le_div_of_nonneg_right hzq_lt.le (by linarith)
  have hid := norm_sub_sq_add_norm_sub_sub_sq_eq p q y z
  have hcoerc : ((R - 8 * δ) / R) *
      (‖p - q‖ ^ 2 + ‖(p - y) - (q - z)‖ ^ 2) ≤ ‖y - z‖ ^ 2 := by
    have hθ_le : (R - 8 * δ) / R ≤ 1 := (div_le_one hR).mpr (by linarith)
    have hres : ((R - 8 * δ) / R) * ‖(p - y) - (q - z)‖ ^ 2 ≤ ‖(p - y) - (q - z)‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(p - y) - (q - z)‖]
    have halg : 1 - ((4 * δ) / R + (4 * δ) / R) = (R - 8 * δ) / R := by
      field_simp [hR.ne']; ring
    nlinarith [sq_nonneg ‖p - q‖]
  have hRδ_pos : 0 < R - 8 * δ := sub_pos.mpr hδ_lt
  have hmul := mul_le_mul_of_nonneg_left hcoerc (div_nonneg hR.le hRδ_pos.le)
  linarith [show (R / (R - 8 * δ)) * (((R - 8 * δ) / R) *
      (‖p - q‖ ^ 2 + ‖(p - y) - (q - z)‖ ^ 2)) =
    ‖p - q‖ ^ 2 + ‖(p - y) - (q - z)‖ ^ 2 by field_simp [hR.ne', hRδ_pos.ne']]

/-- Local $(1 + \varepsilon)$ quadratic projection inequality at a locally prox-regular point: if
$S \subseteq V$ is closed and locally prox-regular at $x_0$, then for every $\varepsilon > 0$
there exists $\delta > 0$ such that $B(x_0, \delta) \subseteq \mathrm{Unp}(S)$ and for all
$y, z \in B(x_0, \delta)$,
$\|\pi_S(y) - \pi_S(z)\|^2 + \|(\pi_S(y) - y) - (\pi_S(z) - z)\|^2 \le
(1 + \varepsilon)\|y - z\|^2$. -/
theorem IsLocallyProxRegularAt.exists_ball_norm_nearestPointProj_sub_sq_le {S : Set V} {x₀ : V}
    (hreg : IsLocallyProxRegularAt S x₀) (hS : IsClosed S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ball x₀ δ ⊆ unpSet S ∧ ∀ y ∈ ball x₀ δ, ∀ z ∈ ball x₀ δ,
      ‖nearestPointProj S y - nearestPointProj S z‖ ^ 2 +
          ‖(nearestPointProj S y - y) - (nearestPointProj S z - z)‖ ^ 2 ≤
        (1 + ε) * ‖y - z‖ ^ 2 := by
  obtain ⟨R, hR, hball⟩ := hreg.exists_ball_subset_unpSet
  set δ : ℝ := (ε * R) / (8 * (1 + ε))
  have h1ε : 0 < 1 + ε := by linarith
  have hδ_pos : 0 < δ := div_pos (mul_pos hε hR) (by positivity)
  have h8δ_lt : 8 * δ < R := by
    rw [show 8 * δ = (ε * R) / (1 + ε) by dsimp [δ]; field_simp [h1ε.ne'], div_lt_iff₀ h1ε]
    nlinarith
  have hcoeff : R / (R - 8 * δ) = 1 + ε := by
    have hsub : R - 8 * δ = R / (1 + ε) := by
      dsimp only [δ]
      field_simp [h1ε.ne']
      ring
    rw [hsub]
    field_simp [hR.ne', h1ε.ne']
  refine ⟨δ, hδ_pos, (ball_subset_ball (by linarith)).trans hball, fun y hy z hz ↦ ?_⟩
  rw [← hcoeff]
  exact norm_nearestPointProj_sub_sq_add_le_of_ball_subset_unpSet hS hreg.mem hR hball hδ_pos
    h8δ_lt hy hz

end LocalizedReachAndProjBounds

/-! ### Spheres and planar witnesses -/

section SphereProxRegular

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For $r > 0$ and every $x \ne c$ in a real inner product space, the metric projection set onto
$S(c, r)$ at $x$ is the radial singleton $\{c + \frac{r}{\|x - c\|}(x - c)\}$. -/
theorem metricProjSet_sphere_of_ne {c x : V} {r : ℝ} (hr : 0 < r) (hx : x ≠ c) :
    metricProjSet (sphere c r) x = {c + (r / ‖x - c‖) • (x - c)} := by
  have hxc_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  set p : V := c + (r / ‖x - c‖) • (x - c)
  have hp_mem : p ∈ sphere c r := by
    rw [mem_sphere, dist_eq_norm, show p - c = (r / ‖x - c‖) • (x - c) by simp [p], norm_smul,
      Real.norm_of_nonneg (div_nonneg hr.le hxc_pos.le), div_mul_cancel₀ _ hxc_pos.ne']
  have hxp_sq : ‖x - p‖ ^ 2 = (‖x - c‖ - r) ^ 2 := by
    have hxp : x - p = (1 - r / ‖x - c‖) • (x - c) := by
      simp only [p, sub_smul, one_smul]; abel
    rw [hxp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hmul : (1 - r / ‖x - c‖) * ‖x - c‖ = ‖x - c‖ - r := by
      field_simp [hxc_pos.ne']
    nlinarith
  have hdiff : ∀ q ∈ sphere c r,
      ‖x - q‖ ^ 2 - ‖x - p‖ ^ 2 = 2 * (r * ‖x - c‖ - ⟪x - c, q - c⟫) := by
    intro q hq
    have hqc : ‖q - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hq
    rw [show x - q = (x - c) - (q - c) by abel, norm_sub_sq_real, hqc, hxp_sq]
    ring
  have hp_proj : p ∈ metricProjSet (sphere c r) x := by
    rw [mem_metricProjSet_iff_norm]
    refine ⟨hp_mem, fun q hq ↦ ?_⟩
    have hqc : ‖q - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hq
    have hcs : ⟪x - c, q - c⟫ ≤ r * ‖x - c‖ := by
      have hle_cs := real_inner_le_norm (x - c) (q - c)
      rw [hqc] at hle_cs
      nlinarith
    have hsq : ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 := by linarith [hdiff q hq]
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - q)]
  ext q
  simp only [mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hp_proj⟩
  obtain ⟨hqS, hle⟩ := mem_metricProjSet_iff_norm.mp hq
  have hqc : ‖q - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hqS
  have hsq_le : ‖x - q‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
    have := hle p hp_mem; gcongr
  have hcs : ⟪x - c, q - c⟫ ≤ r * ‖x - c‖ := by
    have hle_cs := real_inner_le_norm (x - c) (q - c)
    rw [hqc] at hle_cs
    nlinarith
  have heq_in : ⟪x - c, q - c⟫ = r * ‖x - c‖ := by linarith [hdiff q hqS]
  have hqp_sq : ‖q - p‖ ^ 2 = 0 := by
    have hpc : p - c = (r / ‖x - c‖) • (x - c) := by simp [p]
    rw [show q - p = (q - c) - (p - c) by abel, norm_sub_sq_real, hqc,
      show ‖p - c‖ = r by simpa [mem_sphere, dist_eq_norm] using hp_mem, hpc,
      real_inner_smul_right, show ⟪q - c, x - c⟫ = ⟪x - c, q - c⟫ from real_inner_comm _ _,
      heq_in]
    field_simp [hxc_pos.ne']
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hqp_sq))

/-- For $r > 0$ in any real inner product space, the unique-nearest-point locus of $S(c, r)$ is the
punctured space $\{c\}^\complement$. -/
theorem unpSet_sphere (c : V) {r : ℝ} (hr : 0 < r) :
    unpSet (sphere c r) = ({c} : Set V)ᶜ := by
  ext x
  simp only [mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro hx rfl
    rcases subsingleton_or_nontrivial V with hsub | hnontriv
    · obtain ⟨p, hp, _⟩ := hasUniqueNearestPoint_iff.mp (mem_unpSet_iff.mp hx)
      have hpS : p ∈ sphere x r := metricProjSet_subset (sphere x r) x hp
      rw [mem_sphere, Subsingleton.elim p x, dist_self] at hpS
      linarith
    · obtain ⟨w, hw⟩ := exists_ne (0 : V)
      have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      set u : V := ‖w‖⁻¹ • w
      have hu : ‖u‖ = 1 := norm_smul_inv_norm hw
      set p₁ : V := x + r • u
      set p₂ : V := x - r • u
      have hp₁ : p₁ ∈ metricProjSet (sphere x r) x := mem_metricProjSet_iff.mpr
        ⟨by simp [p₁, norm_smul, hu, abs_of_pos hr], fun q hq ↦ by
          rw [dist_comm x p₁, dist_comm x q, mem_sphere.mp hq]
          simp [p₁, norm_smul, hu, abs_of_pos hr]⟩
      have hp₂ : p₂ ∈ metricProjSet (sphere x r) x := mem_metricProjSet_iff.mpr
        ⟨by simp [p₂, norm_smul, hu, abs_of_pos hr], fun q hq ↦ by
          rw [dist_comm x p₂, dist_comm x q, mem_sphere.mp hq]
          simp [p₂, norm_smul, hu, abs_of_pos hr]⟩
      have heq : p₁ = p₂ :=
        (hasUniqueNearestPoint_iff.mp (mem_unpSet_iff.mp hx)).unique hp₁ hp₂
      have hnorm : ‖p₁ - p₂‖ = 2 * r := by
        rw [show p₁ - p₂ = (2 * r) • u by dsimp [p₁, p₂]; rw [two_mul, add_smul]; abel,
          norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
      rw [heq, sub_self, norm_zero] at hnorm
      linarith
  · intro hx
    rw [mem_unpSet_iff, hasUniqueNearestPoint_iff, metricProjSet_sphere_of_ne hr hx]
    exact ⟨_, rfl, fun _ hy ↦ hy⟩

/-- At every point $p \in S(c, r)$ ($r > 0$), the open ball $B(p, r)$ is contained in
$\mathrm{Unp}(S(c, r))$. -/
theorem ball_subset_unpSet_sphere {c p : V} {r : ℝ} (hr : 0 < r) (hp : p ∈ sphere c r) :
    ball p r ⊆ unpSet (sphere c r) := by
  rw [unpSet_sphere c hr]
  intro y hy
  rw [mem_compl_iff, mem_singleton_iff]
  intro hyc
  subst hyc
  have hlt : dist y p < r := mem_ball.mp hy
  rw [dist_comm, mem_sphere.mp hp] at hlt
  exact lt_irrefl r hlt

/-- Every sphere $S(c, r)$ of positive radius $r > 0$ in a real inner product space is locally
prox-regular at each $p \in S(c, r)$. -/
theorem isLocallyProxRegularAt_sphere {c p : V} {r : ℝ} (hr : 0 < r) (hp : p ∈ sphere c r) :
    IsLocallyProxRegularAt (sphere c r) p :=
  isLocallyProxRegularAt_iff_exists_ball.mpr ⟨hp, r, hr, ball_subset_unpSet_sphere hr hp⟩

/-- Every sphere $S(c, r)$ of positive radius $r > 0$ in a real inner product space is locally
prox-regular on $S(c, r)$. -/
theorem isLocallyProxRegularOn_sphere (c : V) {r : ℝ} (hr : 0 < r) :
    IsLocallyProxRegularOn (sphere c r) :=
  fun _ hp ↦ isLocallyProxRegularAt_sphere hr hp

end SphereProxRegular

section PlanarWitnesses

/-- The planar unit circle $S(0, 1) \subseteq \mathbb{R}^2$ is locally prox-regular on $S(0, 1)$. -/
theorem isLocallyProxRegularOn_unitCircle :
    IsLocallyProxRegularOn (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isLocallyProxRegularOn_sphere 0 zero_lt_one

/-- The planar unit circle $S(0, 1) \subseteq \mathbb{R}^2$ is not convex, witnessing that
`IsLocallyProxRegularOn` strictly extends convexity. -/
theorem not_convex_unitCircle :
    ¬Convex ℝ (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hconv
  set p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hp : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖p‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [p]
    nlinarith [norm_nonneg p]
  have hneg : -p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp hp
  have hmid := hconv hp hneg (a := (2 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    (by norm_num)
  have hzero : (2 : ℝ)⁻¹ • p + (2 : ℝ)⁻¹ • (-p) = 0 := by module
  rw [hzero, mem_sphere_zero_iff_norm, norm_zero] at hmid
  norm_num at hmid

/-- The non-convex planar coordinate-ray corner `planarCornerSet` is not locally prox-regular at
its vertex $0 \in \mathbb{R}^2$. -/
theorem not_isLocallyProxRegularAt_planarCornerSet_zero :
    ¬IsLocallyProxRegularAt planarCornerSet (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro hreg
  obtain ⟨R, hR, hball⟩ := hreg.exists_ball_subset_unpSet
  set t : ℝ := R / 2
  have ht : 0 < t := by dsimp [t]; linarith
  set z : EuclideanSpace ℝ (Fin 2) := !₂[t, t]
  have hz_ball : z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
    rw [mem_ball, dist_zero_right]
    have hsq : ‖z‖ ^ 2 = R ^ 2 / 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [z, t]
      ring
    nlinarith [norm_nonneg z]
  exact notMem_medialAxisCore_of_mem_unpSet (hball hz_ball)
    (vec_mem_medialAxisCore_planarCornerSet ht)

/-- The planar corner `planarCornerSet` is not locally prox-regular on `planarCornerSet`. -/
theorem not_isLocallyProxRegularOn_planarCornerSet :
    ¬IsLocallyProxRegularOn planarCornerSet := fun h ↦
  not_isLocallyProxRegularAt_planarCornerSet_zero (h 0 zero_mem_planarCornerSet)

end PlanarWitnesses

end Metric
