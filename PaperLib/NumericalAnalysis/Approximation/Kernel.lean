module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scattered-Data Mesh Invariants, Reproducing Kernels, and Conditionally Positive Definite Kernels

This module develops the geometric and functional-analytic foundations of multivariate
scattered-data approximation and kernel-based numerical integration:

1. **Scattered-data mesh geometry (`Metric`)**: fill distance, separation radius, and mesh ratio on
   pseudo-metric and metric spaces, monotonicity and least-upper-bound characterizations on
   bounded domains, positivity of the separation radius for finite nontrivial point sets, and
   disjointness of separation balls.
2. **RKHS worst-case quadrature and native-space interpolation (`RKHS`, `Matrix.PosSemidef`)**:
   the continuous linear quadrature error functional, its Riesz representer, the exact quadratic
   worst-case error formula, its specialization to Bochner-integrable Kolmogorov kernel mean
   embeddings, nodal kernel subspaces, native-space error orthogonality, the Pythagorean and
   minimal-norm optimality properties, and pointwise error bounds in terms of the power function.
3. **Strictly conditionally positive definite kernels and Wendland's $\phi_{3,1}$ kernel
   (`Matrix`, `Wendland`)**: strict conditional positive definiteness relative to a function
   subspace, Micchelli's saddle-point unisolvency theorem on unisolvent node configurations,
   Wendland's radial dimension-walk operator, the closed-form polynomial representation of
   $\phi_{3,1}$, and global $C^2(\mathbb{R})$ regularity of $r \mapsto \phi_{3,1}(|r|)$.

## Main declarations

* `Metric.fillDistance`, `Metric.separationRadius`, `Metric.meshRatio`: scattered-data mesh
  parameters of $X$ in $\Omega$.
* `Metric.fillDistance_nonneg`, `Metric.fillDistance_anti_left`, `Metric.fillDistance_le_iff`,
  `Metric.separationRadius_pos`, `Metric.subsingleton_inter_ball_separationRadius`: metric bounds
  and ball separation properties.
* `RKHS.quadratureErrorCLM`, `RKHS.quadratureRepresenter`, `RKHS.norm_quadratureErrorCLM_eq`,
  `RKHS.norm_quadratureErrorCLM_sq`: worst-case RKHS quadrature error and its Riesz representer.
* `Matrix.PosSemidef.rkhs`, `Matrix.PosSemidef.norm_quadratureErrorCLM_kernelMeanEmbedding_sq`:
  canonical RKHS structure on `Matrix.PosSemidef.KolmogorovSpace` and kernel mean embedding
  quadrature identity.
* `RKHS.nodalSubspace`, `RKHS.inner_sub_eq_zero_of_mem_nodalSubspace`,
  `RKHS.norm_sq_eq_add_norm_sub_sq_of_interpolates`, `RKHS.norm_le_of_interpolates`,
  `RKHS.norm_eq_iff_of_interpolates`, `RKHS.powerFunction`,
  `RKHS.abs_sub_apply_le_powerFunction_mul_norm_sub`,
  `RKHS.abs_sub_apply_le_powerFunction_mul_norm`: native-space orthogonality, minimal-norm
  optimality, and power-function bounds.
* `Matrix.IsStrictlyCPD`, `Matrix.isStrictlyCPD_ite_eq`, `Matrix.not_isStrictlyCPD_zero`,
  `Matrix.isStrictlyCPD_ite_sub_two_span_one`, `Matrix.not_isStrictlyCPD_ite_sub_two_bot`,
  `Matrix.existsUnique_cpdSaddlePoint`: strict conditional positive definiteness, positive and
  negative witnesses (including an indefinite conditional witness on $\mathbb{R}$), and Micchelli
  saddle-point unisolvency.
* `Wendland.wendlandTruncPow`, `Wendland.wendlandWalk`, `Wendland.wendlandPhi31`,
  `Wendland.wendlandPhi31_eq`, `Wendland.wendlandPhi31_abs_of_nonneg`,
  `Wendland.contDiff_wendlandPhi31_abs`: Wendland's radial walk and $C^2(\mathbb{R})$ regularity
  of $r \mapsto \phi_{3,1}(|r|)$.
-/

public section

open MeasureTheory Set Function ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace Topology

/-! ### Scattered-data mesh parameters -/

namespace Metric

section PseudoMetricSpace

variable {E : Type*} [PseudoMetricSpace E]

/-- The fill distance $h_{X,\Omega} = \sup_{y \in \Omega} \mathrm{dist}(y, X)$ of a point set
$X \subseteq E$ in a domain $\Omega \subseteq E$. -/
noncomputable def fillDistance (X Ω : Set E) : ℝ :=
  sSup ((fun y ↦ Metric.infDist y X) '' Ω)

/-- Definitional unfolding of `Metric.fillDistance`. -/
theorem fillDistance_def (X Ω : Set E) :
    fillDistance X Ω = sSup ((fun y ↦ Metric.infDist y X) '' Ω) := by
  rfl

/-- The fill distance over an empty domain is $0$. -/
@[simp, grind =]
theorem fillDistance_empty_right (X : Set E) : fillDistance X ∅ = 0 := by
  simp [fillDistance]

/-- The totalized fill distance with respect to an empty node set is $0$. -/
@[simp, grind =]
theorem fillDistance_empty_left (Ω : Set E) : fillDistance ∅ Ω = 0 := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simp
  · simp [fillDistance, hΩ.image_const]

/-- The separation radius $q_X = \frac{1}{2} \inf \{d(x, x') : x, x' \in X,\, x \ne x'\}$ of a
point set $X \subseteq E$. -/
noncomputable def separationRadius (X : Set E) : ℝ :=
  (1 / 2 : ℝ) * sInf ((fun p : X × X ↦ dist p.1.val p.2.val) '' {p : X × X | p.1 ≠ p.2})

/-- Definitional unfolding of `Metric.separationRadius`. -/
theorem separationRadius_def (X : Set E) :
    separationRadius X =
      (1 / 2 : ℝ) * sInf ((fun p : X × X ↦ dist p.1.val p.2.val) '' {p : X × X | p.1 ≠ p.2}) := by
  rfl

/-- The separation radius of a subsingleton subset of a pseudo-metric space is zero. -/
theorem separationRadius_of_subsingleton {X : Set E} (hX : X.Subsingleton) :
    separationRadius X = 0 := by
  have hempty : {p : X × X | p.1 ≠ p.2} = ∅ := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    simp [Subtype.ext_iff, hX hx hy]
  simp [separationRadius, hempty]

/-- The separation radius of the empty set is $0$. -/
@[simp, grind =]
theorem separationRadius_empty : separationRadius (∅ : Set E) = 0 :=
  separationRadius_of_subsingleton subsingleton_empty

/-- The separation radius of a singleton set is $0$. -/
@[simp, grind =]
theorem separationRadius_singleton (x : E) : separationRadius ({x} : Set E) = 0 :=
  separationRadius_of_subsingleton subsingleton_singleton

/-- The separation radius of any subset is nonnegative. -/
theorem separationRadius_nonneg (X : Set E) : 0 ≤ separationRadius X := by
  rw [separationRadius]
  refine mul_nonneg (by norm_num) (Real.sInf_nonneg ?_)
  rintro _ ⟨p, -, rfl⟩
  exact dist_nonneg

/-- The mesh ratio $\rho_{X,\Omega} = h_{X,\Omega} / q_X$ of $X$ in $\Omega$. -/
noncomputable def meshRatio (X Ω : Set E) : ℝ :=
  fillDistance X Ω / separationRadius X

/-- Definitional unfolding of `Metric.meshRatio`. -/
theorem meshRatio_def (X Ω : Set E) :
    meshRatio X Ω = fillDistance X Ω / separationRadius X := by
  rfl

/-- The mesh ratio over an empty domain is $0$. -/
@[simp, grind =]
theorem meshRatio_empty_right (X : Set E) : meshRatio X ∅ = 0 := by
  simp [meshRatio]

private lemma bddAbove_infDist_image (X : Set E) {Ω : Set E} (hb : Bornology.IsBounded Ω) :
    BddAbove ((fun y ↦ Metric.infDist y X) '' Ω) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    simp
  · obtain ⟨R, hR⟩ := hb.subset_closedBall x₀
    refine ⟨R, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hx₀).trans (Metric.mem_closedBall.mp (hR hy))

/-- Every point of a bounded domain $\Omega$ has distance to $X$ at most `fillDistance X Ω`. -/
theorem le_fillDistance_of_mem {X Ω : Set E} (hb : Bornology.IsBounded Ω) {y : E} (hy : y ∈ Ω) :
    Metric.infDist y X ≤ fillDistance X Ω :=
  le_csSup (bddAbove_infDist_image X hb) (Set.mem_image_of_mem _ hy)

/-- The fill distance $h_{X,\Omega}$ is nonnegative. -/
theorem fillDistance_nonneg (X Ω : Set E) : 0 ≤ fillDistance X Ω := by
  rw [fillDistance]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨y, -, rfl⟩
  exact Metric.infDist_nonneg

/-- Enlarging a nonempty node set $X \subseteq Y$ decreases the fill distance on a bounded domain
$\Omega$. -/
theorem fillDistance_anti_left {X Y Ω : Set E} (hX : X.Nonempty) (hXY : X ⊆ Y)
    (hb : Bornology.IsBounded Ω) :
    fillDistance Y Ω ≤ fillDistance X Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simp
  · rw [fillDistance, fillDistance]
    refine csSup_le (hΩ.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (Metric.infDist_le_infDist_of_subset hXY hX).trans
      (le_csSup (bddAbove_infDist_image X hb) (Set.mem_image_of_mem _ hy))

/-- On a nonempty bounded domain $\Omega$, the fill distance is at most $r$ if and only if every
$y \in \Omega$ lies within distance $r$ of $X$. -/
theorem fillDistance_le_iff {X Ω : Set E} {r : ℝ} (hΩ : Ω.Nonempty)
    (hb : Bornology.IsBounded Ω) :
    fillDistance X Ω ≤ r ↔ ∀ y ∈ Ω, Metric.infDist y X ≤ r := by
  rw [fillDistance, csSup_le_iff (bddAbove_infDist_image X hb) (hΩ.image _), Set.forall_mem_image]

/-- Any open ball of radius `separationRadius X` contains at most one point of $X$. -/
theorem subsingleton_inter_ball_separationRadius (X : Set E) (y : E) :
    (X ∩ Metric.ball y (separationRadius X)).Subsingleton := by
  rintro x₁ ⟨hx₁X, hx₁B⟩ x₂ ⟨hx₂X, hx₂B⟩
  by_contra hne
  have hmem : dist x₁ x₂ ∈
      (fun p : X × X ↦ dist p.1.val p.2.val) '' {p : X × X | p.1 ≠ p.2} :=
    ⟨(⟨x₁, hx₁X⟩, ⟨x₂, hx₂X⟩), fun h ↦ hne (congrArg Subtype.val h), rfl⟩
  have hbdd : BddBelow ((fun p : X × X ↦ dist p.1.val p.2.val) '' {p : X × X | p.1 ≠ p.2}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, -, rfl⟩
    exact dist_nonneg
  have hle : 2 * separationRadius X ≤ dist x₁ x₂ := by
    rw [separationRadius, ← mul_assoc]
    norm_num
    exact csInf_le hbdd hmem
  have hlt : dist x₁ x₂ < 2 * separationRadius X := by
    have h1 : dist x₁ y < separationRadius X := Metric.mem_ball.mp hx₁B
    have h2 : dist y x₂ < separationRadius X := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hx₂B
    linarith [dist_triangle x₁ y x₂]
  linarith

end PseudoMetricSpace

section MetricSpace

variable {E : Type*} [MetricSpace E]

/-- For a finite subset $X \subseteq E$ with at least two distinct points in a metric space, the
separation radius is strictly positive. -/
theorem separationRadius_pos {X : Set E} (hfin : X.Finite) (hnt : X.Nontrivial) :
    0 < separationRadius X := by
  have : Finite X := hfin.to_subtype
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnt
  let S : Set ℝ := (fun p : X × X ↦ dist p.1.val p.2.val) '' {p : X × X | p.1 ≠ p.2}
  have hSfin : S.Finite := (Set.toFinite {p : X × X | p.1 ≠ p.2}).image _
  have hSne : S.Nonempty :=
    ⟨dist x₁ x₂, (⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), fun h ↦ hne (congrArg Subtype.val h), rfl⟩
  obtain ⟨⟨⟨a, _⟩, ⟨b, _⟩⟩, hab, heq⟩ := hSfin.isCompact.sInf_mem hSne
  rw [separationRadius]
  refine mul_pos (by norm_num) ?_
  change 0 < sInf S
  rw [← heq]
  exact dist_pos.mpr fun h ↦ hab (Subtype.ext h)

end MetricSpace

end Metric

/-! ### RKHS worst-case quadrature error and native-space interpolation -/

namespace RKHS

section QuadratureDef

variable {Ω : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H Ω ℝ]

/-- The worst-case quadrature error continuous linear functional
$E_Q(f) = \langle f, h_\mu \rangle_{\mathcal{H}} - \sum_{j \in J} w_j f(x_j)$ on a real
reproducing kernel Hilbert space. -/
noncomputable def quadratureErrorCLM {J : Type*} [Fintype J] (hμ : H) (x : J → Ω) (w : J → ℝ) :
    H →L[ℝ] ℝ :=
  innerSL ℝ hμ - ∑ j, w j • RKHS.eval H (x j)

/-- Definitional unfolding of `RKHS.quadratureErrorCLM`. -/
theorem quadratureErrorCLM_def {J : Type*} [Fintype J] (hμ : H) (x : J → Ω) (w : J → ℝ) :
    quadratureErrorCLM hμ x w = innerSL ℝ hμ - ∑ j, w j • RKHS.eval H (x j) := by
  rfl

/-- Evaluation of `RKHS.quadratureErrorCLM` on `f : H`. -/
@[simp, grind =]
theorem quadratureErrorCLM_apply {J : Type*} [Fintype J] (hμ : H) (x : J → Ω) (w : J → ℝ)
    (f : H) :
    quadratureErrorCLM hμ x w f = ⟪f, hμ⟫_ℝ - ∑ j, w j * f (x j) := by
  simp [quadratureErrorCLM, real_inner_comm]

end QuadratureDef

section Complete

variable {Ω : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- The Riesz representer $\xi = h_\mu - \sum_{j \in J} w_j k_{x_j}$ of the quadrature error
functional in a real reproducing kernel Hilbert space. -/
noncomputable def quadratureRepresenter {J : Type*} [Fintype J] (hμ : H) (x : J → Ω)
    (w : J → ℝ) : H :=
  hμ - ∑ j, w j • RKHS.kerFun H (x j) 1

/-- Definitional unfolding of `RKHS.quadratureRepresenter`. -/
theorem quadratureRepresenter_def {J : Type*} [Fintype J] (hμ : H) (x : J → Ω) (w : J → ℝ) :
    quadratureRepresenter hμ x w = hμ - ∑ j, w j • RKHS.kerFun H (x j) 1 := by
  rfl

/-- Pairing any $f \in \mathcal{H}$ with `quadratureRepresenter hμ x w` evaluates the quadrature
error functional `quadratureErrorCLM hμ x w f`. -/
@[simp, grind =]
theorem inner_quadratureRepresenter {J : Type*} [Fintype J] (hμ : H) (x : J → Ω) (w : J → ℝ)
    (f : H) :
    ⟪f, quadratureRepresenter hμ x w⟫_ℝ = quadratureErrorCLM hμ x w f := by
  simp [quadratureRepresenter, inner_sub_right, inner_sum, real_inner_smul_right]

/-- The dual operator norm of `quadratureErrorCLM hμ x w` equals the $\mathcal{H}$-norm of its
Riesz representer. -/
theorem norm_quadratureErrorCLM_eq {J : Type*} [Fintype J] (hμ : H) (x : J → Ω) (w : J → ℝ) :
    ‖quadratureErrorCLM hμ x w‖ = ‖quadratureRepresenter hμ x w‖ := by
  have hdual : quadratureErrorCLM hμ x w =
      InnerProductSpace.toDual ℝ H (quadratureRepresenter hμ x w) := by
    ext f
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, inner_quadratureRepresenter]
  rw [hdual, LinearIsometryEquiv.norm_map]

/-- Exact quadratic expansion of the squared worst-case RKHS quadrature error. -/
theorem norm_quadratureErrorCLM_sq {J : Type*} [Fintype J] (hμ : H) (x : J → Ω) (w : J → ℝ) :
    ‖quadratureErrorCLM hμ x w‖ ^ 2 =
      ‖hμ‖ ^ 2 - 2 * ∑ j, w j * hμ (x j) +
        ∑ j, ∑ l, w j * w l * RKHS.kernel H (x j) (x l) 1 := by
  rw [norm_quadratureErrorCLM_eq, quadratureRepresenter, norm_sub_sq_real]
  have hcross : ⟪hμ, ∑ j, w j • RKHS.kerFun H (x j) 1⟫_ℝ = ∑ j, w j * hμ (x j) := by
    simp [inner_sum, real_inner_smul_right]
  have hgram : ‖∑ j, w j • RKHS.kerFun H (x j) 1‖ ^ 2 =
      ∑ j, ∑ l, w j * w l * RKHS.kernel H (x j) (x l) 1 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (RKHS.kerFun H (x l) 1), ← RKHS.kernel_inner]
    simp [mul_assoc]
  rw [hcross, hgram]

variable (H) in
/-- The nodal kernel subspace $V_X = \mathrm{span}\{k_{x_j} : j \in J\} \subseteq \mathcal{H}$. -/
noncomputable def nodalSubspace {J : Type*} (x : J → Ω) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun j ↦ RKHS.kerFun H (x j) 1)

/-- Definitional unfolding of `RKHS.nodalSubspace`. -/
theorem nodalSubspace_def {J : Type*} (x : J → Ω) :
    nodalSubspace H x = Submodule.span ℝ (Set.range fun j ↦ RKHS.kerFun H (x j) 1) := by
  rfl

/-- Every nodal kernel section `RKHS.kerFun H (x j) 1` belongs to `nodalSubspace H x`. -/
theorem kerFun_mem_nodalSubspace {J : Type*} (x : J → Ω) (j : J) :
    RKHS.kerFun H (x j) 1 ∈ nodalSubspace H x :=
  Submodule.subset_span ⟨j, rfl⟩

/-- Native-space error orthogonality: if $s$ agrees with $f$ at every node $x_j$, then $f - s$ is
orthogonal to the nodal subspace `nodalSubspace H x`. -/
theorem inner_sub_eq_zero_of_mem_nodalSubspace {J : Type*} {x : J → Ω} {f s : H}
    (hinterp : ∀ j, s (x j) = f (x j)) {v : H} (hv : v ∈ nodalSubspace H x) :
    ⟪f - s, v⟫_ℝ = 0 := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j, rfl⟩ := hu
    simp [hinterp j]
  | zero => simp
  | add u w _ _ hu hw => rw [inner_add_right, hu, hw, add_zero]
  | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]

/-- Pythagorean identity for native-space kernel interpolants: if $s \in V_X$ interpolates $f$ at
all nodes $x_j$, then
$\|f\|_{\mathcal{H}}^2 = \|s\|_{\mathcal{H}}^2 + \|f - s\|_{\mathcal{H}}^2$. -/
theorem norm_sq_eq_add_norm_sub_sq_of_interpolates {J : Type*} {x : J → Ω} {f s : H}
    (hs : s ∈ nodalSubspace H x) (hinterp : ∀ j, s (x j) = f (x j)) :
    ‖f‖ ^ 2 = ‖s‖ ^ 2 + ‖f - s‖ ^ 2 := by
  have horth : ⟪s, f - s⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_sub_eq_zero_of_mem_nodalSubspace hinterp hs
  calc
    ‖f‖ ^ 2 = ‖s + (f - s)‖ ^ 2 := by rw [add_sub_cancel]
    _ = ‖s‖ ^ 2 + 2 * ⟪s, f - s⟫_ℝ + ‖f - s‖ ^ 2 := norm_add_sq_real s (f - s)
    _ = ‖s‖ ^ 2 + ‖f - s‖ ^ 2 := by rw [horth]; ring

/-- Minimal-norm optimality of native-space interpolants: $s \in V_X$ has minimal norm among all
functions $g \in \mathcal{H}$ matching $f$ at the nodes $x_j$. -/
theorem norm_le_of_interpolates {J : Type*} {x : J → Ω} {f s g : H}
    (hs : s ∈ nodalSubspace H x) (hinterp : ∀ j, s (x j) = f (x j))
    (hg : ∀ j, g (x j) = f (x j)) :
    ‖s‖ ≤ ‖g‖ := by
  have hpyth := norm_sq_eq_add_norm_sub_sq_of_interpolates hs fun j ↦ (hinterp j).trans (hg j).symm
  exact (sq_le_sq₀ (norm_nonneg s) (norm_nonneg g)).mp (by linarith [sq_nonneg ‖g - s‖])

/-- Equality in the minimal-norm bound holds if and only if $g = s$. -/
theorem norm_eq_iff_of_interpolates {J : Type*} {x : J → Ω} {f s g : H}
    (hs : s ∈ nodalSubspace H x) (hinterp : ∀ j, s (x j) = f (x j))
    (hg : ∀ j, g (x j) = f (x j)) :
    ‖s‖ = ‖g‖ ↔ g = s := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hpyth := norm_sq_eq_add_norm_sub_sq_of_interpolates hs fun j ↦ (hinterp j).trans (hg j).symm
  have hsub : ‖g - s‖ ^ 2 = 0 := by linarith [congrArg (· ^ 2) hnorm]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))

variable (H) in
/-- The native-space power function
$P_X(z) = \inf_{u \in \mathbb{R}^J} \|k_z - \sum_{j \in J} u_j k_{x_j}\|_{\mathcal{H}}$. -/
noncomputable def powerFunction {J : Type*} [Fintype J] (x : J → Ω) (z : Ω) : ℝ :=
  sInf (Set.range fun u : J → ℝ ↦ ‖RKHS.kerFun H z 1 - ∑ j, u j • RKHS.kerFun H (x j) 1‖)

/-- Definitional unfolding of `RKHS.powerFunction`. -/
theorem powerFunction_def {J : Type*} [Fintype J] (x : J → Ω) (z : Ω) :
    powerFunction H x z =
      sInf (Set.range fun u : J → ℝ ↦ ‖RKHS.kerFun H z 1 - ∑ j, u j • RKHS.kerFun H (x j) 1‖) := by
  rfl

/-- The power function is everywhere nonnegative. -/
theorem powerFunction_nonneg {J : Type*} [Fintype J] (x : J → Ω) (z : Ω) :
    0 ≤ powerFunction H x z := by
  rw [powerFunction]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, rfl⟩
  exact norm_nonneg _

/-- The native-space power function vanishes at every interpolation node `x j`. -/
@[simp]
theorem powerFunction_apply_node {J : Type*} [Fintype J] (x : J → Ω) (j : J) :
    powerFunction H x (x j) = 0 := by
  classical
  refine le_antisymm ?_ (powerFunction_nonneg x (x j))
  rw [powerFunction]
  refine csInf_le ⟨0, ?_⟩ ⟨Pi.single j 1, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact norm_nonneg _
  · simp [Pi.single_apply]

/-- Pointwise native-space residual error bound $|f(z) - s(z)| \le P_X(z)\,\|f - s\|_{\mathcal{H}}$
whenever $s$ interpolates $f$ at all nodes $x_j$. -/
theorem abs_sub_apply_le_powerFunction_mul_norm_sub {J : Type*} [Fintype J] {x : J → Ω} {f s : H}
    (hinterp : ∀ j, s (x j) = f (x j)) (z : Ω) :
    |f z - s z| ≤ powerFunction H x z * ‖f - s‖ := by
  by_cases hzero : ‖f - s‖ = 0
  · have hfs : f = s := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    simp [hfs]
  · have hpos : 0 < ‖f - s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    rw [← div_le_iff₀ hpos, powerFunction]
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨u, rfl⟩
    rw [div_le_iff₀ hpos]
    have hrep : f z - s z =
        ⟪f - s, RKHS.kerFun H z 1 - ∑ j, u j • RKHS.kerFun H (x j) 1⟫_ℝ := by
      simp [inner_sub_right, inner_sum, real_inner_smul_right, hinterp]
    calc
      |f z - s z| = |⟪f - s, RKHS.kerFun H z 1 - ∑ j, u j • RKHS.kerFun H (x j) 1⟫_ℝ| := by
        rw [hrep]
      _ ≤ ‖f - s‖ * ‖RKHS.kerFun H z 1 - ∑ j, u j • RKHS.kerFun H (x j) 1‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖RKHS.kerFun H z 1 - ∑ j, u j • RKHS.kerFun H (x j) 1‖ * ‖f - s‖ := mul_comm _ _

/-- Pointwise native-space error bound $|f(z) - s(z)| \le P_X(z)\,\|f\|_{\mathcal{H}}$ for
$s \in V_X$ interpolating $f$ at all nodes $x_j$. -/
theorem abs_sub_apply_le_powerFunction_mul_norm {J : Type*} [Fintype J] {x : J → Ω} {f s : H}
    (hs : s ∈ nodalSubspace H x) (hinterp : ∀ j, s (x j) = f (x j)) (z : Ω) :
    |f z - s z| ≤ powerFunction H x z * ‖f‖ := by
  have hpyth := norm_sq_eq_add_norm_sub_sq_of_interpolates hs hinterp
  have hle : ‖f - s‖ ≤ ‖f‖ :=
    (sq_le_sq₀ (norm_nonneg (f - s)) (norm_nonneg f)).mp (by linarith [sq_nonneg ‖s‖])
  exact (abs_sub_apply_le_powerFunction_mul_norm_sub hinterp z).trans
    (mul_le_mul_of_nonneg_left hle (powerFunction_nonneg x z))

end Complete

end RKHS

namespace Matrix.PosSemidef

/-- The canonical real reproducing kernel Hilbert space structure on the Kolmogorov space
`hk.KolmogorovSpace` of a positive-semidefinite scalar kernel `K : Ω → Ω → ℝ`, with point
evaluation `f ↦ (x ↦ ⟪hk.kolmogorovFeature x, f⟫_ℝ)`. -/
@[expose, instance_reducible]
noncomputable def rkhs {Ω : Type*} {K : Ω → Ω → ℝ} (hk : Matrix.PosSemidef K) :
    RKHS ℝ hk.KolmogorovSpace Ω ℝ :=
  letI : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  inferInstance

/-- Definitional formula for the continuous evaluation map `RKHS.coeCLM` of `hk.rkhs`. -/
theorem rkhs_coeCLM_def {Ω : Type*} {K : Ω → Ω → ℝ} (hk : Matrix.PosSemidef K) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    RKHS.coeCLM ℝ (H := hk.KolmogorovSpace) =
      ContinuousLinearMap.pi fun x ↦ innerSL ℝ (hk.kolmogorovFeature x) := by
  intro
  ext f x
  exact (hk.inner_kolmogorovFeature_left x f).symm

/-- Point evaluation in the Kolmogorov RKHS `hk.rkhs` is given by inner product with
`hk.kolmogorovFeature x`. -/
theorem rkhs_apply {Ω : Type*} {K : Ω → Ω → ℝ} (hk : Matrix.PosSemidef K)
    (f : hk.KolmogorovSpace) (x : Ω) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    f x = ⟪hk.kolmogorovFeature x, f⟫_ℝ :=
  (hk.inner_kolmogorovFeature_left x f).symm

/-- The reproducing kernel section `RKHS.kerFun hk.KolmogorovSpace x 1` coincides with
`hk.kolmogorovFeature x`. -/
@[simp]
theorem rkhs_kerFun_one {Ω : Type*} {K : Ω → Ω → ℝ} (hk : Matrix.PosSemidef K) (x : Ω) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    RKHS.kerFun hk.KolmogorovSpace x 1 = hk.kolmogorovFeature x := by
  intro
  refine ext_inner_right ℝ fun f ↦ ?_
  simp

/-- The scalar reproducing kernel of `hk.rkhs` recovers the original kernel `K`. -/
@[simp]
theorem rkhs_kernel_one {Ω : Type*} {K : Ω → Ω → ℝ} (hk : Matrix.PosSemidef K) (x y : Ω) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    RKHS.kernel hk.KolmogorovSpace x y 1 = K x y := by
  intro
  rw [← RKHS.kerFun_apply, rkhs_kerFun_one, rkhs_apply, hk.inner_kolmogorovFeature]

/-- Squared worst-case quadrature error for a Bochner-integrable Kolmogorov kernel mean embedding
$h_\mu = \int_\Omega \Phi_x\,d\mu(x)$. -/
theorem norm_quadratureErrorCLM_kernelMeanEmbedding_sq {Ω : Type*} [MeasurableSpace Ω]
    {K : Ω → Ω → ℝ} (hk : Matrix.PosSemidef K) {μ : Measure Ω}
    (hInt : Integrable hk.kolmogorovFeature μ) {J : Type*} [Fintype J] (x : J → Ω) (w : J → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    ‖RKHS.quadratureErrorCLM (hk.kernelMeanEmbedding μ) x w‖ ^ 2 =
      (∫ y, ∫ z, K z y ∂μ ∂μ) - 2 * ∑ j, w j * (∫ y, K (x j) y ∂μ) +
        ∑ j, ∑ l, w j * w l * K (x j) (x l) := by
  intro
  rw [RKHS.norm_quadratureErrorCLM_sq, ← real_inner_self_eq_norm_sq,
    hk.inner_kernelMeanEmbedding hInt hInt]
  simp only [hk.rkhs_apply, hk.inner_kolmogorovFeature_kernelMeanEmbedding hInt,
    hk.rkhs_kernel_one]

end Matrix.PosSemidef

/-! ### Strictly conditionally positive definite kernels and Micchelli unisolvency -/

namespace Matrix

/-- A symmetric kernel $\Phi : \Omega \times \Omega \to \mathbb{R}$ is strictly conditionally
positive definite with respect to a linear subspace $\mathcal{P} \subseteq \mathbb{R}^\Omega$ if
for every $N \ge 1$, every injective node tuple $x : \mathrm{Fin}\,N \to \Omega$, and every
nonzero vector $c \in \mathbb{R}^N$ satisfying $\sum_j c_j p(x_j) = 0$ for all $p \in \mathcal{P}$,
one has $\sum_{j,k} c_j c_k \Phi(x_j, x_k) > 0$. -/
def IsStrictlyCPD {Ω : Type*} (P : Submodule ℝ (Ω → ℝ)) (Φ : Ω → Ω → ℝ) : Prop :=
  (∀ x y, Φ x y = Φ y x) ∧
    ∀ (N : ℕ) (x : Fin (N + 1) → Ω), Function.Injective x →
      ∀ c : Fin (N + 1) → ℝ, c ≠ 0 →
        (∀ p ∈ P, ∑ j, c j * p (x j) = 0) →
          0 < ∑ j, ∑ k, c j * c k * Φ (x j) (x k)

/-- Definitional unfolding of `Matrix.IsStrictlyCPD`. -/
theorem isStrictlyCPD_def {Ω : Type*} (P : Submodule ℝ (Ω → ℝ)) (Φ : Ω → Ω → ℝ) :
    IsStrictlyCPD P Φ ↔
      (∀ x y, Φ x y = Φ y x) ∧
        ∀ (N : ℕ) (x : Fin (N + 1) → Ω), Function.Injective x →
          ∀ c : Fin (N + 1) → ℝ, c ≠ 0 →
            (∀ p ∈ P, ∑ j, c j * p (x j) = 0) →
              0 < ∑ j, ∑ k, c j * c k * Φ (x j) (x k) :=
  Iff.rfl

/-- Characterization of `Matrix.IsStrictlyCPD` by kernel symmetry and strict positivity on
nonzero `P`-annihilating weight vectors. -/
@[simp, grind =]
theorem isStrictlyCPD_iff {Ω : Type*} {P : Submodule ℝ (Ω → ℝ)} {Φ : Ω → Ω → ℝ} :
    IsStrictlyCPD P Φ ↔
      (∀ x y, Φ x y = Φ y x) ∧
        ∀ (N : ℕ) (x : Fin (N + 1) → Ω), Function.Injective x →
          ∀ c : Fin (N + 1) → ℝ, c ≠ 0 →
            (∀ p ∈ P, ∑ j, c j * p (x j) = 0) →
              0 < ∑ j, ∑ k, c j * c k * Φ (x j) (x k) :=
  Iff.rfl

/-- A strictly conditionally positive definite kernel is symmetric. -/
theorem IsStrictlyCPD.symm {Ω : Type*} {P : Submodule ℝ (Ω → ℝ)} {Φ : Ω → Ω → ℝ}
    (h : IsStrictlyCPD P Φ) (x y : Ω) : Φ x y = Φ y x :=
  h.1 x y

/-- Strict conditional positive definiteness is monotone with respect to enlarging the
conditioning subspace `P₁ ≤ P₂`. -/
theorem IsStrictlyCPD.mono {Ω : Type*} {P₁ P₂ : Submodule ℝ (Ω → ℝ)} {Φ : Ω → Ω → ℝ}
    (hP : P₁ ≤ P₂) (h : IsStrictlyCPD P₁ Φ) : IsStrictlyCPD P₂ Φ :=
  ⟨h.1, fun N x hx c hc hann ↦ h.2 N x hx c hc fun p hp ↦ hann p (hP hp)⟩

/-- Positive witness: the diagonal Kronecker kernel is strictly conditionally positive definite
with respect to every subspace $\mathcal{P}$ (in particular on $\mathbb{R}$). -/
theorem isStrictlyCPD_ite_eq {Ω : Type*} [DecidableEq Ω] (P : Submodule ℝ (Ω → ℝ)) :
    IsStrictlyCPD P (fun x y : Ω ↦ if x = y then (1 : ℝ) else 0) := by
  refine ⟨fun x y ↦ by simp [eq_comm], fun N x hx c hc _ ↦ ?_⟩
  have hsum : (∑ j, ∑ k, c j * c k * (if x j = x k then (1 : ℝ) else 0)) = ∑ j, c j ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hx.eq_iff, sq]
  rw [hsum]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (c j)) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩

/-- Negative witness: the zero kernel is not strictly conditionally positive definite with respect
to the zero subspace on any nonempty domain (such as $\mathbb{R}$). -/
theorem not_isStrictlyCPD_zero {Ω : Type*} [Nonempty Ω] :
    ¬ IsStrictlyCPD (⊥ : Submodule ℝ (Ω → ℝ)) (fun _ _ : Ω ↦ (0 : ℝ)) := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  intro h
  have hpos := h.2 0 (fun _ ↦ x₀) (fun i j _ ↦ Fin.ext (by omega)) (fun _ ↦ 1)
    (fun h0 ↦ one_ne_zero (congrFun h0 0)) (by simp)
  simp at hpos

/-- Indefinite conditional witness on $\mathbb{R}$: $\Phi(x,y) = \delta_{x,y} - 2$ is strictly
conditionally positive definite with respect to the subspace of constant functions while failing
unconditional positive definiteness on $\bot$. -/
theorem isStrictlyCPD_ite_sub_two_span_one :
    IsStrictlyCPD (Submodule.span ℝ {(1 : ℝ → ℝ)})
      (fun x y : ℝ ↦ (if x = y then (1 : ℝ) else 0) - 2) := by
  refine ⟨fun x y ↦ by simp [eq_comm], fun N x hx c hc hann ↦ ?_⟩
  have hc0 : ∑ j, c j = 0 := by
    simpa using hann 1 (Submodule.subset_span rfl)
  have hsplit : (∑ j, ∑ k, c j * c k * ((if x j = x k then (1 : ℝ) else 0) - 2)) =
      (∑ j, c j ^ 2) - 2 * (∑ j, c j) ^ 2 := by
    trans (∑ j, ∑ k, c j * c k * (if x j = x k then (1 : ℝ) else 0)) -
        ∑ j, ∑ k, c j * c k * (2 : ℝ)
    · simp only [mul_sub, Finset.sum_sub_distrib]
    · congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [hx.eq_iff, sq]
      · simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, hc0]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
  have hpos : 0 < ∑ j, c j ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (c j)) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  linarith

/-- The shifted Kronecker kernel $\Phi(x,y) = \delta_{x,y} - 2$ on $\mathbb{R}$ is not strictly
conditionally positive definite with respect to the zero subspace $\bot$. -/
theorem not_isStrictlyCPD_ite_sub_two_bot :
    ¬ IsStrictlyCPD (⊥ : Submodule ℝ (ℝ → ℝ))
      (fun x y : ℝ ↦ (if x = y then (1 : ℝ) else 0) - 2) := by
  intro h
  have hpos := h.2 0 (fun _ ↦ (0 : ℝ)) (fun i j _ ↦ Fin.ext (by omega)) (fun _ ↦ 1)
    (fun h0 ↦ one_ne_zero (congrFun h0 0)) (by simp)
  norm_num at hpos

/-- **Micchelli's Saddle-Point Unisolvency Theorem**: for a kernel $\Phi$ strictly conditionally
positive definite with respect to $\mathcal{P}$, a basis $b$ of $\mathcal{P}$, and pairwise
distinct $\mathcal{P}$-unisolvent nodes $x_1, \dots, x_N \in \Omega$, the saddle-point system
admits a unique solution $(c, d) \in \mathbb{R}^N \times \mathbb{R}^Q$ for every data vector
$y \in \mathbb{R}^N$. -/
theorem existsUnique_cpdSaddlePoint {Ω : Type*} {P : Submodule ℝ (Ω → ℝ)} {Φ : Ω → Ω → ℝ}
    (hΦ : IsStrictlyCPD P Φ) {Q N : ℕ} (b : Module.Basis (Fin Q) ℝ P) {x : Fin N → Ω}
    (hx : Function.Injective x) (huni : ∀ p ∈ P, (∀ k, p (x k) = 0) → p = 0)
    (y : Fin N → ℝ) :
    ∃! cd : (Fin N → ℝ) × (Fin Q → ℝ),
      (∀ k, ∑ j, cd.1 j * Φ (x k) (x j) + ∑ l, cd.2 l * (b l : Ω → ℝ) (x k) = y k) ∧
        (∀ l, ∑ j, cd.1 j * (b l : Ω → ℝ) (x j) = 0) := by
  let T : ((Fin N → ℝ) × (Fin Q → ℝ)) →ₗ[ℝ] ((Fin N → ℝ) × (Fin Q → ℝ)) :=
    { toFun := fun cd ↦
        (fun k ↦ ∑ j, cd.1 j * Φ (x k) (x j) + ∑ l, cd.2 l * (b l : Ω → ℝ) (x k),
         fun l ↦ ∑ j, cd.1 j * (b l : Ω → ℝ) (x j))
      map_add' := fun cd₁ cd₂ ↦ by
        ext k <;> simp [add_mul, Finset.sum_add_distrib, add_add_add_comm]
      map_smul' := fun r cd ↦ by
        ext k <;> simp [mul_assoc, ← Finset.mul_sum, mul_add] }
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun ⟨c, d⟩ hcd ↦ ?_
    have h1 : ∀ k, ∑ j, c j * Φ (x k) (x j) + ∑ l, d l * (b l : Ω → ℝ) (x k) = 0 :=
      congrFun (congrArg Prod.fst hcd)
    have h2 : ∀ l, ∑ j, c j * (b l : Ω → ℝ) (x j) = 0 :=
      congrFun (congrArg Prod.snd hcd)
    have hc : c = 0 := by
      cases N with
      | zero => exact Subsingleton.elim c 0
      | succ m =>
        by_contra hcne
        have hann : ∀ p ∈ P, ∑ j, c j * p (x j) = 0 := by
          intro p hp
          have hp_eq : (⟨p, hp⟩ : P) = ∑ l, b.repr ⟨p, hp⟩ l • b l := (b.sum_repr ⟨p, hp⟩).symm
          have hp_fun : p = ∑ l, b.repr ⟨p, hp⟩ l • (b l : Ω → ℝ) := by
            simpa only [Submodule.subtype_apply, map_sum, map_smul] using
              congrArg (Submodule.subtype P) hp_eq
          have hp_val : ∀ j, p (x j) = ∑ l, b.repr ⟨p, hp⟩ l * (b l : Ω → ℝ) (x j) := fun j ↦ by
            simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
              congrFun hp_fun (x j)
          calc
            ∑ j, c j * p (x j) =
                ∑ j, ∑ l, c j * (b.repr ⟨p, hp⟩ l * (b l : Ω → ℝ) (x j)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hp_val j, Finset.mul_sum]
            _ = ∑ l, b.repr ⟨p, hp⟩ l * (∑ j, c j * (b l : Ω → ℝ) (x j)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = 0 := by simp [h2]
        have hpos := hΦ.2 m x hx c hcne hann
        have hquad : ∑ k, ∑ j, c k * c j * Φ (x k) (x j) = 0 := by
          have h0 : ∑ k, c k *
              (∑ j, c j * Φ (x k) (x j) + ∑ l, d l * (b l : Ω → ℝ) (x k)) = 0 := by
            simp [h1]
          have hexp : ∑ k, c k *
              (∑ j, c j * Φ (x k) (x j) + ∑ l, d l * (b l : Ω → ℝ) (x k)) =
              (∑ k, ∑ j, c k * c j * Φ (x k) (x j)) +
                ∑ l, d l * (∑ k, c k * (b l : Ω → ℝ) (x k)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦
                Finset.sum_congr rfl fun j _ ↦ by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦
                Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hexp] at h0
          simpa [h2] using h0
        linarith
    have hd : d = 0 := by
      let q : P := ∑ l, d l • b l
      have hqx : ∀ k, (q : Ω → ℝ) (x k) = 0 := fun k ↦ by
        have hk := h1 k
        rw [hc] at hk
        simpa [q, Submodule.coe_sum, Finset.sum_apply] using hk
      have hq0 : q = 0 := Subtype.ext (huni (q : Ω → ℝ) q.property hqx)
      exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent d hq0)
    exact Prod.ext hc hd
  have hbij : Function.Bijective T := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨cd, hcd, huniq⟩ := hbij.existsUnique (y, 0)
  refine ⟨cd, ?_, fun cd' hcd' ↦ huniq cd' ?_⟩
  · exact ⟨congrFun (congrArg Prod.fst hcd), congrFun (congrArg Prod.snd hcd)⟩
  · exact Prod.ext (funext hcd'.1) (funext hcd'.2)

end Matrix

/-! ### Wendland radial walk and the compactly supported $C^2$ kernel $\phi_{3,1}$ -/

namespace Wendland

/-- The truncated power profile $\phi_\ell(r) = \max(1 - r, 0)^\ell$ on $\mathbb{R}$. -/
def wendlandTruncPow (ℓ : ℕ) (r : ℝ) : ℝ :=
  max (1 - r) 0 ^ ℓ

/-- Definitional unfolding of `Wendland.wendlandTruncPow`. -/
theorem wendlandTruncPow_def (ℓ : ℕ) (r : ℝ) :
    wendlandTruncPow ℓ r = max (1 - r) 0 ^ ℓ := by
  rfl

/-- The zeroth truncated power profile $\phi_0$ is identically $1$. -/
@[simp, grind =]
theorem wendlandTruncPow_zero (r : ℝ) : wendlandTruncPow 0 r = 1 := by
  simp [wendlandTruncPow]

/-- Every truncated power profile $\phi_\ell$ evaluates to $1$ at $r = 0$. -/
@[simp, grind =]
theorem wendlandTruncPow_zero_right (ℓ : ℕ) : wendlandTruncPow ℓ 0 = 1 := by
  simp [wendlandTruncPow]

/-- Wendland's radial dimension-walk operator $(I\psi)(r) = \int_r^1 t\,\psi(t)\,dt$ for $r \le 1$,
extended by $0$ for $r > 1$. -/
noncomputable def wendlandWalk (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 1 then ∫ t in r..1, t * ψ t else 0

/-- Definitional unfolding of `Wendland.wendlandWalk`. -/
theorem wendlandWalk_def (ψ : ℝ → ℝ) (r : ℝ) :
    wendlandWalk ψ r = if r ≤ 1 then ∫ t in r..1, t * ψ t else 0 := by
  rfl

/-- Wendland's radial dimension-walk operator vanishes for $r \ge 1$. -/
@[simp, grind =]
theorem wendlandWalk_of_one_le (ψ : ℝ → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    wendlandWalk ψ r = 0 := by
  rw [wendlandWalk]
  split_ifs with hle
  · obtain rfl : r = 1 := le_antisymm hle hr
    simp
  · rfl

/-- Wendland's compactly supported $C^2$ radial basis function $\phi_{3,1} = I\phi_3$. -/
noncomputable def wendlandPhi31 : ℝ → ℝ :=
  wendlandWalk (wendlandTruncPow 3)

/-- Definitional unfolding of `Wendland.wendlandPhi31` as `wendlandWalk (wendlandTruncPow 3)`. -/
theorem wendlandPhi31_def : wendlandPhi31 = wendlandWalk (wendlandTruncPow 3) := by
  rfl

/-- Wendland's radial profile $\phi_{3,1}(r)$ vanishes for $r \ge 1$. -/
@[simp, grind =]
theorem wendlandPhi31_of_one_le {r : ℝ} (hr : 1 ≤ r) : wendlandPhi31 r = 0 :=
  wendlandWalk_of_one_le _ hr

/-- Closed-form polynomial representation of $\phi_{3,1}(r)$ on $\mathbb{R}$. -/
theorem wendlandPhi31_eq (r : ℝ) :
    wendlandPhi31 r = (1 / 20 : ℝ) * max (1 - r) 0 ^ 4 * (4 * r + 1) := by
  rcases le_or_gt r 1 with hr | hr
  · have hmax : max (1 - r) 0 = 1 - r := max_eq_left (sub_nonneg.mpr hr)
    simp only [wendlandPhi31, wendlandWalk, hr, ↓reduceIte, hmax]
    have hcongr : ∫ t in r..1, t * wendlandTruncPow 3 t = ∫ t in r..1, t * (1 - t) ^ 3 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hr] at ht
      simp [wendlandTruncPow, max_eq_left (sub_nonneg.mpr ht.2)]
    rw [hcongr]
    let G : ℝ → ℝ := fun s ↦ -(1 / 20 : ℝ) * (1 - s) ^ 4 * (4 * s + 1)
    have hG : ∀ s ∈ Set.uIcc r 1, HasDerivAt G (s * (1 - s) ^ 3) s := fun s _ ↦ by
      dsimp [G]
      convert ((((hasDerivAt_id' s).const_sub 1).pow 4).const_mul (-(1 / 20 : ℝ))).mul
        (((hasDerivAt_id' s).const_mul 4).add_const 1) using 1
      norm_num
      ring
    have hint : IntervalIntegrable (fun s : ℝ ↦ s * (1 - s) ^ 3) MeasureTheory.volume r 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ s * (1 - s) ^ 3).intervalIntegrable r 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    dsimp [G]
    ring
  · have hmax : max (1 - r) 0 = 0 := max_eq_right (sub_nonpos.mpr hr.le)
    rw [wendlandPhi31_of_one_le hr.le, hmax]
    ring

/-- Closed-form radial representation of $\phi_{3,1}(|r|)$ for $r \ge 0$. -/
theorem wendlandPhi31_abs_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    wendlandPhi31 |r| = (1 / 20 : ℝ) * max (1 - r) 0 ^ 4 * (4 * r + 1) := by
  rw [abs_of_nonneg hr, wendlandPhi31_eq]

/-- Value of Wendland's radial profile $\phi_{3,1}$ at the origin: $\phi_{3,1}(0) = 1 / 20$. -/
@[simp, grind =]
theorem wendlandPhi31_zero : wendlandPhi31 0 = 1 / 20 := by
  rw [wendlandPhi31_eq]
  norm_num

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (hle : HasDerivWithinAt f f' (Set.Iic x) x)
    (hge : HasDerivWithinAt f f' (Set.Ici x) x) :
    HasDerivAt f f' x := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := x)]
  exact hle.union hge

private def wendlandDeriv1 (r : ℝ) : ℝ :=
  -r * max (1 - |r|) 0 ^ 3

private def wendlandDeriv2 (r : ℝ) : ℝ :=
  max (1 - |r|) 0 ^ 2 * (4 * |r| - 1)

private lemma hasDerivAt_wendlandPoly0 (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 20 : ℝ) * (1 - s) ^ 4 * (4 * s + 1))
      (-r * (1 - r) ^ 3) r := by
  convert ((((hasDerivAt_id' r).const_sub 1).pow 4).const_mul (1 / 20 : ℝ)).mul
    (((hasDerivAt_id' r).const_mul 4).add_const 1) using 1
  norm_num
  ring

private lemma hasDerivAt_wendlandPoly1 (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -s * (1 - s) ^ 3)
      ((1 - r) ^ 2 * (4 * r - 1)) r := by
  convert (hasDerivAt_id' r).neg.mul (((hasDerivAt_id' r).const_sub 1).pow 3) using 1
  norm_num
  ring

private lemma hasDerivAt_wendlandPhi31_abs_of_pos {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ wendlandPhi31 |s|) (wendlandDeriv1 r) r := by
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · refine (hasDerivAt_wendlandPoly0 r).congr_of_eventuallyEq ?_ |> fun h ↦ by
      simpa [wendlandDeriv1, abs_of_pos hr, max_eq_left (sub_nonneg.mpr hlt.le)] using h
    filter_upwards [Ioo_mem_nhds hr hlt] with s hs
    rw [wendlandPhi31_eq, abs_of_pos hs.1, max_eq_left (sub_nonneg.mpr hs.2.le)]
  · refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have hp := (hasDerivAt_wendlandPoly0 1).hasDerivWithinAt (s := Set.Iic 1)
      have hp' : HasDerivWithinAt (fun s : ℝ ↦ (1 / 20 : ℝ) * (1 - s) ^ 4 * (4 * s + 1))
          (wendlandDeriv1 1) (Set.Iic 1) 1 := by
        simpa [wendlandDeriv1] using hp
      refine hp'.congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with s hs0 hs1
      rw [wendlandPhi31_eq, abs_of_pos hs0, max_eq_left (sub_nonneg.mpr hs1)]
    · have hz : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (wendlandDeriv1 1) (Set.Ici 1) 1 := by
        simpa [wendlandDeriv1] using (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt
      refine hz.congr (fun s hs ↦ ?_) (by simp)
      exact wendlandPhi31_of_one_le (le_trans hs (le_abs_self s))
  · have hz : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (wendlandDeriv1 r) r := by
      simpa [wendlandDeriv1, abs_of_pos hr, max_eq_right (sub_nonpos.mpr hgt.le)] using
        hasDerivAt_const r (0 : ℝ)
    refine hz.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    exact wendlandPhi31_of_one_le (le_trans (le_of_lt hs) (le_abs_self s))

private lemma hasDerivAt_wendlandPhi31_abs (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ wendlandPhi31 |s|) (wendlandDeriv1 r) r := by
  rcases lt_trichotomy 0 r with hr | rfl | hr
  · exact hasDerivAt_wendlandPhi31_abs_of_pos hr
  · have hright : HasDerivWithinAt (fun s : ℝ ↦ wendlandPhi31 |s|) 0 (Set.Ici 0) 0 := by
      have hp : HasDerivWithinAt (fun s : ℝ ↦ (1 / 20 : ℝ) * (1 - s) ^ 4 * (4 * s + 1))
          0 (Set.Ici 0) 0 := by
        simpa using (hasDerivAt_wendlandPoly0 0).hasDerivWithinAt
      refine hp.congr_of_eventuallyEq ?_ (by simp [wendlandPhi31_eq])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with s hs1 hs0
      rw [wendlandPhi31_eq, abs_of_nonneg hs0, max_eq_left (sub_nonneg.mpr hs1.le)]
    have hleft : HasDerivWithinAt (fun s : ℝ ↦ wendlandPhi31 |s|) 0 (Set.Iic 0) 0 := by
      have hright' : HasDerivWithinAt (fun s : ℝ ↦ wendlandPhi31 |s|) 0 (Set.Ici 0) (-(0 : ℝ)) := by
        simpa only [neg_zero] using hright
      have hcomp := hright'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        (fun s hs ↦ Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hs)))
      simpa [Function.comp_def, abs_neg] using hcomp
    simpa [wendlandDeriv1] using hasDerivAt_of_Iic_Ici hleft hright
  · have hpos := hasDerivAt_wendlandPhi31_abs_of_pos (neg_pos.mpr hr)
    have hcomp := hpos.comp r (hasDerivAt_neg r)
    simpa [Function.comp_def, abs_neg, wendlandDeriv1] using hcomp

private lemma hasDerivAt_wendlandDeriv1_of_pos {r : ℝ} (hr : 0 < r) :
    HasDerivAt wendlandDeriv1 (wendlandDeriv2 r) r := by
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · refine (hasDerivAt_wendlandPoly1 r).congr_of_eventuallyEq ?_ |> fun h ↦ by
      simpa [wendlandDeriv2, abs_of_pos hr, max_eq_left (sub_nonneg.mpr hlt.le)] using h
    filter_upwards [Ioo_mem_nhds hr hlt] with s hs
    simp [wendlandDeriv1, abs_of_pos hs.1, max_eq_left (sub_nonneg.mpr hs.2.le)]
  · refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have hp : HasDerivWithinAt (fun s : ℝ ↦ -s * (1 - s) ^ 3)
          (wendlandDeriv2 1) (Set.Iic 1) 1 := by
        simpa [wendlandDeriv2] using (hasDerivAt_wendlandPoly1 1).hasDerivWithinAt
      refine hp.congr_of_eventuallyEq ?_ (by simp [wendlandDeriv1])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with s hs0 hs1
      simp [wendlandDeriv1, abs_of_pos hs0, max_eq_left (sub_nonneg.mpr hs1)]
    · have hz : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (wendlandDeriv2 1) (Set.Ici 1) 1 := by
        simpa [wendlandDeriv2] using (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt
      refine hz.congr (fun s hs ↦ ?_) (by simp [wendlandDeriv1])
      have hmax : max (1 - |s|) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (le_trans hs (le_abs_self s)))
      simp [wendlandDeriv1, hmax]
  · have hz : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (wendlandDeriv2 r) r := by
      simpa [wendlandDeriv2, abs_of_pos hr, max_eq_right (sub_nonpos.mpr hgt.le)] using
        hasDerivAt_const r (0 : ℝ)
    refine hz.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    have hmax : max (1 - |s|) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr (le_trans hs.le (le_abs_self s)))
    simp [wendlandDeriv1, hmax]

private lemma hasDerivAt_wendlandDeriv1 (r : ℝ) :
    HasDerivAt wendlandDeriv1 (wendlandDeriv2 r) r := by
  rcases lt_trichotomy 0 r with hr | rfl | hr
  · exact hasDerivAt_wendlandDeriv1_of_pos hr
  · have hright : HasDerivWithinAt wendlandDeriv1 (-1) (Set.Ici 0) 0 := by
      have hp : HasDerivWithinAt (fun s : ℝ ↦ -s * (1 - s) ^ 3) (-1) (Set.Ici 0) 0 := by
        simpa using (hasDerivAt_wendlandPoly1 0).hasDerivWithinAt
      refine hp.congr_of_eventuallyEq ?_ (by simp [wendlandDeriv1])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with s hs1 hs0
      simp [wendlandDeriv1, abs_of_nonneg hs0, max_eq_left (sub_nonneg.mpr hs1.le)]
    have hleft : HasDerivWithinAt wendlandDeriv1 (-1) (Set.Iic 0) 0 := by
      have hright' : HasDerivWithinAt wendlandDeriv1 (-1) (Set.Ici 0) (-(0 : ℝ)) := by
        simpa only [neg_zero] using hright
      have hcomp : HasDerivWithinAt (-wendlandDeriv1 ∘ Neg.neg) (-1) (Set.Iic 0) 0 := by
        simpa using (hright'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
          (fun s hs ↦ Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hs)))).neg
      refine hcomp.congr (fun s _ ↦ ?_) (by simp [wendlandDeriv1])
      simp [Function.comp_def, wendlandDeriv1, abs_neg]
    simpa [wendlandDeriv2] using hasDerivAt_of_Iic_Ici hleft hright
  · have hpos := (hasDerivAt_wendlandDeriv1_of_pos (neg_pos.mpr hr)).comp r (hasDerivAt_neg r)
    have hneg := hpos.neg
    refine (hneg.congr_of_eventuallyEq ?_) |> fun h ↦ by
      simpa [wendlandDeriv2, abs_neg] using h
    filter_upwards with s
    simp [Function.comp_def, wendlandDeriv1, abs_neg]

/-- The even radial profile $r \mapsto \phi_{3,1}(|r|)$ belongs to $C^2(\mathbb{R})$. -/
theorem contDiff_wendlandPhi31_abs : ContDiff ℝ 2 (fun r : ℝ ↦ wendlandPhi31 |r|) := by
  have hd0 : Differentiable ℝ (fun r : ℝ ↦ wendlandPhi31 |r|) :=
    fun r ↦ (hasDerivAt_wendlandPhi31_abs r).differentiableAt
  have hderiv0 : deriv (fun r : ℝ ↦ wendlandPhi31 |r|) = wendlandDeriv1 :=
    funext fun r ↦ (hasDerivAt_wendlandPhi31_abs r).deriv
  have hd1 : Differentiable ℝ wendlandDeriv1 :=
    fun r ↦ (hasDerivAt_wendlandDeriv1 r).differentiableAt
  have hderiv1 : deriv wendlandDeriv1 = wendlandDeriv2 :=
    funext fun r ↦ (hasDerivAt_wendlandDeriv1 r).deriv
  have hc2 : Continuous wendlandDeriv2 := by
    unfold wendlandDeriv2
    fun_prop
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hd0, by simp, ?_⟩
  rw [hderiv0, contDiff_one_iff_deriv, hderiv1]
  exact ⟨hd1, hc2⟩

end Wendland

end
