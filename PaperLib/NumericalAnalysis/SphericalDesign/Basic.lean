module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Geometry.Sphere.Covering
public import PaperLib.Geometry.Sphere.VoronoiComparison

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Spherical $t$-Designs, Cardinality Lower Bounds, and Riesz Reproducing Kernels

Unit-sphere geodesic metric, spherical $t$-designs, Delsarte–Goethals–Seidel cardinality lower
bounds, and Riesz reproducing-kernel characterizations on $S^d \subseteq \mathbb{R}^{d+1}$:

1. **Unit sphere, probability measure, and geodesic distance**:
   `Quadrature.UnitSphere`, `Quadrature.sphereProbMeasure`, geodesic distance
   `Metric.sphericalDist`, and chordal norm equivalence
   $\|x - y\| \le \rho(x, y) \le \frac{\pi}{2}\|x - y\|$.
2. **Spherical $t$-designs and lower bounds**:
   `Quadrature.IsSphericalDesign`, `[Nontrivial]` antipodal positive and single-point negative
   witnesses, even-degree bound $N \ge \binom{d+k}{d} + \binom{d+k-1}{d}$, and asymptotic bound
   $N \ge c_d t^d$.
3. **Zero-mean polynomial space and Riesz reproducing kernel**:
   `Quadrature.unitSpherePolySubmodule`, `Quadrature.zeroMeanSpherePoly`,
   `Quadrature.zeroMeanSpherePolyLp`, `Quadrature.reproducingPoly`, `Quadrature.reproducingPolyLp`,
   and characterization $\sum_{i=1}^N G_{x_i} = 0$.

## Main declarations

* `Quadrature.UnitSphere`, `Quadrature.sphereProbMeasure`, `Metric.norm_sub_le_sphericalDist`,
  `Metric.sphericalDist_le_pi_div_two_mul_norm_sub`.
* `Quadrature.IsSphericalDesign`, `Quadrature.card_ge_choose_add_choose_of_even_design`,
  `Quadrature.exists_const_mul_pow_le_of_isSphericalDesign`.
* `Quadrature.unitSpherePolySubmodule`, `Quadrature.zeroMeanSpherePoly`,
  `Quadrature.reproducingPolyLp`, `Quadrature.isSphericalDesign_iff_sum_reproducingPolyLp_eq_zero`.
-/

public section

noncomputable section

open Finset MeasureTheory Metric MvPolynomial Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology

namespace Quadrature

/-! ### 1. Unit Sphere $S^d$, Normalized Surface Measure $\mu_d$, and Geodesic Distance -/

/-- The $d$-dimensional unit sphere $S^d \subset \mathbb{R}^{d+1} =
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,(d + 1))$. -/
abbrev UnitSphere (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- Normalized rotation-invariant surface probability measure $\mu_d$ on $S^d$ with
$\mu_d(S^d) = 1$. -/
def sphereProbMeasure (d : ℕ) : Measure (UnitSphere d) :=
  uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

/-- Definitional unfolding of `Quadrature.sphereProbMeasure`. -/
theorem sphereProbMeasure_def (d : ℕ) :
    sphereProbMeasure d = uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rfl

/-- `sphereProbMeasure d` is a probability measure on $S^d$. -/
instance instIsProbabilityMeasureSphereProbMeasure (d : ℕ) :
    IsProbabilityMeasure (sphereProbMeasure d) := by
  rw [sphereProbMeasure_def]
  infer_instance

/-- Nonempty open subsets of $S^d$ have strictly positive `sphereProbMeasure d` measure. -/
instance instIsOpenPosMeasureSphereProbMeasure (d : ℕ) :
    (sphereProbMeasure d).IsOpenPosMeasure := by
  rw [sphereProbMeasure_def]
  exact ⟨fun U hU ⟨x, hx⟩ ↦
    ((Measure.mem_support_iff_forall x).mp (by simp) U (hU.mem_nhds hx)).ne'⟩

/-- A continuous real function on $S^d$ that vanishes $\mu_d$-almost everywhere vanishes
identically on $S^d$. -/
theorem eq_zero_of_continuous_ae_eq_zero {d : ℕ} {f : UnitSphere d → ℝ}
    (hf : Continuous f) (hae : f =ᵐ[sphereProbMeasure d] 0) :
    ∀ x : UnitSphere d, f x = 0 := by
  intro x
  by_contra hx
  let U : Set (UnitSphere d) := {y | f y ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun hf continuous_const
  have hU_pos : 0 < sphereProbMeasure d U := hU_open.measure_pos (sphereProbMeasure d) ⟨x, hx⟩
  have hU_zero : sphereProbMeasure d U = 0 := hae
  exact hU_pos.ne' hU_zero

end Quadrature

namespace Metric

/-- Chordal norm is bounded above by spherical geodesic distance `Metric.sphericalDist` on the unit
sphere of any real inner product space. -/
theorem norm_sub_le_sphericalDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : sphere (0 : E) 1) :
    ‖(x : E) - (y : E)‖ ≤ sphericalDist x y := by
  rw [sphericalDist_eq_angle]
  exact InnerProductGeometry.norm_sub_le_angle
    (mem_sphere_zero_iff_norm.mp x.property) (mem_sphere_zero_iff_norm.mp y.property)

/-- Spherical geodesic distance `Metric.sphericalDist` on the unit sphere is bounded above by
$\frac{\pi}{2} \|x - y\|$ (Jordan's inequality). -/
theorem sphericalDist_le_pi_div_two_mul_norm_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : sphere (0 : E) 1) :
    sphericalDist x y ≤ (Real.pi / 2) * ‖(x : E) - (y : E)‖ := by
  have hchord : ‖(x : E) - (y : E)‖ = 2 * Real.sin (sphericalDist x y / 2) := by
    rw [sphericalDist_eq_angle]
    exact InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle
      (mem_sphere_zero_iff_norm.mp x.property) (mem_sphere_zero_iff_norm.mp y.property)
  set θ := sphericalDist x y / 2
  have hθ0 : 0 ≤ θ := div_nonneg (sphericalDist_nonneg x y) (by norm_num)
  have hθ_pi : θ ≤ Real.pi / 2 := by
    dsimp only [θ]; linarith [sphericalDist_le_pi x y]
  have hjordan : (2 / Real.pi) * θ ≤ Real.sin θ := by
    have hconc := Real.mul_le_sin hθ0 hθ_pi
    linarith
  rw [hchord]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left hjordan hpi_pos.le
  have hcancel : Real.pi * ((2 / Real.pi) * θ) = sphericalDist x y := by
    dsimp only [θ]; field_simp [hpi_pos.ne']
  linarith

end Metric

namespace Quadrature

/-! ### 2. Spherical $t$-Designs and Delsarte–Goethals–Seidel Lower Bounds -/

/-- **Spherical $t$-design**: a nonempty configuration of $N$ points $x_1, \dots, x_N \in S^d$
whose unweighted empirical average reproduces the normalized surface integral
$\int_{S^d} P(x)\,d\mu_d(x)$ of every algebraic polynomial $P$ in $d + 1$ variables of total
degree at most $t$. -/
def IsSphericalDesign (d t : ℕ) {N : ℕ} (x : Fin N → UnitSphere d) : Prop :=
  1 ≤ N ∧ ∀ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ t →
    ∫ y, sphereEval P y ∂(sphereProbMeasure d) = (N : ℝ)⁻¹ * ∑ i : Fin N, sphereEval P (x i)

/-- Propositional equality unfolding of `Quadrature.IsSphericalDesign`. -/
theorem isSphericalDesign_def (d t : ℕ) {N : ℕ} (x : Fin N → UnitSphere d) :
    IsSphericalDesign d t x =
      (1 ≤ N ∧ ∀ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ t →
        ∫ y, sphereEval P y ∂(sphereProbMeasure d) =
          (N : ℝ)⁻¹ * ∑ i : Fin N, sphereEval P (x i)) := by
  rfl

/-- Equivalence characterization of `Quadrature.IsSphericalDesign`. -/
@[grind =]
theorem isSphericalDesign_iff (d t : ℕ) {N : ℕ} (x : Fin N → UnitSphere d) :
    IsSphericalDesign d t x ↔
      1 ≤ N ∧ ∀ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ t →
        ∫ y, sphereEval P y ∂(sphereProbMeasure d) =
          (N : ℝ)⁻¹ * ∑ i : Fin N, sphereEval P (x i) := by
  rfl

/-- Every spherical $t$-design has at least one node ($N \ge 1$). -/
theorem IsSphericalDesign.one_le_card {d t N : ℕ} {x : Fin N → UnitSphere d}
    (h : IsSphericalDesign d t x) : 1 ≤ N := by
  exact (isSphericalDesign_iff d t x).mp h |>.1

/-- Degree monotonicity: every spherical $t_2$-design is a spherical $t_1$-design
for $t_1 \le t_2$. -/
theorem IsSphericalDesign.mono {d t₁ t₂ N : ℕ} {x : Fin N → UnitSphere d}
    (h : IsSphericalDesign d t₂ x) (hle : t₁ ≤ t₂) : IsSphericalDesign d t₁ x := by
  rw [isSphericalDesign_iff] at h ⊢
  exact ⟨h.1, fun P hP ↦ h.2 P (hP.trans hle)⟩

/-- Any nonempty family of points on $S^d$ is a spherical $0$-design. -/
theorem isSphericalDesign_zero (d : ℕ) {N : ℕ} (hN : 1 ≤ N) (x : Fin N → UnitSphere d) :
    IsSphericalDesign d 0 x := by
  rw [isSphericalDesign_iff]
  refine ⟨hN, fun P hP ↦ ?_⟩
  have hP_eq : P = C (constantCoeff P) :=
    totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hP_eq]
  simp [integral_const, hN_ne]

/-- Positive nontrivial witness: every antipodal pair $\{\pm e_0\}$ on $S^d$ forms a $2$-point
spherical $1$-design with distinct points. -/
theorem exists_nontrivial_isSphericalDesign (d : ℕ) :
    ∃ x : Fin 2 → UnitSphere d, Function.Injective x ∧ IsSphericalDesign d 1 x := by
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let u : UnitSphere d := ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩
  let u_neg : UnitSphere d := ⟨-e₀, mem_sphere_zero_iff_norm.mpr (by simp [he₀])⟩
  refine ⟨![u, u_neg], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h0 := congrArg (fun z : UnitSphere d ↦ (z : EuclideanSpace ℝ (Fin (d + 1))) 0) hij
      simp [u, u_neg, e₀] at h0
      linarith
    · exfalso
      have h0 := congrArg (fun z : UnitSphere d ↦ (z : EuclideanSpace ℝ (Fin (d + 1))) 0) hij
      simp [u, u_neg, e₀] at h0
      linarith
    · rfl
  · rw [isSphericalDesign_iff]
    refine ⟨by omega, fun P hP ↦ ?_⟩
    have hantip : (sphereProbMeasure d).map (fun y : UnitSphere d ↦
        (⟨-(y : EuclideanSpace ℝ (Fin (d + 1))),
          mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.property])⟩ :
          UnitSphere d)) = sphereProbMeasure d := by
      rw [sphereProbMeasure_def]
      exact (LinearIsometryEquiv.neg ℝ
        (E := EuclideanSpace ℝ (Fin (d + 1)))).map_uniformSphereMeasure
    let negS : UnitSphere d → UnitSphere d := fun y ↦
      ⟨-(y : EuclideanSpace ℝ (Fin (d + 1))),
        mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.property])⟩
    have h_int_neg : ∫ y, sphereEval P (negS y) ∂(sphereProbMeasure d) =
        ∫ y, sphereEval P y ∂(sphereProbMeasure d) := by
      have hmeas : AEMeasurable negS (sphereProbMeasure d) :=
        (continuous_subtypeVal.neg.subtype_mk _).measurable.aemeasurable
      have hint : Integrable (sphereEval P) ((sphereProbMeasure d).map negS) := by
        rw [hantip]
        exact (sphereEval P).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hmap := integral_map hmeas hint.aestronglyMeasurable
      rw [hantip] at hmap
      exact hmap.symm
    have hsum_aff : ∀ v : Fin (d + 1) → ℝ,
        eval v P + eval (-v) P = 2 * constantCoeff P := by
      intro v
      rw [eval_eq', eval_eq', constantCoeff_eq, ← sum_add_distrib]
      have hterm : ∀ m ∈ P.support, m ≠ 0 →
          P.coeff m * ∏ i, v i ^ m i + P.coeff m * ∏ i, ((-v) i) ^ m i = 0 := by
        intro m hm hm_ne
        have hm_le : ∑ i : Fin (d + 1), m i ≤ 1 := by
          have := (le_totalDegree hm).trans hP
          rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
        have ⟨i₀, hi₀⟩ : ∃ i : Fin (d + 1), m i ≠ 0 := by
          by_contra! hall
          exact hm_ne (Finsupp.ext hall)
        have hi₀_le : m i₀ ≤ ∑ i : Fin (d + 1), m i :=
          Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀)
        have hm1 : ∑ i : Fin (d + 1), m i = 1 := by omega
        have hfac : ∀ i : Fin (d + 1), ((-v) i) ^ m i = (-1 : ℝ) ^ m i * v i ^ m i :=
          fun i ↦ by rw [Pi.neg_apply v i, neg_eq_neg_one_mul (v i), mul_pow]
        have hneg_prod : (∏ i : Fin (d + 1), ((-v) i) ^ m i) = -∏ i : Fin (d + 1), v i ^ m i := by
          simp_rw [hfac, prod_mul_distrib, prod_pow_eq_pow_sum, hm1]
          ring
        rw [hneg_prod]
        ring
      by_cases h0 : (0 : Fin (d + 1) →₀ ℕ) ∈ P.support
      · rw [← add_sum_erase _ _ h0]
        have hrest : ∑ m ∈ P.support.erase 0,
            (P.coeff m * ∏ i, v i ^ m i + P.coeff m * ∏ i, ((-v) i) ^ m i) = 0 :=
          sum_eq_zero fun m hm ↦ hterm m (mem_of_mem_erase hm) (ne_of_mem_erase hm)
        rw [hrest, add_zero]
        simp
        ring
      · rw [notMem_support_iff.mp h0, mul_zero]
        exact sum_eq_zero fun m hm ↦ hterm m hm (fun h ↦ h0 (h ▸ hm))
    have hint1 : Integrable (sphereEval P) (sphereProbMeasure d) :=
      (sphereEval P).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun y : UnitSphere d ↦ sphereEval P (negS y))
        (sphereProbMeasure d) :=
      ((sphereEval P).continuous.comp
        (continuous_subtypeVal.neg.subtype_mk _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hadd_int : ∫ y, (sphereEval P y + sphereEval P (negS y))
        ∂(sphereProbMeasure d) = 2 * constantCoeff P := by
      have hcongr : (fun y : UnitSphere d ↦ sphereEval P y + sphereEval P (negS y)) =
          fun _ ↦ 2 * constantCoeff P := by
        ext y
        simp only [sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply]
        have hneg_fn : (fun i : Fin (d + 1) ↦ (negS y).val i) = -fun i ↦ y.val i := by
          ext i; rfl
        rw [hneg_fn]
        exact hsum_aff (fun i ↦ y.val i)
      rw [hcongr, integral_const]
      simp
    rw [integral_add hint1 hint2, h_int_neg] at hadd_int
    have hint_val : ∫ y, sphereEval P y ∂(sphereProbMeasure d) = constantCoeff P := by
      linarith
    rw [hint_val, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sphereEval_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    have hneg_e₀ : (fun i : Fin (d + 1) ↦ u_neg.val i) = -fun i ↦ u.val i := by
      ext i; rfl
    rw [hneg_e₀]
    have hu_sum := hsum_aff (fun i ↦ u.val i)
    linarith

/-- Negative witness: a single point on $S^d$ is never a spherical $1$-design (`1 < 2`). -/
theorem exists_not_isSphericalDesign (d : ℕ) :
    ∃ x : Fin 1 → UnitSphere d, ¬ IsSphericalDesign d 1 x := by
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  let u : UnitSphere d := ⟨e₀, mem_sphere_zero_iff_norm.mpr (by simp [e₀])⟩
  refine ⟨fun _ ↦ u, fun h ↦ ?_⟩
  rw [isSphericalDesign_iff] at h
  have hint0 : ∫ y, sphereEval (X (0 : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) ℝ) y
      ∂(sphereProbMeasure d) = 0 := by
    rw [sphereProbMeasure_def]
    have hcoe := integral_coe_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin (d + 1)))
    have hint_vec : Integrable (fun y : UnitSphere d ↦ (y : EuclideanSpace ℝ (Fin (d + 1))))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      continuous_subtypeVal.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hclm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).integral_comp_comm hint_vec
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0) hcoe
    simp only [PiLp.zero_apply] at h0
    have hproj : ∫ y : UnitSphere d, y.val 0
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
      exact hclm.trans h0
    have heval : (fun y : UnitSphere d ↦ sphereEval (X (0 : Fin (d + 1))) y) =
        fun y ↦ y.val 0 := by
      ext y; simp [sphereEval_apply]
    rwa [heval]
  have h1 := h.2 (X 0) (by simp [totalDegree_X])
  rw [hint0, Fin.sum_univ_one] at h1
  simp [sphereEval_apply, u, e₀] at h1

/-- **Even-Degree Delsarte–Goethals–Seidel Lower Bound**: for $k \ge 1$, any spherical
$(2 k)$-design on $S^d$ has at least $\binom{d + k}{d} + \binom{d + k - 1}{d}$ points. -/
theorem card_ge_choose_add_choose_of_even_design (d : ℕ) {k N : ℕ} (hk : 1 ≤ k)
    {x : Fin N → UnitSphere d} (hx : IsSphericalDesign d (2 * k) x) :
    (d + k).choose d + (d + k - 1).choose d ≤ N := by
  rw [isSphericalDesign_iff] at hx
  let Φ : (homogeneousSubmodule (Fin (d + 1)) ℝ k ×
      homogeneousSubmodule (Fin (d + 1)) ℝ (k - 1)) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun pq i ↦ sphereEval pq.1.val (x i) + sphereEval pq.2.val (x i)
      map_add' := fun a b ↦ by ext i; simp; ring
      map_smul' := fun c a ↦ by ext i; simp [Algebra.smul_def]; ring }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ h0
    have hp_hom : p.IsHomogeneous k := (mem_homogeneousSubmodule k p).mp hp
    have hq_hom : q.IsHomogeneous (k - 1) := (mem_homogeneousSubmodule (k - 1) q).mp hq
    have hdeg_p : p.totalDegree ≤ k := hp_hom.totalDegree_le
    have hdeg_q : q.totalDegree ≤ k - 1 := hq_hom.totalDegree_le
    have hdeg_sq : ((p + q) * (p + q)).totalDegree ≤ 2 * k := by
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (p + q).totalDegree ≤ k :=
        (totalDegree_add p q).trans (max_le hdeg_p (hdeg_q.trans (Nat.sub_le k 1)))
      omega
    have hint_zero : ∫ y, (sphereEval p y + sphereEval q y) ^ 2 ∂(sphereProbMeasure d) = 0 := by
      have heq_fn : (fun y : UnitSphere d ↦ (sphereEval p y + sphereEval q y) ^ 2) =
          fun y ↦ sphereEval ((p + q) * (p + q)) y := by
        ext y; simp [sq]
      rw [heq_fn, hx.2 ((p + q) * (p + q)) hdeg_sq]
      have hsum0 : ∑ i : Fin N, sphereEval ((p + q) * (p + q)) (x i) = 0 := by
        refine sum_eq_zero fun i _ ↦ ?_
        have hi : sphereEval p (x i) + sphereEval q (x i) = 0 := congrFun h0 i
        rw [map_mul, map_add, mul_apply, add_apply, hi, mul_zero]
      rw [hsum0, mul_zero]
    have hcont : Continuous (fun y : UnitSphere d ↦ (sphereEval p y + sphereEval q y) ^ 2) :=
      ((sphereEval p).continuous.add (sphereEval q).continuous).pow 2
    have hfn_zero : ∀ y : UnitSphere d, sphereEval p y + sphereEval q y = 0 := by
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun y ↦ sq_nonneg (sphereEval p y + sphereEval q y))
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint_zero
      have h_all := eq_zero_of_continuous_ae_eq_zero hcont hae
      exact fun y ↦ sq_eq_zero_iff.mp (h_all y)
    have hp_zero : sphereEval p = 0 := by
      ext y
      let y_neg : UnitSphere d := ⟨-(y : EuclideanSpace ℝ (Fin (d + 1))),
        mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.property])⟩
      have h1 := hfn_zero y
      have h2 := hfn_zero y_neg
      have hp_neg : sphereEval p y_neg = (-1 : ℝ) ^ k * sphereEval p y := by
        simp only [sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply]
        have hsmul : (fun i : Fin (d + 1) ↦ y_neg.val i) = (-1 : ℝ) • fun i ↦ y.val i := by
          ext i; simp [y_neg]
        rw [hsmul]
        exact hp_hom.eval_smul (-1 : ℝ) (fun i ↦ y.val i)
      have hq_neg : sphereEval q y_neg = (-1 : ℝ) ^ (k - 1) * sphereEval q y := by
        simp only [sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply]
        have hsmul : (fun i : Fin (d + 1) ↦ y_neg.val i) = (-1 : ℝ) • fun i ↦ y.val i := by
          ext i; simp [y_neg]
        rw [hsmul]
        exact hq_hom.eval_smul (-1 : ℝ) (fun i ↦ y.val i)
      have hsign : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        ring
      rw [hp_neg, hq_neg, hsign] at h2
      rcases neg_one_pow_eq_or ℝ (k - 1) with hs1 | hs2
      · rw [hs1] at h2; change sphereEval p y = 0; linarith
      · rw [hs2] at h2; change sphereEval p y = 0; linarith
    have hp0 : p = 0 := hp_hom.eq_zero_of_sphereEval_eq_zero hp_zero
    have hq_zero : sphereEval q = 0 := by
      ext y
      have h1 := hfn_zero y
      rw [hp0] at h1
      simpa using h1
    have hq0 : q = 0 := hq_hom.eq_zero_of_sphereEval_eq_zero hq_zero
    ext <;> simp [hp0, hq0]
  have hrank := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
    finrank_homogeneousSubmodule_eq_multichoose, finrank_homogeneousSubmodule_eq_multichoose,
    Fintype.card_fin, Nat.multichoose_eq, Nat.multichoose_eq] at hrank
  have h1_eq : (d + 1 + k - 1).choose k = (d + k).choose d := by
    rw [show d + 1 + k - 1 = d + k by omega]
    exact (Nat.choose_symm_add (a := d) (b := k)).symm
  have h2_eq : (d + 1 + (k - 1) - 1).choose (k - 1) = (d + k - 1).choose d := by
    rw [show d + 1 + (k - 1) - 1 = d + (k - 1) by omega,
      show d + k - 1 = d + (k - 1) by omega]
    exact (Nat.choose_symm_add (a := d) (b := k - 1)).symm
  rwa [h1_eq, h2_eq] at hrank

/-- **Asymptotic Spherical Design Lower Bound**: for every $d \in \mathbb{N}$, there exists
$c_d > 0$ such that every spherical $t$-design ($t \ge 1$) on $S^d$ has at least $c_d t^d$
points. -/
theorem exists_const_mul_pow_le_of_isSphericalDesign (d : ℕ) :
    ∃ c_d > 0, ∀ {t N : ℕ}, 1 ≤ t → ∀ x : Fin N → UnitSphere d,
      IsSphericalDesign d t x → c_d * (t : ℝ) ^ d ≤ (N : ℝ) := by
  refine ⟨1 / ((3 : ℝ) ^ d * (d.factorial : ℝ)), by positivity, ?_⟩
  intro t N ht x hx
  by_cases ht1 : t = 1
  · subst ht1
    have hN1 : 1 ≤ N := hx.one_le_card
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hden_ge : (1 : ℝ) ≤ (3 : ℝ) ^ d * (d.factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
      nlinarith
    simp only [Nat.cast_one, one_pow, mul_one]
    exact (div_le_one_of_le₀ hden_ge (by positivity)).trans hN_real
  · have hk_pos : 1 ≤ t / 2 := by omega
    have hsub : IsSphericalDesign d (2 * (t / 2)) x := hx.mono (Nat.mul_div_le t 2)
    have hdgs := card_ge_choose_add_choose_of_even_design d hk_pos hsub
    have hchoose_le : (d + t / 2).choose d ≤ N := le_trans (Nat.le_add_right _ _) hdgs
    have hfact_mul : d.factorial * (d + t / 2).choose d =
        ∏ j ∈ range d, (t / 2 + 1 + j) := by
      rw [add_comm d (t / 2), ← Nat.ascFactorial_eq_factorial_mul_choose,
        Nat.ascFactorial_eq_prod_range]
    have hprod_lb : (t / 2 + 1) ^ d ≤ ∏ j ∈ range d, (t / 2 + 1 + j) := by
      simpa using Finset.pow_card_le_prod (range d) (fun j ↦ t / 2 + 1 + j) (t / 2 + 1)
        fun j _ ↦ Nat.le_add_right _ _
    have ht_le : t ≤ 3 * (t / 2 + 1) := by omega
    have ht_pow : (t : ℝ) ^ d ≤ (3 : ℝ) ^ d * ((t / 2 + 1 : ℕ) : ℝ) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg t) (by exact_mod_cast ht_le) d
    have hN_mul : ((t / 2 + 1 : ℕ) : ℝ) ^ d ≤ (d.factorial : ℝ) * (N : ℝ) := by
      have hnat : (t / 2 + 1) ^ d ≤ d.factorial * N :=
        hprod_lb.trans (hfact_mul ▸ Nat.mul_le_mul_left d.factorial hchoose_le)
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < (3 : ℝ) ^ d * (d.factorial : ℝ) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden_pos]
    calc (t : ℝ) ^ d ≤ (3 : ℝ) ^ d * ((t / 2 + 1 : ℕ) : ℝ) ^ d := ht_pow
      _ ≤ (3 : ℝ) ^ d * ((d.factorial : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hN_mul (by positivity)
      _ = (N : ℝ) * ((3 : ℝ) ^ d * (d.factorial : ℝ)) := by ring

/-! ### 3. Zero-Mean Polynomial Hilbert Space $\mathcal{P}_t$ and Riesz Reproducing Kernel $G_x$ -/

/-- Space of continuous functions on $S^d$ represented by algebraic polynomials of total degree at
most $t$. -/
def unitSpherePolySubmodule (d t : ℕ) : Submodule ℝ C(UnitSphere d, ℝ) :=
  (restrictTotalDegree (Fin (d + 1)) ℝ t).map sphereEval.toLinearMap

/-- Definitional unfolding of `Quadrature.unitSpherePolySubmodule`. -/
theorem unitSpherePolySubmodule_def (d t : ℕ) :
    unitSpherePolySubmodule d t =
      (restrictTotalDegree (Fin (d + 1)) ℝ t).map sphereEval.toLinearMap := by
  rfl

/-- Membership in `unitSpherePolySubmodule d t` via restriction of polynomials of degree $\le t$. -/
@[simp, grind =]
theorem mem_unitSpherePolySubmodule_iff {d t : ℕ} {f : C(UnitSphere d, ℝ)} :
    f ∈ unitSpherePolySubmodule d t ↔
      ∃ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ t ∧ sphereEval P = f := by
  simp [unitSpherePolySubmodule_def, mem_restrictTotalDegree]

/-- Finite-dimensionality of the spherical polynomial space $\mathrm{Pol}_t(S^d)$. -/
instance instFiniteDimensionalSpherePolySubmodule (d t : ℕ) :
    FiniteDimensional ℝ (unitSpherePolySubmodule d t) := by
  rw [unitSpherePolySubmodule_def]
  infer_instance

/-- Continuous linear integration functional $f \mapsto \int_{S^d} f(x)\,d\mu_d(x)$ on
$C(S^d, \mathbb{R})$. -/
def sphereMeanLinearMap (d : ℕ) : C(UnitSphere d, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂(sphereProbMeasure d)
  map_add' f g := integral_add
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c f := by simp [integral_const_mul]

/-- Evaluation of `Quadrature.sphereMeanLinearMap` as the spherical integral. -/
@[simp, grind =]
theorem sphereMeanLinearMap_apply (d : ℕ) (f : C(UnitSphere d, ℝ)) :
    sphereMeanLinearMap d f = ∫ x, f x ∂(sphereProbMeasure d) := by
  rfl

/-- Zero-mean polynomial subspace $\mathcal{P}_t = \{P \in \mathrm{Pol}_t(S^d) \mid
\int_{S^d} P\,d\mu_d = 0\}$. -/
def zeroMeanSpherePoly (d t : ℕ) : Submodule ℝ C(UnitSphere d, ℝ) :=
  unitSpherePolySubmodule d t ⊓ LinearMap.ker (sphereMeanLinearMap d)

/-- Definitional unfolding of `Quadrature.zeroMeanSpherePoly`. -/
theorem zeroMeanSpherePoly_def (d t : ℕ) :
    zeroMeanSpherePoly d t =
      unitSpherePolySubmodule d t ⊓ LinearMap.ker (sphereMeanLinearMap d) := by
  rfl

/-- Membership in $\mathcal{P}_t$: spherical polynomial of degree $\le t$ with zero mean. -/
@[simp, grind =]
theorem mem_zeroMeanSpherePoly_iff {d t : ℕ} {f : C(UnitSphere d, ℝ)} :
    f ∈ zeroMeanSpherePoly d t ↔
      f ∈ unitSpherePolySubmodule d t ∧ ∫ x, f x ∂(sphereProbMeasure d) = 0 := by
  rfl

/-- Finite-dimensionality of the zero-mean polynomial subspace $\mathcal{P}_t$. -/
instance instFiniteDimensionalZeroMeanSpherePoly (d t : ℕ) :
    FiniteDimensional ℝ (zeroMeanSpherePoly d t) := by
  rw [zeroMeanSpherePoly_def]
  infer_instance

/-- `L²(sphereProbMeasure d)` Hilbert subspace embedding of $\mathcal{P}_t$. -/
def zeroMeanSpherePolyLp (d t : ℕ) : Submodule ℝ (Lp ℝ 2 (sphereProbMeasure d)) :=
  (zeroMeanSpherePoly d t).map (ContinuousMap.toLp 2 (sphereProbMeasure d) ℝ).toLinearMap

/-- Definitional unfolding of `Quadrature.zeroMeanSpherePolyLp`. -/
theorem zeroMeanSpherePolyLp_def (d t : ℕ) :
    zeroMeanSpherePolyLp d t =
      (zeroMeanSpherePoly d t).map (ContinuousMap.toLp 2 (sphereProbMeasure d) ℝ).toLinearMap := by
  rfl

/-- Linear isomorphism between $\mathcal{P}_t \subset C(S^d, \mathbb{R})$ and its
`L²(sphereProbMeasure d)` image. -/
def zeroMeanSpherePolyEquivLp (d t : ℕ) :
    zeroMeanSpherePoly d t ≃ₗ[ℝ] zeroMeanSpherePolyLp d t :=
  Submodule.equivMapOfInjective _
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereProbMeasure d)) _

/-- Coercion formula for `Quadrature.zeroMeanSpherePolyEquivLp`. -/
@[simp, grind =]
theorem coe_zeroMeanSpherePolyEquivLp_apply (d t : ℕ) (P : zeroMeanSpherePoly d t) :
    (zeroMeanSpherePolyEquivLp d t P : Lp ℝ 2 (sphereProbMeasure d)) =
      ContinuousMap.toLp 2 (sphereProbMeasure d) ℝ P.val := by
  rfl

/-- Finite-dimensionality of the $L^2(\mu_d)$ embedding `zeroMeanSpherePolyLp d t`. -/
instance instFiniteDimensionalZeroMeanSpherePolyLp (d t : ℕ) :
    FiniteDimensional ℝ (zeroMeanSpherePolyLp d t) :=
  Module.Finite.equiv (zeroMeanSpherePolyEquivLp d t)

/-- Completeness of `zeroMeanSpherePolyLp d t` as a finite-dimensional real subspace. -/
instance instCompleteSpaceZeroMeanSpherePolyLp (d t : ℕ) :
    CompleteSpace (zeroMeanSpherePolyLp d t) :=
  FiniteDimensional.completeSpace ℝ _

private lemma inner_toLp_eq_integral {d : ℕ} (f g : C(UnitSphere d, ℝ)) :
    ⟪ContinuousMap.toLp 2 (sphereProbMeasure d) ℝ f,
      ContinuousMap.toLp 2 (sphereProbMeasure d) ℝ g⟫ =
      ∫ u, f u * g u ∂(sphereProbMeasure d) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (sphereProbMeasure d),
    g.coeFn_toAEEqFun (sphereProbMeasure d)] with u h₁ h₂
  simp [h₁, h₂, mul_comm]

/-- Integral representation of the $L^2(\mu_d)$ inner product on `zeroMeanSpherePolyLp d t`. -/
theorem inner_zeroMeanSpherePolyLp_eq_integral (d t : ℕ) (P Q : zeroMeanSpherePolyLp d t) :
    ⟪P, Q⟫ =
      ∫ x, ((zeroMeanSpherePolyEquivLp d t).symm P).val x *
        ((zeroMeanSpherePolyEquivLp d t).symm Q).val x ∂(sphereProbMeasure d) := by
  have hP : (P : Lp ℝ 2 (sphereProbMeasure d)) =
      ContinuousMap.toLp 2 (sphereProbMeasure d) ℝ
        ((zeroMeanSpherePolyEquivLp d t).symm P).val := by
    have h := coe_zeroMeanSpherePolyEquivLp_apply d t ((zeroMeanSpherePolyEquivLp d t).symm P)
    rwa [LinearEquiv.apply_symm_apply] at h
  have hQ : (Q : Lp ℝ 2 (sphereProbMeasure d)) =
      ContinuousMap.toLp 2 (sphereProbMeasure d) ℝ
        ((zeroMeanSpherePolyEquivLp d t).symm Q).val := by
    have h := coe_zeroMeanSpherePolyEquivLp_apply d t ((zeroMeanSpherePolyEquivLp d t).symm Q)
    rwa [LinearEquiv.apply_symm_apply] at h
  rw [Submodule.coe_inner, hP, hQ]
  exact inner_toLp_eq_integral _ _

/-- Point evaluation functional $Q \mapsto Q(x)$ on `zeroMeanSpherePolyLp d t`. -/
def zeroMeanEvalCLM (d t : ℕ) (x : UnitSphere d) : zeroMeanSpherePolyLp d t →L[ℝ] ℝ :=
  (((ContinuousMap.evalCLM ℝ x).toLinearMap.comp (zeroMeanSpherePoly d t).subtype).comp
    (zeroMeanSpherePolyEquivLp d t).symm.toLinearMap).toContinuousLinearMap

/-- Point-evaluation formula for `Quadrature.zeroMeanEvalCLM`. -/
@[simp, grind =]
theorem zeroMeanEvalCLM_apply (d t : ℕ) (x : UnitSphere d) (Q : zeroMeanSpherePolyLp d t) :
    zeroMeanEvalCLM d t x Q = ((zeroMeanSpherePolyEquivLp d t).symm Q).val x := by
  rfl

/-- Riesz reproducing element $G_x \in \mathcal{P}_t \subset L^2(\mu_d)$ satisfying
$\langle Q, G_x \rangle = Q(x)$ for every $Q \in \mathcal{P}_t$. -/
def reproducingPolyLp (d t : ℕ) (x : UnitSphere d) : zeroMeanSpherePolyLp d t :=
  (InnerProductSpace.toDual ℝ (zeroMeanSpherePolyLp d t)).symm (zeroMeanEvalCLM d t x)

/-- Definitional unfolding of `Quadrature.reproducingPolyLp`. -/
theorem reproducingPolyLp_def (d t : ℕ) (x : UnitSphere d) :
    reproducingPolyLp d t x =
      (InnerProductSpace.toDual ℝ (zeroMeanSpherePolyLp d t)).symm (zeroMeanEvalCLM d t x) := by
  rfl

/-- Continuous-function realization $G_x \in \mathcal{P}_t$ of `reproducingPolyLp d t x`. -/
def reproducingPoly (d t : ℕ) (x : UnitSphere d) : zeroMeanSpherePoly d t :=
  (zeroMeanSpherePolyEquivLp d t).symm (reproducingPolyLp d t x)

/-- Definitional unfolding of `Quadrature.reproducingPoly`. -/
theorem reproducingPoly_def (d t : ℕ) (x : UnitSphere d) :
    reproducingPoly d t x = (zeroMeanSpherePolyEquivLp d t).symm (reproducingPolyLp d t x) := by
  rfl

/-- Reproducing identity $\langle Q, G_x \rangle = Q(x)$ in `zeroMeanSpherePolyLp d t`. -/
@[grind =]
theorem inner_reproducingPolyLp (d t : ℕ) (x : UnitSphere d) (Q : zeroMeanSpherePolyLp d t) :
    ⟪Q, reproducingPolyLp d t x⟫ = ((zeroMeanSpherePolyEquivLp d t).symm Q).val x := by
  rw [real_inner_comm, reproducingPolyLp_def, InnerProductSpace.toDual_symm_apply,
    zeroMeanEvalCLM_apply]

/-- Ambient $L^2(\mu_d)$ reproducing identity after `Submodule.coe_inner` normalization. -/
@[simp, grind =]
theorem inner_coe_reproducingPolyLp (d t : ℕ) (x : UnitSphere d)
    (Q : zeroMeanSpherePolyLp d t) :
    ⟪(Q : Lp ℝ 2 (sphereProbMeasure d)),
      (reproducingPolyLp d t x : Lp ℝ 2 (sphereProbMeasure d))⟫ =
      ((zeroMeanSpherePolyEquivLp d t).symm Q).val x := by
  rw [← Submodule.coe_inner, inner_reproducingPolyLp]

/-- Continuity of the reproducing-kernel map $x \mapsto G_x$ from $S^d$ into $\mathcal{P}_t$. -/
theorem continuous_reproducingPolyLp (d t : ℕ) : Continuous (reproducingPolyLp d t) := by
  obtain ⟨b⟩ : Nonempty
      (OrthonormalBasis (Fin (Module.finrank ℝ (zeroMeanSpherePolyLp d t))) ℝ
        (zeroMeanSpherePolyLp d t)) := ⟨stdOrthonormalBasis ℝ _⟩
  have heq : reproducingPolyLp d t = fun x ↦
      ∑ k, ((zeroMeanSpherePolyEquivLp d t).symm (b k)).val x • b k := by
    ext1 x
    symm
    have hrepr := b.sum_repr (reproducingPolyLp d t x)
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hrepr
    rw [b.repr_apply_apply, inner_reproducingPolyLp]
  rw [heq]
  suffices ∀ s : Finset (Fin (Module.finrank ℝ (zeroMeanSpherePolyLp d t))),
      Continuous (fun x ↦ ∑ k ∈ s, ((zeroMeanSpherePolyEquivLp d t).symm (b k)).val x • b k) from
    this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert k s hk ih =>
    simp_rw [sum_insert hk]
    exact (((zeroMeanSpherePolyEquivLp d t).symm (b k)).val.continuous.smul continuous_const).add ih

/-- **Reproducing Kernel Characterization of Spherical $t$-Designs**: for $N \ge 1$, a point
configuration $x : \mathrm{Fin}\,N \to S^d$ is a spherical $t$-design if and only if
$\sum_{i=1}^N G_{x_i} = 0$ in $\mathcal{P}_t$. -/
theorem isSphericalDesign_iff_sum_reproducingPolyLp_eq_zero (d t : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → UnitSphere d) :
    IsSphericalDesign d t x ↔ ∑ i : Fin N, reproducingPolyLp d t (x i) = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hx
    rw [isSphericalDesign_iff] at hx
    apply ext_inner_left ℝ
    intro Q
    rw [inner_zero_right, inner_sum]
    set qC : zeroMeanSpherePoly d t := (zeroMeanSpherePolyEquivLp d t).symm Q
    have hqC_mem : qC.val ∈ zeroMeanSpherePoly d t := qC.property
    rw [mem_zeroMeanSpherePoly_iff] at hqC_mem
    obtain ⟨P, hP_deg, hP_eq⟩ := mem_unitSpherePolySubmodule_iff.mp hqC_mem.1
    have hdes := hx.2 P hP_deg
    rw [hP_eq, hqC_mem.2] at hdes
    have hsum_eval : ∑ i : Fin N, qC.val (x i) = 0 :=
      (mul_eq_zero.mp hdes.symm).resolve_left (inv_ne_zero hN_ne)
    have hcongr : (∑ i : Fin N, ⟪Q, reproducingPolyLp d t (x i)⟫) = ∑ i : Fin N, qC.val (x i) :=
      sum_congr rfl fun i _ ↦ inner_reproducingPolyLp d t (x i) Q
    rw [hcongr]
    exact hsum_eval
  · intro hsum
    rw [isSphericalDesign_iff]
    refine ⟨hN, fun P hP_deg ↦ ?_⟩
    set c : ℝ := ∫ y, sphereEval P y ∂(sphereProbMeasure d)
    let Q₀ : C(UnitSphere d, ℝ) := sphereEval (P + C (-c))
    have hQ₀_mem : Q₀ ∈ zeroMeanSpherePoly d t := by
      rw [mem_zeroMeanSpherePoly_iff]
      refine ⟨mem_unitSpherePolySubmodule_iff.mpr ⟨P + C (-c), ?_, rfl⟩, ?_⟩
      · refine (totalDegree_add P (C (-c))).trans (max_le hP_deg ?_)
        rw [totalDegree_C]; exact Nat.zero_le t
      · have hintP : Integrable (sphereEval P) (sphereProbMeasure d) :=
          (sphereEval P).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hsub_fn : (fun y : UnitSphere d ↦ Q₀ y) = fun y ↦ sphereEval P y - c := by
          ext y
          simp [Q₀, sub_eq_add_neg]
        rw [hsub_fn, integral_sub hintP (integrable_const c), integral_const]
        simp [c]
    let Q_lp : zeroMeanSpherePolyLp d t := zeroMeanSpherePolyEquivLp d t ⟨Q₀, hQ₀_mem⟩
    have hinner0 : ⟪Q_lp, ∑ i : Fin N, reproducingPolyLp d t (x i)⟫ = 0 := by
      rw [hsum, inner_zero_right]
    rw [inner_sum] at hinner0
    have hsum_Q : ∑ i : Fin N, (sphereEval P (x i) - c) = 0 := by
      have hcongr : (∑ i : Fin N, ⟪Q_lp, reproducingPolyLp d t (x i)⟫) =
          ∑ i : Fin N, (sphereEval P (x i) - c) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [inner_reproducingPolyLp]
        have hsymm : (zeroMeanSpherePolyEquivLp d t).symm Q_lp = ⟨Q₀, hQ₀_mem⟩ :=
          (zeroMeanSpherePolyEquivLp d t).symm_apply_apply ⟨Q₀, hQ₀_mem⟩
        rw [hsymm]
        simp [Q₀, sub_eq_add_neg]
      rwa [← hcongr]
    rw [sum_sub_distrib, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_Q
    have hsum_eq : ∑ i : Fin N, sphereEval P (x i) = (N : ℝ) * c := sub_eq_zero.mp hsum_Q
    rw [hsum_eq, inv_mul_cancel_left₀ hN_ne]

end Quadrature

end
