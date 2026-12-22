module

public import PaperLib.Probability.GaussianComparison.SimplexConjectures
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Unconditional Low-Dimensional Cases of the Regular Simplex Conjectures

Proves the full rigidity form of the Simplex Spherical Order conjecture and all its consequences
(Spherical Cap Covering, One-Sided Gaussian Maximum, Simplex Mean Width, and Weak Simplex
conjectures) unconditionally in dimensions `n = 2` and `n = 3` under standard Lean axioms,
together with the explicit non-regular triangle witness on the unit circle `S¹ ⊂ ℝ²`.

## Main declarations

- Dimension `n = 2`:
  `ProbabilityTheory.isRegularSphericalSimplex_finTwo_iff`,
  `ProbabilityTheory.sphereMaxInner_finTwo_of_isRegular`,
  `ProbabilityTheory.sphereMaxInner_finTwo_of_not_isRegular`,
  `ProbabilityTheory.uniformSphereMeasure_sphereMaxInner_finTwo_of_isRegular`,
  `ProbabilityTheory.uniformSphereMeasure_sphereMaxInner_finTwo_of_not_isRegular`,
  `ProbabilityTheory.simplexSphericalOrderConjecture_two`,
  `ProbabilityTheory.simplexSphericalOrderRigidityConjecture_two`,
  `ProbabilityTheory.sphericalCapCoveringConjecture_two`,
  `ProbabilityTheory.oneSidedGaussianMaxConjecture_two`,
  `ProbabilityTheory.simplexMeanWidthConjecture_two`,
  `ProbabilityTheory.weakSimplexConjecture_two`
- Dimension `n = 3`:
  `ProbabilityTheory.uniformSphereMeasure_closedSphericalCap_finTwo`,
  `ProbabilityTheory.disjoint_closedSphericalCap_of_isRegularSphericalSimplex_finThree`,
  `ProbabilityTheory.sphericalCapCoveringConjecture_three`,
  `ProbabilityTheory.simplexSphericalOrderConjecture_three`,
  `ProbabilityTheory.simplexSphericalOrderRigidityConjecture_three`,
  `ProbabilityTheory.oneSidedGaussianMaxConjecture_three`,
  `ProbabilityTheory.simplexMeanWidthConjecture_three`,
  `ProbabilityTheory.weakSimplexConjecture_three`
- Concrete non-regular triangle witness on `S¹`:
  `ProbabilityTheory.nonregularTriangleVertices`,
  `ProbabilityTheory.nonregularTriangleVertices_def`,
  `ProbabilityTheory.coe_nonregularTriangleVertices_apply`,
  `ProbabilityTheory.not_isRegularSphericalSimplex_nonregularTriangleVertices`,
  `ProbabilityTheory.uniformSphereMeasure_sphereMaxInner_nonregularTriangleVertices_half`,
  `ProbabilityTheory.uniformSphereMeasure_sphereMaxInner_regular_finThree_half`,
  `ProbabilityTheory.integral_sphereMaxInner_nonregularTriangleVertices`,
  `ProbabilityTheory.integral_sphereMaxInner_regular_finThree`,
  `ProbabilityTheory.nonregular_triangle_witness`

## References

* Jiashun Jin, Zheng Tracy Ke, Jingming Wang, *Applications of Royen's Gaussian Correlation
  Inequality in high-dimensional testing*, arXiv:2610.15188 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Real
open InnerProductGeometry (IsRegularSphericalSimplex)
open TauCeti.Probability (uniformSphereMeasure)
open scoped BigOperators ENNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Dimension `n = 2` -/

section DimTwo

private lemma unit_sphere_finOne_eq_or_eq_neg
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : x = y ∨ x = -y := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  exact (TauCeti.eq_or_eq_neg_of_norm_eq_of_finrank_eq_one hdim
    ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere y).symm)).imp
    Subtype.ext Subtype.ext

/-- A pair of unit vectors in `EuclideanSpace ℝ (Fin 1)` forms a regular spherical `2`-simplex
iff its two vertices are antipodal (`v 1 = -v 0`). -/
theorem isRegularSphericalSimplex_finTwo_iff
    (v : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    IsRegularSphericalSimplex (fun i ↦ (v i : EuclideanSpace ℝ (Fin 1))) ↔ v 1 = -v 0 := by
  rw [InnerProductGeometry.isRegularSphericalSimplex_iff]
  refine ⟨fun ⟨_, hinner⟩ ↦ ?_, fun hv ↦ ⟨fun i ↦ norm_eq_of_mem_sphere (v i), fun i j hij ↦ ?_⟩⟩
  · rcases unit_sphere_finOne_eq_or_eq_neg (v 1) (v 0) with h | h
    · exfalso
      have h01 := hinner 1 0 (by decide)
      rw [h, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v 0), Fintype.card_fin] at h01
      norm_num at h01
    · exact h
  · rw [Fintype.card_fin]
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      simp [hv, inner_neg_left, inner_neg_right] <;> norm_num

/-- On `S⁰ ⊂ ℝ¹`, every regular spherical `2`-simplex has `sphereMaxInner v u = 1` identically. -/
theorem sphereMaxInner_finTwo_of_isRegular
    {v : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1}
    (hv : IsRegularSphericalSimplex (fun i ↦ (v i : EuclideanSpace ℝ (Fin 1))))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : sphereMaxInner v u = 1 := by
  refine le_antisymm (sphereMaxInner_le_one v u) ?_
  have h := hv.inv_sub_one_le_sphereMaxInner (by decide) (by simp) u
  norm_num at h
  exact h

/-- On `S⁰ ⊂ ℝ¹`, a non-regular pair satisfies `v 1 = v 0`, so `sphereMaxInner v u` equals
`⟪(u : EuclideanSpace ℝ (Fin 1)), (v 0 : EuclideanSpace ℝ (Fin 1))⟫`. -/
theorem sphereMaxInner_finTwo_of_not_isRegular
    {v : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1}
    (hv : ¬ IsRegularSphericalSimplex (fun i ↦ (v i : EuclideanSpace ℝ (Fin 1))))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    sphereMaxInner v u =
      ⟪(u : EuclideanSpace ℝ (Fin 1)), (v 0 : EuclideanSpace ℝ (Fin 1))⟫ := by
  have hv_eq : v 1 = v 0 := (unit_sphere_finOne_eq_or_eq_neg (v 1) (v 0)).resolve_right
    (fun h ↦ hv ((isRegularSphericalSimplex_finTwo_iff v).2 h))
  refine le_antisymm ((sphereMaxInner_le_iff v u _).2 fun i ↦ ?_)
    ((le_sphereMaxInner_iff v u _).2 ⟨0, le_rfl⟩)
  fin_cases i
  · exact le_rfl
  · dsimp; rw [hv_eq]

/-- Exact CDF of `sphereMaxInner v` on `S⁰` when `v` is a regular spherical `2`-simplex. -/
theorem uniformSphereMeasure_sphereMaxInner_finTwo_of_isRegular
    {v : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1}
    (hv : IsRegularSphericalSimplex (fun i ↦ (v i : EuclideanSpace ℝ (Fin 1)))) (x : ℝ) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {u | sphereMaxInner v u ≤ x} =
      if x < 1 then 0 else 1 := by
  split_ifs with hx
  · rw [show {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 | sphereMaxInner v u ≤ x} = ∅
      from Set.eq_empty_iff_forall_notMem.2 fun u hu ↦ by
        rw [Set.mem_ofPred_eq, sphereMaxInner_finTwo_of_isRegular hv u] at hu; linarith,
      measure_empty]
  · rw [show {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 | sphereMaxInner v u ≤ x} =
      Set.univ from Set.eq_univ_iff_forall.2 fun u ↦ by
        rw [Set.mem_ofPred_eq, sphereMaxInner_finTwo_of_isRegular hv u]; linarith,
      measure_univ]

/-- Exact CDF of `sphereMaxInner v` on `S⁰` when `v` is not a regular spherical `2`-simplex. -/
theorem uniformSphereMeasure_sphereMaxInner_finTwo_of_not_isRegular
    {v : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1}
    (hv : ¬ IsRegularSphericalSimplex (fun i ↦ (v i : EuclideanSpace ℝ (Fin 1)))) (x : ℝ) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {u | sphereMaxInner v u ≤ x} =
      if x < -1 then 0 else if x < 1 then (1 / 2 : ℝ≥0∞) else 1 := by
  have hv0_norm : ⟪(v 0 : EuclideanSpace ℝ (Fin 1)), (v 0 : EuclideanSpace ℝ (Fin 1))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v 0), one_pow]
  have hne : -v 0 ≠ v 0 := fun h ↦ by
    have h0 := congrArg
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
        ⟪(z : EuclideanSpace ℝ (Fin 1)), (v 0 : EuclideanSpace ℝ (Fin 1))⟫) h
    simp only [coe_neg_sphere, inner_neg_left, hv0_norm] at h0
    linarith
  have hval (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
      sphereMaxInner v u = if u = v 0 then 1 else -1 := by
    rw [sphereMaxInner_finTwo_of_not_isRegular hv u]
    rcases unit_sphere_finOne_eq_or_eq_neg u (v 0) with rfl | rfl
    · simp
    · simp [hne, inner_neg_left]
  split_ifs with hx1 hx2
  · rw [show {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 | sphereMaxInner v u ≤ x} = ∅
      from Set.eq_empty_iff_forall_notMem.2 fun u hu ↦ by
        rw [Set.mem_ofPred_eq, hval u] at hu; split_ifs at hu <;> linarith,
      measure_empty]
  · have hset : {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 | sphereMaxInner v u ≤ x} =
        {-v 0} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hval u]
      rcases unit_sphere_finOne_eq_or_eq_neg u (v 0) with rfl | rfl
      · simp [not_le_of_gt hx2, hne.symm]
      · simp only [hne, ↓reduceIte, iff_true]
        linarith
    rw [hset, TauCeti.Probability.uniformSphereMeasure_singleton_of_finrank_eq_one (by simp) (-v 0)]
  · rw [show {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 | sphereMaxInner v u ≤ x} =
      Set.univ from Set.eq_univ_iff_forall.2 fun u ↦ by
        rw [Set.mem_ofPred_eq, hval u]; split_ifs <;> linarith,
      measure_univ]

/-- The Simplex Spherical Order conjecture holds unconditionally for `n = 2`. -/
theorem simplexSphericalOrderConjecture_two : SimplexSphericalOrderConjecture 2 := by
  intro _ v vStar hvStar x
  change uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {u | sphereMaxInner vStar u ≤ x} ≤
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {u | sphereMaxInner v u ≤ x}
  rw [uniformSphereMeasure_sphereMaxInner_finTwo_of_isRegular hvStar x]
  split_ifs with hx
  · exact zero_le
  · rw [show {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 | sphereMaxInner v u ≤ x} =
      Set.univ from Set.eq_univ_iff_forall.2 fun u ↦
        (sphereMaxInner_le_one v u).trans (not_lt.1 hx),
      measure_univ]

/-- The full rigidity form of the Simplex Spherical Order conjecture holds unconditionally
for `n = 2`. -/
theorem simplexSphericalOrderRigidityConjecture_two :
    SimplexSphericalOrderRigidityConjecture 2 := by
  intro _ v vStar hvStar
  refine ⟨simplexSphericalOrderConjecture_two (by decide) v vStar hvStar, ?_⟩
  constructor
  · intro heq; by_contra hnot
    have h0 := heq 0
    change uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {u | sphereMaxInner v u ≤ 0} =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) {u | sphereMaxInner vStar u ≤ 0} at h0
    rw [uniformSphereMeasure_sphereMaxInner_finTwo_of_not_isRegular hnot 0,
      uniformSphereMeasure_sphereMaxInner_finTwo_of_isRegular hvStar 0] at h0
    norm_num at h0
  · intro hv x
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ (Set.Iic x))
      (map_sphereMaxInner_eq_of_isRegularSphericalSimplex hv hvStar)
    rwa [Measure.map_apply (measurable_sphereMaxInner v) measurableSet_Iic,
      Measure.map_apply (measurable_sphereMaxInner vStar) measurableSet_Iic] at hmap

/-- The Spherical Cap Covering conjecture holds unconditionally for `n = 2`. -/
theorem sphericalCapCoveringConjecture_two : SphericalCapCoveringConjecture 2 :=
  (sphericalCapCoveringConjecture_iff_simplexSphericalOrderConjecture 2).2
    simplexSphericalOrderConjecture_two

/-- The One-Sided Gaussian Maximum conjecture holds unconditionally for `n = 2`. -/
theorem oneSidedGaussianMaxConjecture_two : OneSidedGaussianMaxConjecture 2 :=
  simplexSphericalOrderConjecture_two.oneSidedGaussianMax

/-- The Simplex Mean Width conjecture holds unconditionally for `n = 2`. -/
theorem simplexMeanWidthConjecture_two : SimplexMeanWidthConjecture 2 :=
  simplexSphericalOrderConjecture_two.simplexMeanWidth

/-- The Weak Simplex conjecture holds unconditionally for `n = 2`. -/
theorem weakSimplexConjecture_two : WeakSimplexConjecture 2 :=
  simplexSphericalOrderConjecture_two.weakSimplex

end DimTwo

/-! ### 2. Dimension `n = 3` -/

section DimThree

/-- On `S¹ ⊂ ℝ²`, every closed spherical cap of height `t` centered at a unit vector `w` has
uniform sphere measure `ENNReal.ofReal (Real.arccos t / Real.pi)`. -/
theorem uniformSphereMeasure_closedSphericalCap_finTwo
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
        (Metric.closedSphericalCap (w : EuclideanSpace ℝ (Fin 2)) t) =
      ENNReal.ofReal (Real.arccos t / Real.pi) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rcases le_or_gt t (-1) with ht1 | ht1
  · rw [Metric.closedSphericalCap_eq_univ_of_le_neg_one w ht1, measure_univ,
      Real.arccos_of_le_neg_one ht1, div_self Real.pi_ne_zero, ENNReal.ofReal_one]
  · rcases lt_or_ge 1 t with ht2 | ht2
    · rw [Metric.closedSphericalCap_eq_empty_of_one_lt w ht2, measure_empty,
        Real.arccos_of_one_le ht2.le, zero_div, ENNReal.ofReal_zero]
    · obtain ⟨α, rfl⟩ := TauCeti.circleSphereHomeomorph.surjective w
      let h := TauCeti.circleSphereHomeomorph
      let S₀ : Set (AddCircle (2 * Real.pi)) := {θ | t ≤ Real.cos_periodic.lift θ}
      have hpre_eq : (α + ·) ⁻¹' (h ⁻¹' Metric.closedSphericalCap (h α : _) t) = S₀ := by
        ext β
        simp only [Set.mem_preimage, Metric.mem_closedSphericalCap, S₀, Set.mem_ofPred_eq]
        rw [real_inner_comm, TauCeti.inner_circleSphereHomeomorph, add_sub_cancel_left]
      have hS₀_meas : MeasurableSet S₀ := by
        rw [← hpre_eq]
        exact ((Metric.isClosed_closedSphericalCap _ _).preimage
          (h.continuous.comp (continuous_const_add α))).measurableSet
      have hhaar : AddCircle.haarAddCircle (h ⁻¹' Metric.closedSphericalCap (h α : _) t) =
          AddCircle.haarAddCircle S₀ := by
        rw [← hpre_eq, measure_preimage_add]
      have hvol : (volume : Measure (AddCircle (2 * Real.pi))) S₀ =
          ENNReal.ofReal (2 * Real.arccos t) := by
        have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
        rw [← hmp.measure_preimage hS₀_meas.nullMeasurableSet,
          Measure.restrict_apply' measurableSet_Ioc,
          show -Real.pi + 2 * Real.pi = Real.pi by ring]
        let a := Real.arccos t
        have ha_nonneg : 0 ≤ a := Real.arccos_nonneg t
        have ha_lt_pi : a < Real.pi := Real.arccos_lt_pi.2 ht1
        have hcos_a : Real.cos a = t := Real.cos_arccos ht1.le ht2
        have hset : ((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' S₀ ∩ Set.Ioc (-Real.pi) Real.pi =
            Set.Icc (-a) a := by
          ext θ
          simp only [Set.mem_inter_iff, Set.mem_preimage, S₀, Set.mem_ofPred_eq,
            Function.Periodic.lift_coe, Set.mem_Ioc, Set.mem_Icc]
          refine ⟨fun ⟨hcos, hlo, hhi⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
          · have habs_le_pi : |θ| ≤ Real.pi := abs_le.2 ⟨hlo.le, hhi⟩
            have hcos_abs : t ≤ Real.cos |θ| := by rwa [Real.cos_abs]
            have harc := Real.arccos_le_arccos hcos_abs
            rw [Real.arccos_cos (abs_nonneg θ) habs_le_pi] at harc
            exact abs_le.1 harc
          · refine ⟨?_, by linarith, by linarith⟩
            rw [← Real.cos_abs θ, ← hcos_a]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) ha_lt_pi.le
              (abs_le.2 ⟨hlo, hhi⟩)
        rw [hset, Real.volume_Icc, show a - -a = 2 * a by ring]
      rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
        Measure.map_apply h.continuous.measurable
          (Metric.isClosed_closedSphericalCap _ _).measurableSet, hhaar]
      have hsmul := congrArg (fun μ : Measure (AddCircle (2 * Real.pi)) ↦ μ S₀)
        (AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi))
      rw [hvol, smul_apply, smul_eq_mul] at hsmul
      have hpi_ne : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
        ENNReal.ofReal_pos.2 Real.two_pi_pos |>.ne'
      have hdiv : AddCircle.haarAddCircle S₀ =
          ENNReal.ofReal (2 * Real.arccos t) / ENNReal.ofReal (2 * Real.pi) :=
        (ENNReal.eq_div_iff hpi_ne ENNReal.ofReal_ne_top).2 (by simpa [mul_comm] using hsmul.symm)
      rw [hdiv, ← ENNReal.ofReal_div_of_pos Real.two_pi_pos,
        show 2 * Real.arccos t / (2 * Real.pi) = Real.arccos t / Real.pi by ring]

/-- For a regular spherical `3`-simplex `vStar` on `S¹` and `1 / 2 < t`, the closed spherical caps
centered at the vertices of `vStar` are pairwise disjoint. -/
theorem disjoint_closedSphericalCap_of_isRegularSphericalSimplex_finThree
    {vStar : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hvStar : IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin 2))))
    {t : ℝ} (ht : 1 / 2 < t) :
    Pairwise fun i j ↦
      Disjoint (Metric.closedSphericalCap (vStar i : EuclideanSpace ℝ (Fin 2)) t)
        (Metric.closedSphericalCap (vStar j : EuclideanSpace ℝ (Fin 2)) t) := by
  intro i j hij
  refine Metric.disjoint_closedSphericalCap (by linarith) ?_
  have hij' := (InnerProductGeometry.isRegularSphericalSimplex_iff.1 hvStar).2 i j hij
  rw [Fintype.card_fin] at hij'
  nlinarith

/-- The Spherical Cap Covering conjecture holds unconditionally for `n = 3`. -/
theorem sphericalCapCoveringConjecture_three : SphericalCapCoveringConjecture 3 := by
  intro _ v vStar hvStar t _
  rcases le_or_gt t (1 / 2) with ht | ht
  · have huniv := hvStar.iUnion_closedSphericalCap_eq_univ (t := t) (by decide) (by simp)
      (by norm_num; exact ht)
    rw [huniv]
    exact measure_mono (Set.subset_univ _)
  · have hdisj := disjoint_closedSphericalCap_of_isRegularSphericalSimplex_finThree hvStar ht
    have hmeas : ∀ i : Fin 3, MeasurableSet
        (Metric.closedSphericalCap (vStar i : EuclideanSpace ℝ (Fin 2)) t) :=
      fun i ↦ (Metric.isClosed_closedSphericalCap _ _).measurableSet
    rw [measure_iUnion hdisj hmeas, tsum_fintype]
    refine (measure_iUnion_fintype_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (uniformSphereMeasure_closedSphericalCap_finTwo (v i) t).trans
      (uniformSphereMeasure_closedSphericalCap_finTwo (vStar i) t).symm

/-- The Simplex Spherical Order conjecture holds unconditionally for `n = 3`. -/
theorem simplexSphericalOrderConjecture_three : SimplexSphericalOrderConjecture 3 :=
  (sphericalCapCoveringConjecture_iff_simplexSphericalOrderConjecture 3).1
    sphericalCapCoveringConjecture_three

/-- The full rigidity form of the Simplex Spherical Order conjecture holds unconditionally
for `n = 3`. -/
theorem simplexSphericalOrderRigidityConjecture_three :
    SimplexSphericalOrderRigidityConjecture 3 :=
  (simplexSphericalOrderConjecture_iff_rigidity 3).1 simplexSphericalOrderConjecture_three

/-- The One-Sided Gaussian Maximum conjecture holds unconditionally for `n = 3`. -/
theorem oneSidedGaussianMaxConjecture_three : OneSidedGaussianMaxConjecture 3 :=
  simplexSphericalOrderConjecture_three.oneSidedGaussianMax

/-- The Simplex Mean Width conjecture holds unconditionally for `n = 3`. -/
theorem simplexMeanWidthConjecture_three : SimplexMeanWidthConjecture 3 :=
  simplexSphericalOrderConjecture_three.simplexMeanWidth

/-- The Weak Simplex conjecture holds unconditionally for `n = 3`. -/
theorem weakSimplexConjecture_three : WeakSimplexConjecture 3 :=
  simplexSphericalOrderConjecture_three.weakSimplex

end DimThree

/-! ### 3. Concrete Non-Regular Triangle Witness on `S¹` -/

section NonregularTriangleWitness

/-- The non-regular triple of unit vectors `(1, 0)`, `(0, 1)`, `(-1, 0)` on `S¹ ⊂ ℝ²`. -/
def nonregularTriangleVertices (i : Fin 3) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨match i with
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![0, 1]
    | 2 => WithLp.toLp 2 ![-1, 0],
    mem_sphere_zero_iff_norm.2 <| by
      rw [EuclideanSpace.norm_eq]
      fin_cases i <;> simp⟩

/-- Definitional formula for `ProbabilityTheory.nonregularTriangleVertices`. -/
theorem nonregularTriangleVertices_def (i : Fin 3) :
    nonregularTriangleVertices i =
      ⟨match i with
        | 0 => WithLp.toLp 2 ![1, 0]
        | 1 => WithLp.toLp 2 ![0, 1]
        | 2 => WithLp.toLp 2 ![-1, 0],
        mem_sphere_zero_iff_norm.2 <| by
          rw [EuclideanSpace.norm_eq]
          fin_cases i <;> simp⟩ := rfl

/-- Ambient coercion of `ProbabilityTheory.nonregularTriangleVertices i`. -/
@[simp, grind =]
theorem coe_nonregularTriangleVertices_apply (i : Fin 3) :
    (nonregularTriangleVertices i : EuclideanSpace ℝ (Fin 2)) =
      match i with
      | 0 => WithLp.toLp 2 ![1, 0]
      | 1 => WithLp.toLp 2 ![0, 1]
      | 2 => WithLp.toLp 2 ![-1, 0] := rfl

private lemma inner_circleSphereHomeomorph_nonregular (θ : ℝ) :
    ⟪(TauCeti.circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)),
        (nonregularTriangleVertices 0 : EuclideanSpace ℝ (Fin 2))⟫ = Real.cos θ ∧
      ⟪(TauCeti.circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)),
        (nonregularTriangleVertices 1 : EuclideanSpace ℝ (Fin 2))⟫ = Real.sin θ ∧
      ⟪(TauCeti.circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)),
        (nonregularTriangleVertices 2 : EuclideanSpace ℝ (Fin 2))⟫ = -Real.cos θ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, TauCeti.circleSphereHomeomorph_coe]

/-- The triple `nonregularTriangleVertices` is not a regular spherical `3`-simplex. -/
theorem not_isRegularSphericalSimplex_nonregularTriangleVertices :
    ¬ IsRegularSphericalSimplex
      (fun i ↦ (nonregularTriangleVertices i : EuclideanSpace ℝ (Fin 2))) := by
  intro hreg
  have h02 := (InnerProductGeometry.isRegularSphericalSimplex_iff.1 hreg).2 0 2 (by decide)
  rw [Fintype.card_fin, PiLp.inner_apply, Fin.sum_univ_two] at h02
  simp at h02
  norm_num at h02

/-- At threshold `1 / 2`, the uniform probability of `{u | sphereMaxInner v u ≤ 1 / 2}` for
`v = nonregularTriangleVertices` equals `1 / 6`. -/
theorem uniformSphereMeasure_sphereMaxInner_nonregularTriangleVertices_half :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
        {u | sphereMaxInner nonregularTriangleVertices u ≤ 1 / 2} =
      (1 / 6 : ℝ≥0∞) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let h := TauCeti.circleSphereHomeomorph
  let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {u | sphereMaxInner nonregularTriangleVertices u ≤ 1 / 2}
  have hA_meas : MeasurableSet A :=
    (isClosed_le (continuous_sphereMaxInner nonregularTriangleVertices)
      continuous_const).measurableSet
  have hpre_meas : MeasurableSet (h ⁻¹' A) := h.continuous.measurable hA_meas
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hfin3 (P : Fin 3 → Prop) : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  have hpre_eq : ((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' (h ⁻¹' A) ∩ Set.Ioc (-Real.pi) Real.pi =
      Set.Icc (-(2 * Real.pi / 3)) (-(Real.pi / 3)) := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_preimage, A, Set.mem_ofPred_eq,
      sphereMaxInner_le_iff, hfin3, Set.mem_Ioc, Set.mem_Icc]
    rw [(inner_circleSphereHomeomorph_nonregular θ).1,
      (inner_circleSphereHomeomorph_nonregular θ).2.1,
      (inner_circleSphereHomeomorph_nonregular θ).2.2]
    refine ⟨fun ⟨⟨h1, h2, h3⟩, hlo, hhi⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    · have hθ_neg : θ < 0 := by
        by_contra hnn; push Not at hnn
        have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hnn, hhi⟩
        have hcos_sq : Real.cos θ ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
        have hsin_sq : Real.sin θ ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
        linarith [Real.sin_sq_add_cos_sq θ]
      have hlo' : 0 ≤ -θ := by linarith
      have hhi' : -θ ≤ Real.pi := by linarith
      have h1' : Real.cos (2 * Real.pi / 3) ≤ Real.cos (-θ) := by
        rw [Real.cos_neg, hcos_2pi3]; linarith
      have h2' : Real.cos (-θ) ≤ Real.cos (Real.pi / 3) := by
        rw [Real.cos_neg, Real.cos_pi_div_three]; exact h1
      have ha1 := Real.arccos_le_arccos h1'
      have ha2 := Real.arccos_le_arccos h2'
      rw [Real.arccos_cos hlo' hhi',
        Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at ha2
      rw [Real.arccos_cos hlo' hhi',
        Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at ha1
      constructor <;> linarith
    · refine ⟨⟨?_, ?_, ?_⟩, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · have hle : Real.cos (-θ) ≤ Real.cos (Real.pi / 3) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
        rw [Real.cos_neg, Real.cos_pi_div_three] at hle; exact hle
      · have hsin_nn : 0 ≤ Real.sin (-θ) :=
          Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
        rw [Real.sin_neg] at hsin_nn; linarith
      · have hge : Real.cos (2 * Real.pi / 3) ≤ Real.cos (-θ) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
            (by linarith)
        rw [Real.cos_neg, hcos_2pi3] at hge; linarith
  have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  have hvol : (volume : Measure (AddCircle (2 * Real.pi))) (h ⁻¹' A) =
      ENNReal.ofReal (Real.pi / 3) := by
    rw [← hmp.measure_preimage hpre_meas.nullMeasurableSet,
      Measure.restrict_apply' measurableSet_Ioc, show -Real.pi + 2 * Real.pi = Real.pi by ring,
      hpre_eq, Real.volume_Icc, show -(Real.pi / 3) - -(2 * Real.pi / 3) = Real.pi / 3 by ring]
  rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    Measure.map_apply h.continuous.measurable hA_meas]
  have hsmul := congrArg (fun μ : Measure (AddCircle (2 * Real.pi)) ↦ μ (h ⁻¹' A))
    (AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi))
  rw [hvol, smul_apply, smul_eq_mul] at hsmul
  have hpi_ne : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    ENNReal.ofReal_pos.2 Real.two_pi_pos |>.ne'
  have hdiv : AddCircle.haarAddCircle (h ⁻¹' A) =
      ENNReal.ofReal (Real.pi / 3) / ENNReal.ofReal (2 * Real.pi) :=
    (ENNReal.eq_div_iff hpi_ne ENNReal.ofReal_ne_top).2 (by simpa [mul_comm] using hsmul.symm)
  rw [hdiv, ← ENNReal.ofReal_div_of_pos Real.two_pi_pos,
    show Real.pi / 3 / (2 * Real.pi) = 1 / 6 by field_simp [Real.pi_ne_zero]; ring,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- For any regular spherical `3`-simplex `vStar` on `S¹`, `{u | sphereMaxInner vStar u ≤ 1 / 2}`
has uniform sphere measure `0`. -/
theorem uniformSphereMeasure_sphereMaxInner_regular_finThree_half
    {vStar : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hvStar : IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin 2)))) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) {u | sphereMaxInner vStar u ≤ 1 / 2} = 0 := by
  let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let t : ℕ → ℝ := fun k ↦ 1 / 2 + 1 / ((k : ℝ) + 3)
  let B : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    fun k ↦ {u | t k ≤ sphereMaxInner vStar u}
  have ht_gt (k : ℕ) : 1 / 2 < t k := by
    have hk : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    dsimp [t]; linarith [one_div_pos.2 hk]
  have hB_meas (k : ℕ) :
      σ (B k) = ENNReal.ofReal (3 * Real.arccos (t k) / Real.pi) := by
    change uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
      (sphereMaxInner vStar ⁻¹' Set.Ici (t k)) = _
    rw [preimage_sphereMaxInner_Ici vStar (t k),
      measure_iUnion (disjoint_closedSphericalCap_of_isRegularSphericalSimplex_finThree
        hvStar (ht_gt k)) fun i ↦ (Metric.isClosed_closedSphericalCap _ _).measurableSet,
      tsum_fintype, Finset.sum_congr rfl fun i _ ↦
        uniformSphereMeasure_closedSphericalCap_finTwo (vStar i) (t k),
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg 3),
      show ((3 : ℕ) : ℝ) * (Real.arccos (t k) / Real.pi) =
        3 * Real.arccos (t k) / Real.pi by norm_num; ring]
  have hB_mono : Monotone B := fun j k hjk u hu ↦ by
    dsimp [B, t] at hu ⊢
    have : 1 / ((k : ℝ) + 3) ≤ 1 / ((j : ℝ) + 3) := by gcongr
    linarith
  have hunion : {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      1 / 2 < sphereMaxInner vStar u} = ⋃ k : ℕ, B k := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, B]
    refine ⟨fun hu ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_lt_of_le (ht_gt k) hk⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hu)
    refine ⟨k, ?_⟩
    have hle : 1 / ((k : ℝ) + 3) ≤ 1 / ((k : ℝ) + 1) := by gcongr; linarith
    dsimp [t]; linarith
  have ht_tend : Tendsto t atTop (𝓝 (1 / 2)) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [t] using tendsto_const_nhds.add hinv
  have h1_tend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (3 * Real.arccos (t k) / Real.pi))
      atTop (𝓝 1) := by
    have harc : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 :=
      Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos])
        Real.cos_pi_div_three.symm
    have hcont : Tendsto (fun x : ℝ ↦ ENNReal.ofReal (3 * Real.arccos x / Real.pi))
        (𝓝 (1 / 2)) (𝓝 (ENNReal.ofReal (3 * Real.arccos (1 / 2) / Real.pi))) :=
      (ENNReal.continuous_ofReal.continuousAt.comp
        (((continuous_const.mul Real.continuous_arccos).div_const Real.pi).continuousAt)).tendsto
    rw [harc, show 3 * (Real.pi / 3) / Real.pi = 1 by field_simp [Real.pi_ne_zero],
      ENNReal.ofReal_one] at hcont
    exact hcont.comp ht_tend
  have hmeas_tend : Tendsto (fun k : ℕ ↦ σ (B k)) atTop (𝓝 (σ (⋃ k : ℕ, B k))) :=
    tendsto_measure_iUnion_atTop hB_mono
  simp_rw [hB_meas] at hmeas_tend
  have huniv_gt : σ {u | 1 / 2 < sphereMaxInner vStar u} = 1 := by
    rw [hunion]; exact tendsto_nhds_unique hmeas_tend h1_tend
  have hcompl :
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | sphereMaxInner vStar u ≤ 1 / 2} =
        {u | 1 / 2 < sphereMaxInner vStar u}ᶜ := by
    ext u; simp [not_lt]
  rw [hcompl, measure_compl (isOpen_lt continuous_const
    (continuous_sphereMaxInner vStar)).measurableSet (measure_ne_top _ _), huniv_gt,
    measure_univ, tsub_self]

private lemma integral_uniformSphereMeasure_finTwo_eq
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (a : ℝ) :
    ∫ u, f u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (2 * Real.pi)⁻¹ *
        ∫ θ in a..(a + 2 * Real.pi), f (TauCeti.circleSphereHomeomorph θ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    TauCeti.circleSphereHomeomorph.measurableEmbedding.integral_map,
    AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) a]

/-- Exact mean of `sphereMaxInner nonregularTriangleVertices` on `S¹`: `(1 + √2) / π`. -/
theorem integral_sphereMaxInner_nonregularTriangleVertices :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        sphereMaxInner nonregularTriangleVertices u
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (1 + Real.sqrt 2) / Real.pi := by
  let g : ℝ → ℝ := fun θ ↦
    sphereMaxInner nonregularTriangleVertices (TauCeti.circleSphereHomeomorph θ)
  have hg_cont : Continuous g :=
    (continuous_sphereMaxInner nonregularTriangleVertices).comp
      (TauCeti.circleSphereHomeomorph.continuous.comp continuous_quotient_mk')
  have hg_val (θ : ℝ) : g θ = max (max (Real.cos θ) (Real.sin θ)) (-Real.cos θ) := by
    refine le_antisymm ((sphereMaxInner_le_iff _ _ _).2 fun i ↦ ?_) ?_
    · fin_cases i
      · exact (inner_circleSphereHomeomorph_nonregular θ).1.trans_le
          (le_max_of_le_left (le_max_left _ _))
      · exact (inner_circleSphereHomeomorph_nonregular θ).2.1.trans_le
          (le_max_of_le_left (le_max_right _ _))
      · exact (inner_circleSphereHomeomorph_nonregular θ).2.2.trans_le (le_max_right _ _)
    · simp only [max_le_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← (inner_circleSphereHomeomorph_nonregular θ).1]
        exact (le_sphereMaxInner_iff _ _ _).2 ⟨0, le_rfl⟩
      · rw [← (inner_circleSphereHomeomorph_nonregular θ).2.1]
        exact (le_sphereMaxInner_iff _ _ _).2 ⟨1, le_rfl⟩
      · rw [← (inner_circleSphereHomeomorph_nonregular θ).2.2]
        exact (le_sphereMaxInner_iff _ _ _).2 ⟨2, le_rfl⟩
  have h1_eq : Set.EqOn g Real.cos (Set.Icc (-Real.pi / 2) (Real.pi / 4)) := by
    rintro θ ⟨hlo, hhi⟩; rw [hg_val]
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
    have hsin_le : Real.sin θ ≤ Real.cos θ := by
      have hnn : 0 ≤ Real.cos (θ + Real.pi / 4) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at hnn
      nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
    simp [max_eq_left hsin_le, max_eq_left (by linarith : -Real.cos θ ≤ Real.cos θ)]
  have h2_eq : Set.EqOn g Real.sin (Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) := by
    rintro θ ⟨hlo, hhi⟩; rw [hg_val]
    have hcos_le : Real.cos θ ≤ Real.sin θ := by
      have hnn : 0 ≤ Real.sin (θ - Real.pi / 4) :=
        Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
      rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four] at hnn
      nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
    have hneg_le : -Real.cos θ ≤ Real.sin θ := by
      have hnn : 0 ≤ Real.cos (θ - Real.pi / 4) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
      rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four] at hnn
      nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
    simp [max_eq_right hcos_le, max_eq_left hneg_le]
  have h3_eq : Set.EqOn g (fun θ ↦ -Real.cos θ) (Set.Icc (3 * Real.pi / 4) (3 * Real.pi / 2)) := by
    rintro θ ⟨hlo, hhi⟩; rw [hg_val]
    have hcos_np : Real.cos θ ≤ 0 := by
      have hnn : 0 ≤ Real.cos (θ - Real.pi) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
      rw [Real.cos_sub_pi] at hnn; linarith
    have hsin_le : Real.sin θ ≤ -Real.cos θ := by
      have hnn : 0 ≤ Real.sin (θ - 3 * Real.pi / 4) :=
        Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
      have h34_cos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
        rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_four]
      have h34_sin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
        rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_four]
      rw [Real.sin_sub, h34_cos, h34_sin] at hnn
      nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
    exact max_eq_right (max_le (by linarith) hsin_le)
  have hint1 : ∫ θ in (-Real.pi / 2)..(Real.pi / 4), g θ = 1 + Real.sqrt 2 / 2 := by
    rw [intervalIntegral.integral_congr (by rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])]),
      integral_cos, Real.sin_pi_div_four, show -Real.pi / 2 = -(Real.pi / 2) by ring,
      Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hint2 : ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), g θ = Real.sqrt 2 := by
    rw [intervalIntegral.integral_congr (by rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])]),
      integral_sin, Real.cos_pi_div_four,
      show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    ring
  have hint3 : ∫ θ in (3 * Real.pi / 4)..(3 * Real.pi / 2), g θ = 1 + Real.sqrt 2 / 2 := by
    rw [intervalIntegral.integral_congr (by rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])]),
      intervalIntegral.integral_neg, integral_cos,
      show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_two,
      Real.sin_pi_div_four]
    ring
  rw [integral_uniformSphereMeasure_finTwo_eq _ (-Real.pi / 2),
    show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring]
  change (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2), g θ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-Real.pi / 2) (Real.pi / 4))
      (hg_cont.intervalIntegrable (Real.pi / 4) (3 * Real.pi / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (Real.pi / 4) (3 * Real.pi / 4))
      (hg_cont.intervalIntegrable (3 * Real.pi / 4) (3 * Real.pi / 2)),
    hint1, hint2, hint3]
  field_simp [Real.pi_ne_zero]; ring

private def equilateralCircleSimplex (k : Fin 3) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  TauCeti.circleSphereHomeomorph ((2 * Real.pi * (k : ℝ) / 3 : ℝ) : AddCircle (2 * Real.pi))

private lemma isRegularSphericalSimplex_equilateralCircleSimplex :
    IsRegularSphericalSimplex
      (fun k ↦ (equilateralCircleSimplex k : EuclideanSpace ℝ (Fin 2))) := by
  rw [InnerProductGeometry.isRegularSphericalSimplex_iff]
  refine ⟨fun k ↦ norm_eq_of_mem_sphere (equilateralCircleSimplex k), fun i j hij ↦ ?_⟩
  simp only [equilateralCircleSimplex, TauCeti.inner_circleSphereHomeomorph, ← AddCircle.coe_sub,
    Function.Periodic.lift_coe, Fintype.card_fin]
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hcos_4pi3 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> dsimp
  · rw [show 2 * Real.pi * _ / 3 - 2 * Real.pi * _ / 3 = 2 * Real.pi / 3 by ring,
      hcos_2pi3]; norm_num
  · rw [show 2 * Real.pi * _ / 3 - 2 * Real.pi * _ / 3 = 4 * Real.pi / 3 by ring,
      hcos_4pi3]; norm_num
  · rw [show 2 * Real.pi * _ / 3 - 2 * Real.pi * _ / 3 = -(2 * Real.pi / 3) by ring,
      Real.cos_neg, hcos_2pi3]; norm_num
  · rw [show 2 * Real.pi * _ / 3 - 2 * Real.pi * _ / 3 = 2 * Real.pi / 3 by ring,
      hcos_2pi3]; norm_num
  · rw [show 2 * Real.pi * _ / 3 - 2 * Real.pi * _ / 3 = -(4 * Real.pi / 3) by ring,
      Real.cos_neg, hcos_4pi3]; norm_num
  · rw [show 2 * Real.pi * _ / 3 - 2 * Real.pi * _ / 3 = -(2 * Real.pi / 3) by ring,
      Real.cos_neg, hcos_2pi3]; norm_num

/-- Exact mean of `sphereMaxInner vStar` on `S¹` for any regular spherical `3`-simplex `vStar`:
`3 * √3 / (2 * π)`. -/
theorem integral_sphereMaxInner_regular_finThree
    {vStar : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hvStar : IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin 2)))) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, sphereMaxInner vStar u
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      3 * Real.sqrt 3 / (2 * Real.pi) := by
  let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have hmap (w : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      ∫ u, sphereMaxInner w u ∂σ = ∫ y : ℝ, y ∂(σ.map (sphereMaxInner w)) :=
    (integral_map (measurable_sphereMaxInner w).aemeasurable aestronglyMeasurable_id).symm
  have hlaw : ∫ u, sphereMaxInner vStar u ∂σ =
      ∫ u, sphereMaxInner equilateralCircleSimplex u ∂σ := by
    rw [hmap vStar, map_sphereMaxInner_eq_of_isRegularSphericalSimplex hvStar
        isRegularSphericalSimplex_equilateralCircleSimplex, ← hmap equilateralCircleSimplex]
  rw [hlaw, integral_uniformSphereMeasure_finTwo_eq _ (-Real.pi / 3),
    show -Real.pi / 3 + 2 * Real.pi = 5 * Real.pi / 3 by ring]
  let g : ℝ → ℝ := fun θ ↦
    sphereMaxInner equilateralCircleSimplex (TauCeti.circleSphereHomeomorph θ)
  have hg_cont : Continuous g :=
    (continuous_sphereMaxInner equilateralCircleSimplex).comp
      (TauCeti.circleSphereHomeomorph.continuous.comp continuous_quotient_mk')
  have hinner (θ : ℝ) (k : Fin 3) :
      ⟪(TauCeti.circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)),
          (equilateralCircleSimplex k : EuclideanSpace ℝ (Fin 2))⟫ =
        Real.cos (θ - 2 * Real.pi * (k : ℝ) / 3) := by
    dsimp [equilateralCircleSimplex]
    rw [real_inner_comm, TauCeti.inner_circleSphereHomeomorph, ← AddCircle.coe_sub,
      Function.Periodic.lift_coe]
  have hcos_ge (φ : ℝ) (hlo : -(Real.pi / 3) ≤ φ) (hhi : φ ≤ Real.pi / 3) :
      1 / 2 ≤ Real.cos φ := by
    have hle : Real.cos |φ| ≥ Real.cos (Real.pi / 3) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith [Real.pi_pos])
        (abs_le.2 ⟨hlo, hhi⟩)
    rw [Real.cos_abs, Real.cos_pi_div_three] at hle; exact hle
  have hcos_le (φ : ℝ) (hlo : Real.pi / 3 ≤ φ) (hhi : φ ≤ Real.pi) :
      Real.cos φ ≤ 1 / 2 := by
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hhi hlo
    rwa [Real.cos_pi_div_three] at hle
  have hg_sector (k : Fin 3) {a b : ℝ} (ha : a = 2 * Real.pi * (k : ℝ) / 3 - Real.pi / 3)
      (hb : b = 2 * Real.pi * (k : ℝ) / 3 + Real.pi / 3)
      (hother : ∀ j : Fin 3, ∀ θ ∈ Set.Icc a b,
        Real.cos (θ - 2 * Real.pi * (j : ℝ) / 3) ≤ 1 / 2 ∨ j = k) :
      ∫ θ in a..b, g θ = Real.sqrt 3 := by
    have heq : Set.EqOn g (fun θ ↦ Real.cos (θ - 2 * Real.pi * (k : ℝ) / 3)) (Set.Icc a b) := by
      intro θ hθ
      have hmain : 1 / 2 ≤ Real.cos (θ - 2 * Real.pi * (k : ℝ) / 3) :=
        hcos_ge _ (by linarith [hθ.1, ha]) (by linarith [hθ.2, hb])
      refine le_antisymm ((sphereMaxInner_le_iff _ _ _).2 fun j ↦ ?_)
        ((le_sphereMaxInner_iff _ _ _).2 ⟨k, (hinner θ k).symm.le⟩)
      rw [hinner θ j]
      rcases hother j θ hθ with hj | rfl
      · exact hj.trans hmain
      · exact le_rfl
    have hab : a ≤ b := by linarith [Real.pi_pos]
    rw [intervalIntegral.integral_congr (by rwa [Set.uIcc_of_le hab]),
      intervalIntegral.integral_comp_sub_right Real.cos (2 * Real.pi * (k : ℝ) / 3),
      show a - 2 * Real.pi * (k : ℝ) / 3 = -(Real.pi / 3) by rw [ha]; ring,
      show b - 2 * Real.pi * (k : ℝ) / 3 = Real.pi / 3 by rw [hb]; ring,
      integral_cos, Real.sin_neg, Real.sin_pi_div_three]
    ring
  have hint0 : ∫ θ in (-Real.pi / 3)..(Real.pi / 3), g θ = Real.sqrt 3 :=
    hg_sector 0 (by simp; ring) (by simp) fun j θ ⟨hlo, hhi⟩ ↦ by
      fin_cases j <;> dsimp
      · exact Or.inr rfl
      · left
        rw [show θ - 2 * Real.pi * _ / 3 = -(2 * Real.pi / 3 - θ) by norm_num,
          Real.cos_neg]
        exact hcos_le _ (by linarith) (by linarith)
      · left
        rw [show θ - 2 * Real.pi * _ / 3 = (θ + 2 * Real.pi / 3) - 2 * Real.pi by ring,
          Real.cos_sub_two_pi]
        exact hcos_le _ (by linarith) (by linarith)
  have hint1 : ∫ θ in (Real.pi / 3)..Real.pi, g θ = Real.sqrt 3 :=
    hg_sector 1 (by norm_num; ring) (by norm_num; ring) fun j θ ⟨hlo, hhi⟩ ↦ by
      fin_cases j <;> dsimp
      · left
        rw [show θ - 2 * Real.pi * _ / 3 = θ by norm_num]
        exact hcos_le _ hlo hhi
      · exact Or.inr rfl
      · left
        rw [show θ - 2 * Real.pi * _ / 3 = -(4 * Real.pi / 3 - θ) by norm_num; ring,
          Real.cos_neg]
        exact hcos_le _ (by linarith) (by linarith)
  have hint2 : ∫ θ in Real.pi..(5 * Real.pi / 3), g θ = Real.sqrt 3 :=
    hg_sector 2 (by norm_num; ring) (by norm_num; ring) fun j θ ⟨hlo, hhi⟩ ↦ by
      fin_cases j <;> dsimp
      · left
        rw [show θ - 2 * Real.pi * _ / 3 = -(2 * Real.pi - θ) + 2 * Real.pi by norm_num,
          Real.cos_add_two_pi, Real.cos_neg]
        exact hcos_le _ (by linarith) (by linarith)
      · left
        rw [show θ - 2 * Real.pi * _ / 3 = θ - 2 * Real.pi / 3 by norm_num]
        exact hcos_le _ (by linarith) (by linarith)
      · exact Or.inr rfl
  change (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi / 3)..(5 * Real.pi / 3), g θ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-Real.pi / 3) (Real.pi / 3))
      (hg_cont.intervalIntegrable (Real.pi / 3) (5 * Real.pi / 3)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (Real.pi / 3) Real.pi)
      (hg_cont.intervalIntegrable Real.pi (5 * Real.pi / 3)),
    hint0, hint1, hint2]
  ring

/-- Concrete non-regular triangle witness on `S¹`: `nonregularTriangleVertices` is non-regular,
is stochastically dominated by any regular `3`-simplex `vStar`, strictly separates the CDF at
`x = 1 / 2` (`0 < 1 / 6`), and strictly separates the mean width
(`(1 + √2) / π < 3 * √3 / (2 * π)`). -/
theorem nonregular_triangle_witness
    {vStar : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hvStar : IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin 2)))) :
    ¬ IsRegularSphericalSimplex
        (fun i ↦ (nonregularTriangleVertices i : EuclideanSpace ℝ (Fin 2))) ∧
      (∀ x : ℝ,
        uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
            {u | sphereMaxInner vStar u ≤ x} ≤
          uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
            {u | sphereMaxInner nonregularTriangleVertices u ≤ x}) ∧
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
          {u | sphereMaxInner vStar u ≤ 1 / 2} = 0 ∧
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
          {u | sphereMaxInner nonregularTriangleVertices u ≤ 1 / 2} = (1 / 6 : ℝ≥0∞) ∧
      (0 : ℝ≥0∞) < 1 / 6 ∧
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          sphereMaxInner nonregularTriangleVertices u
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = (1 + Real.sqrt 2) / Real.pi ∧
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          sphereMaxInner vStar u
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 3 * Real.sqrt 3 / (2 * Real.pi) ∧
      (1 + Real.sqrt 2) / Real.pi < 3 * Real.sqrt 3 / (2 * Real.pi) := by
  refine ⟨not_isRegularSphericalSimplex_nonregularTriangleVertices,
    simplexSphericalOrderConjecture_three (by decide) nonregularTriangleVertices vStar hvStar,
    uniformSphereMeasure_sphereMaxInner_regular_finThree_half hvStar,
    uniformSphereMeasure_sphereMaxInner_nonregularTriangleVertices_half,
    by norm_num,
    integral_sphereMaxInner_nonregularTriangleVertices,
    integral_sphereMaxInner_regular_finThree hvStar, ?_⟩
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt_num : 2 * (1 + Real.sqrt 2) < 3 * Real.sqrt 3 := by
    have h2 : (2 * (1 + Real.sqrt 2)) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  rw [show (1 + Real.sqrt 2) / Real.pi = (2 * (1 + Real.sqrt 2)) / (2 * Real.pi) by
      field_simp [Real.pi_ne_zero]]
  exact div_lt_div_of_pos_right hlt_num Real.two_pi_pos

end NonregularTriangleWitness

end ProbabilityTheory
