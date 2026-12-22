module

public import PaperLib.Analysis.NormedSpace.Smoothness
public import PaperLib.Geometry.Horofunction.Pointwise
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.LocallyConvex.ConeSeparation
import PaperLib.Topology.ContinuousMap.ExtremePoints
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Pointwise Metric Compactification, Normed Busemann Rays, and Walsh's Extreme-Point Theorem

This module bridges the compact-open horofunction compactification in $C(X, \mathbb{R})$
(`Metric.HorofunctionCompactification`) and the pointwise metric compactification in $\mathbb{R}^X$
(`Metric.MetricCompactification` / `Metric.MetricFunctionalSpace`), computes Busemann functions
along linear rays in real seminormed spaces via directional norm tangents and the Ascoli--Mazur
support-functional representation, and proves Walsh's theorem embedding all real extreme points of
the dual closed unit ball into the metric compactification.

## Main declarations

- **Pointwise metric compactification bridge (`Metric`)**:
  `Metric.metricInternalMap`, `Metric.metricInternalMap_def`, `Metric.metricInternalMap_apply`,
  `Metric.metricInternalMap_apply_base`, `Metric.MetricCompactification`,
  `Metric.instCompactSpaceMetricCompactification`,
  `Metric.horofunctionCompactificationEquivMetricCompactification`,
  `Metric.horofunctionCompactificationEquivMetricCompactification_apply`,
  `Metric.horofunctionCompactificationEquivMetricCompactification_symm_apply`,
  `Metric.mem_closure_range_metricInternalMap_iff`,
  `Metric.lipschitzWith_one_of_mem_closure_range_metricInternalMap`,
  `Metric.abs_le_of_mem_closure_range_metricInternalMap`,
  `Metric.apply_base_of_mem_closure_range_metricInternalMap`, `Metric.continuous_metricInternalMap`,
  `Metric.injective_metricInternalMap`, `Metric.isCompact_closure_range_metricInternalMap`,
  `Metric.closure_range_metricInternalMap_eq_range_of_isCompact`,
  `Metric.metrizableSpace_metricCompactification`,
  `Metric.isSeqCompact_closure_range_metricInternalMap`,
  `Metric.exists_subseq_tendsto_metricInternalMap`.
- **Busemann rays & Ascoli--Mazur formula (`NormedSpace`)**:
  `NormedSpace.isIsometricLine_smul_of_norm_eq_one`,
  `NormedSpace.busemannRay_smul_mem_closure_range_metricInternalMap`,
  `NormedSpace.busemannRay_smul_eq_normTangentPos`, `NormedSpace.isGreatest_busemannRay_smul`.
- **Walsh's theorem & `C(K, ℝ)` evaluation functionals (`NormedSpace`, `ContinuousMap`)**:
  `NormedSpace.extremePoints_dual_closedBall_subset_metricCompactification`,
  `ContinuousMap.eval_mem_closure_range_metricInternalMap`,
  `ContinuousMap.neg_eval_mem_closure_range_metricInternalMap`,
  `ContinuousMap.eval_zero_mem_closure_range_metricInternalMap_Icc`,
  `NormedSpace.zero_mem_closedBall_and_notMem_closure_range_metricInternalMap_real`.

## References

* Armando W. Gutiérrez, Olavi Nevanlinna, *Metric functionals and weak convergence*,
  arXiv:2506.04154 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

namespace Metric

/-! ### Pointwise metric compactification bridge -/

section PointwiseBridge

variable {X : Type*} [PseudoMetricSpace X]

/-- The pointwise *internal distance map* `metricInternalMap b w : X → ℝ` based at $b \in X$,
sending $x \in X$ to $d(x, w) - d(b, w)$. Thin alias for `Metric.metricFunctional`. -/
@[expose] def metricInternalMap (b w : X) : X → ℝ :=
  metricFunctional b w

/-- Definitional unfolding of `Metric.metricInternalMap`. -/
theorem metricInternalMap_def (b w : X) :
    metricInternalMap b w = fun x ↦ dist x w - dist b w :=
  rfl

@[simp, grind =]
theorem metricInternalMap_apply (b w x : X) :
    metricInternalMap b w x = dist x w - dist b w :=
  rfl

/-- Every internal distance map `metricInternalMap b w` vanishes at the basepoint $b$. -/
theorem metricInternalMap_apply_base (b w : X) : metricInternalMap b w b = 0 :=
  metricFunctional_apply_base b w

/-- The *metric compactification* of a pseudometric space $X$ based at $b \in X$: the closure of
`Set.range (metricInternalMap b)` in $X \to \mathbb{R}$ equipped with the product (pointwise)
topology, canonically `Metric.MetricFunctionalSpace b`. -/
abbrev MetricCompactification (b : X) : Type _ :=
  closure (Set.range (metricInternalMap b))

/-- The closure of `Set.range (metricInternalMap b)` in $X \to \mathbb{R}$ is compact. -/
theorem isCompact_closure_range_metricInternalMap (b : X) :
    IsCompact (closure (Set.range (metricInternalMap b))) :=
  isCompact_metricFunctionalSpace b

/-- `MetricCompactification b` is compact in any pseudometric space $X$. -/
instance instCompactSpaceMetricCompactification (b : X) :
    CompactSpace (MetricCompactification b) :=
  instCompactSpaceMetricFunctionalSpace b

/-- A function $f : X \to \mathbb{R}$ lies in `closure (Set.range (metricInternalMap b))` if and
only if it is continuous and lies in `closure (Set.range (horofunctionMap b))`. -/
theorem mem_closure_range_metricInternalMap_iff {b : X} {f : X → ℝ} :
    f ∈ closure (Set.range (metricInternalMap b)) ↔
      ∃ hf : Continuous f, (⟨f, hf⟩ : C(X, ℝ)) ∈ closure (Set.range (horofunctionMap b)) :=
  mem_metricFunctionalSpace_iff_mem_horofunctionCompactification

/-- Canonical homeomorphism between the compact-open horofunction compactification
`HorofunctionCompactification b` and the pointwise metric compactification
`MetricCompactification b`. -/
@[expose] noncomputable def horofunctionCompactificationEquivMetricCompactification (b : X) :
    HorofunctionCompactification b ≃ₜ MetricCompactification b :=
  horofunctionCompactificationHomeomorph b

@[simp, grind =]
theorem horofunctionCompactificationEquivMetricCompactification_apply (b : X)
    (ξ : HorofunctionCompactification b) (x : X) :
    (horofunctionCompactificationEquivMetricCompactification b ξ).val x = ξ.val x :=
  horofunctionCompactificationHomeomorph_apply b ξ x

@[simp, grind =]
theorem horofunctionCompactificationEquivMetricCompactification_symm_apply (b : X)
    (η : MetricCompactification b) (x : X) :
    ((horofunctionCompactificationEquivMetricCompactification b).symm η).val x = η.val x :=
  horofunctionCompactificationHomeomorph_symm_apply b η x

/-- Every function in `closure (Set.range (metricInternalMap b))` is $1$-Lipschitz. -/
theorem lipschitzWith_one_of_mem_closure_range_metricInternalMap {b : X} {f : X → ℝ}
    (hf : f ∈ closure (Set.range (metricInternalMap b))) : LipschitzWith 1 f :=
  lipschitzWith_one_of_mem_metricFunctionalSpace hf

/-- Every function in `closure (Set.range (metricInternalMap b))` vanishes at the basepoint $b$. -/
theorem apply_base_of_mem_closure_range_metricInternalMap {b : X} {f : X → ℝ}
    (hf : f ∈ closure (Set.range (metricInternalMap b))) : f b = 0 :=
  apply_base_of_mem_metricFunctionalSpace hf

/-- Pointwise bound $|f(x)| \le d(x, b)$ for every
$f \in \overline{\mathrm{range}(\mathrm{metricInternalMap}\ b)}$. -/
theorem abs_le_of_mem_closure_range_metricInternalMap {b : X} {f : X → ℝ}
    (hf : f ∈ closure (Set.range (metricInternalMap b))) (x : X) : |f x| ≤ dist x b :=
  abs_apply_le_of_mem_metricFunctionalSpace hf x

/-- Continuity of `metricInternalMap b : X → (X → ℝ)` into the product topology. -/
@[continuity, fun_prop]
theorem continuous_metricInternalMap (b : X) : Continuous (metricInternalMap b) :=
  continuous_metricFunctional b

/-- When $X$ is compact, `Set.range (metricInternalMap b)` is already closed in $X \to \mathbb{R}$,
hence equals its closure. -/
theorem closure_range_metricInternalMap_eq_range_of_isCompact [CompactSpace X] (b : X) :
    closure (Set.range (metricInternalMap b)) = Set.range (metricInternalMap b) :=
  closure_range_metricFunctional_eq_range_of_isCompact b

/-- In a separable pseudometric space $X$, `MetricCompactification b` is metrizable. -/
theorem metrizableSpace_metricCompactification [TopologicalSpace.SeparableSpace X] (b : X) :
    TopologicalSpace.MetrizableSpace (MetricCompactification b) :=
  metrizableSpace_metricFunctionalSpace b

/-- In a separable pseudometric space $X$, `closure (Set.range (metricInternalMap b))` is
sequentially compact in $X \to \mathbb{R}$. -/
theorem isSeqCompact_closure_range_metricInternalMap [TopologicalSpace.SeparableSpace X]
    (b : X) : IsSeqCompact (closure (Set.range (metricInternalMap b))) :=
  isSeqCompact_metricFunctionalSpace b

/-- Every sequence in a separable pseudometric space admits a subsequence whose internal distance
maps converge pointwise to an element of `closure (Set.range (metricInternalMap b))`. -/
theorem exists_subseq_tendsto_metricInternalMap [TopologicalSpace.SeparableSpace X] (b : X)
    (w : ℕ → X) :
    ∃ f ∈ closure (Set.range (metricInternalMap b)), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ x : X, Tendsto (fun n ↦ metricInternalMap b (w (φ n)) x) atTop (𝓝 (f x)) :=
  exists_subseq_tendsto_metricFunctional b w

end PointwiseBridge

section PointwiseInjective

variable {X : Type*} [MetricSpace X]

/-- In a metric space $X$, `metricInternalMap b : X → (X → ℝ)` is injective. -/
theorem injective_metricInternalMap (b : X) : Function.Injective (metricInternalMap b) :=
  injective_metricFunctional b

end PointwiseInjective

end Metric

/-! ### Busemann rays, Ascoli--Mazur formula, and Walsh's extreme-point theorem -/

namespace NormedSpace

section BusemannAndWalsh

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real seminormed space, every unit vector $u$ generates an isometric line
$t \mapsto t \cdot u$. -/
theorem isIsometricLine_smul_of_norm_eq_one {u : E} (hu : ‖u‖ = 1) :
    Metric.IsIsometricLine (fun t : ℝ ↦ t • u) := by
  rw [Metric.isIsometricLine_iff]
  intro s t
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one]

/-- The Busemann function of the unit-speed ray $t \mapsto t \cdot u$ ($\|u\| = 1$) belongs to
the pointwise metric compactification `closure (Set.range (Metric.metricInternalMap (0 : E)))`. -/
theorem busemannRay_smul_mem_closure_range_metricInternalMap {u : E} (hu : ‖u‖ = 1) :
    (fun x ↦ Metric.busemannRay (fun t : ℝ ↦ t • u) x) ∈
      closure (Set.range (Metric.metricInternalMap (0 : E))) :=
  Metric.busemannRay_mem_metricFunctionalSpace
    (isIsometricLine_smul_of_norm_eq_one hu).isIsometricRay (zero_smul ℝ u)

/-- For $\|u\| = 1$, the Busemann function of $t \mapsto t \cdot u$ equals the upper directional
norm tangent `NormedSpace.normTangentPos u (-x)`. -/
theorem busemannRay_smul_eq_normTangentPos {u : E} (hu : ‖u‖ = 1) (x : E) :
    Metric.busemannRay (fun t : ℝ ↦ t • u) x = normTangentPos u (-x) := by
  have hbus := Metric.tendsto_dist_sub_busemannRay
    (isIsometricLine_smul_of_norm_eq_one hu).isIsometricRay x
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ inv_pos.mpr ht⟩
  have htan := (tendsto_norm_sub_div_nhdsGT_zero u (-x)).comp hinv
  have hev : (fun t : ℝ ↦ (‖u + t⁻¹ • (-x)‖ - ‖u‖) / t⁻¹) =ᶠ[atTop]
      fun t : ℝ ↦ dist x (t • u) - t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsmul : u + t⁻¹ • (-x) = t⁻¹ • (t • u - x) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, smul_neg, sub_eq_add_neg]
    rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), hu, norm_sub_rev,
      ← dist_eq_norm, div_inv_eq_mul, sub_mul, mul_right_comm, inv_mul_cancel₀ ht.ne', one_mul,
      one_mul]
  exact tendsto_nhds_unique hbus (htan.congr' hev)

/-- **Ascoli--Mazur formula for normed Busemann functions**: for $\|u\| = 1$,
`Metric.busemannRay (fun t : ℝ ↦ t • u) x` is the greatest value of $f(-x)$ over all supporting
unit dual functionals $f \in \mathrm{StrongDual}\ \mathbb{R}\ E$ with $f(u) = 1$ and
$\|f\| = 1$. -/
theorem isGreatest_busemannRay_smul {u : E} (hu : ‖u‖ = 1) (x : E) :
    IsGreatest
      ((fun f : StrongDual ℝ E ↦ f (-x)) '' {f : StrongDual ℝ E | f u = 1 ∧ ‖f‖ = 1})
      (Metric.busemannRay (fun t : ℝ ↦ t • u) x) := by
  have hset : {f : StrongDual ℝ E | ‖f‖ ≤ 1 ∧ f u = ‖u‖} =
      {f : StrongDual ℝ E | f u = 1 ∧ ‖f‖ = 1} := by
    ext f
    simp only [Set.mem_ofPred_eq, hu]
    refine ⟨fun ⟨hnorm, hfu⟩ ↦ ⟨hfu, le_antisymm hnorm ?_⟩, fun ⟨hfu, hnorm⟩ ↦ ⟨hnorm.le, hfu⟩⟩
    have hle := f.le_opNorm u
    rw [hfu, hu, norm_one, mul_one] at hle
    exact hle
  rw [busemannRay_smul_eq_normTangentPos hu x, ← hset]
  exact isGreatest_normTangentPos u (-x)

private lemma mem_closure_of_forall_finset_abs_sub_lt {X : Type*} {S : Set (X → ℝ)}
    {f : X → ℝ}
    (h : ∀ (s : Finset X) (ε : ℝ), 0 < ε → ∃ g ∈ S, ∀ x ∈ s, |g x - f x| < ε) :
    f ∈ closure S := by
  classical
  rw [mem_closure_iff_nhds]
  intro V hV
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI_fin, t, ht_nhds, hI_sub⟩ := hV
  have hδ : ∀ i : I, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (f i.val) δ ⊆ t i.val :=
    fun i ↦ Metric.mem_nhds_iff.mp (ht_nhds i.val)
  choose δ hδ_pos hδ_sub using hδ
  let s : Finset X := hI_fin.toFinset
  let ε : ℝ := if hne : s.Nonempty then
    s.inf' hne fun x ↦ if hx : x ∈ I then δ ⟨x, hx⟩ else 1 else 1
  have hε_pos : 0 < ε := by
    dsimp [ε]
    split_ifs with hne
    · refine (Finset.lt_inf'_iff hne).mpr fun x hx ↦ ?_
      have hxI : x ∈ I := hI_fin.mem_toFinset.mp hx
      simp only [hxI, ↓reduceDIte]
      exact hδ_pos ⟨x, hxI⟩
    · exact one_pos
  obtain ⟨g, hgS, hg_lt⟩ := h s ε hε_pos
  refine ⟨g, hI_sub fun x hxI ↦ hδ_sub ⟨x, hxI⟩ ?_, hgS⟩
  have hxs : x ∈ s := hI_fin.mem_toFinset.mpr hxI
  have hne : s.Nonempty := ⟨x, hxs⟩
  have hε_eq : ε = s.inf' hne fun y ↦ if hy : y ∈ I then δ ⟨y, hy⟩ else 1 := by
    dsimp [ε]
    split_ifs
    rfl
  have hε_le : ε ≤ δ ⟨x, hxI⟩ := by
    rw [hε_eq]
    simpa only [hxI, ↓reduceDIte] using
      Finset.inf'_le (fun y ↦ if hy : y ∈ I then δ ⟨y, hy⟩ else 1) hxs
  rw [Metric.mem_ball, Real.dist_eq]
  exact (hg_lt x hxs).trans_le hε_le

/-- **Walsh's extreme-point theorem**: in any real seminormed space $E$, every real extreme point
of the dual closed unit ball lies in the pointwise metric compactification
`closure (Set.range (Metric.metricInternalMap (0 : E)))`. -/
theorem extremePoints_dual_closedBall_subset_metricCompactification {f : StrongDual ℝ E}
    (hf : f ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1)) :
    (f : E → ℝ) ∈ closure (Set.range (Metric.metricInternalMap (0 : E))) := by
  by_cases hf0 : f = 0
  · subst hf0
    have hzero_dual : ∀ g : StrongDual ℝ E, ‖g‖ ≤ 1 → g = 0 := fun g hg ↦ by
      have hg1 : g ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := mem_closedBall_zero_iff.mpr hg
      have hg2 : -g ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
        simpa [mem_closedBall_zero_iff] using hg
      have hseg : (0 : StrongDual ℝ E) ∈ openSegment ℝ g (-g) :=
        ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, by
          rw [← smul_add, add_neg_cancel, smul_zero]⟩
      exact hf.2 hg1 hg2 hseg
    have hnorm0 : ∀ x : E, ‖x‖ = 0 := fun x ↦ by
      obtain ⟨g, ⟨hg_norm, hgx⟩, -⟩ := (isGreatest_normTangentPos x x).1
      rw [← hgx, hzero_dual g hg_norm, zero_apply]
    have heq : ((0 : StrongDual ℝ E) : E → ℝ) = Metric.metricInternalMap (0 : E) (0 : E) := by
      ext x
      simp [Metric.metricInternalMap_apply, dist_eq_norm, hnorm0 x]
    rw [heq]
    exact subset_closure ⟨0, rfl⟩
  · have hne : ∃ x₀ : E, f x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf0 (ContinuousLinearMap.ext hall)
    obtain ⟨x₀, hx₀⟩ := hne
    rw [← closure_closure]
    refine mem_closure_of_forall_finset_abs_sub_lt fun s ε hε ↦ ?_
    let K : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
    have hK_comp : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
    have hK_conv : Convex ℝ K :=
      (convex_closedBall (0 : StrongDual ℝ E) 1).linear_preimage WeakDual.toStrongDual.toLinearMap
    have hfK : StrongDual.toWeakDual f ∈ K.extremePoints ℝ := by
      refine ⟨hf.1, fun g₁ hg₁ g₂ hg₂ hseg ↦ ?_⟩
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
      have hseg' : f ∈ openSegment ℝ (WeakDual.toStrongDual g₁) (WeakDual.toStrongDual g₂) := by
        refine ⟨a, b, ha, hb, hab, ContinuousLinearMap.ext fun x ↦ ?_⟩
        have hx := congrArg (fun φ : WeakDual ℝ E ↦ φ x) hcomb
        simpa only [add_apply, smul_apply, WeakDual.toStrongDual_apply,
          StrongDual.toWeakDual_apply] using hx
      have hfg₁ : WeakDual.toStrongDual g₁ = f := hf.2 hg₁ hg₂ hseg'
      exact DFunLike.ext g₁ (StrongDual.toWeakDual f) fun x ↦
        congrArg (fun φ : StrongDual ℝ E ↦ φ x) hfg₁
    let U : Set (WeakDual ℝ E) :=
      {g : WeakDual ℝ E | (∀ x ∈ s, |g x - f x| < ε) ∧ |g x₀ - f x₀| < |f x₀| / 2}
    have hU_open : IsOpen U := by
      have hU_eq : U =
          (⋂ x ∈ s, (fun g : WeakDual ℝ E ↦ |g x - f x|) ⁻¹' Set.Iio ε) ∩
            ((fun g : WeakDual ℝ E ↦ |g x₀ - f x₀|) ⁻¹' Set.Iio (|f x₀| / 2)) := by
        ext g
        simp [U]
      rw [hU_eq]
      refine IsOpen.inter ?_ ?_
      · exact s.finite_toSet.isOpen_biInter fun x _ ↦
          isOpen_Iio.preimage
            (((WeakDual.continuous_eval continuous_id x).sub continuous_const).abs)
      · exact isOpen_Iio.preimage
          (((WeakDual.continuous_eval continuous_id x₀).sub continuous_const).abs)
    have hfU : StrongDual.toWeakDual f ∈ U := by
      refine ⟨fun x _ ↦ ?_, ?_⟩
      · simpa only [StrongDual.toWeakDual_apply, sub_self, abs_zero] using hε
      · simpa only [StrongDual.toWeakDual_apply, sub_self, abs_zero] using
          half_pos (abs_pos.mpr hx₀)
    have h0U : (0 : WeakDual ℝ E) ∉ U := by
      intro h0
      have h0' : |0 - f x₀| < |f x₀| / 2 := h0.2
      rw [zero_sub, abs_neg] at h0'
      linarith [abs_pos.mpr hx₀]
    obtain ⟨l, α, hl_lt, hl_gt⟩ :=
      hK_comp.exists_strongDual_slice_subset hK_conv hfK hU_open hfU
    obtain ⟨u₀, hu₀⟩ := WeakDual.exists_forall_apply_eq_apply l
    have hfu₀_lt : f u₀ < α := by
      simpa only [hu₀, StrongDual.toWeakDual_apply] using hl_lt
    have hα_neg : α < 0 := by
      have h0K : (0 : WeakDual ℝ E) ∈ K := by simp [K]
      have h0 := hl_gt 0 ⟨h0K, h0U⟩
      have h0_eval : (0 : WeakDual ℝ E) u₀ = 0 := rfl
      rwa [hu₀, h0_eval] at h0
    have hf_le_one : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf.1
    have hu₀_pos : 0 < ‖u₀‖ := by
      have hle : |f u₀| ≤ ‖u₀‖ :=
        (f.le_opNorm u₀).trans (by nlinarith [norm_nonneg u₀])
      have hfu₀_neg : f u₀ < 0 := hfu₀_lt.trans hα_neg
      linarith [neg_abs_le (f u₀), abs_of_neg hfu₀_neg]
    let v : E := ‖u₀‖⁻¹ • u₀
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₀_pos.le), inv_mul_cancel₀ hu₀_pos.ne']
    refine ⟨fun x ↦ Metric.busemannRay (fun t : ℝ ↦ t • v) x,
      busemannRay_smul_mem_closure_range_metricInternalMap hv_norm, fun x hx ↦ ?_⟩
    obtain ⟨g, ⟨hgv, hgnorm⟩, hgx⟩ := (isGreatest_busemannRay_smul hv_norm x).1
    have hgu₀ : g u₀ = ‖u₀‖ := by
      have h1 : ‖u₀‖⁻¹ * g u₀ = 1 := by simpa [v, map_smul, smul_eq_mul] using hgv
      rw [← mul_inv_cancel_left₀ hu₀_pos.ne' (g u₀), h1, mul_one]
    have hneg_g_K : StrongDual.toWeakDual (-g) ∈ K := by
      simp [K, hgnorm]
    have hneg_g_lt : l (StrongDual.toWeakDual (-g)) < α := by
      rw [hu₀, StrongDual.toWeakDual_apply, neg_apply, hgu₀]
      have hle : -‖u₀‖ ≤ f u₀ := by
        have hnorm_le : |f u₀| ≤ ‖u₀‖ :=
          (f.le_opNorm u₀).trans (by nlinarith [norm_nonneg u₀])
        linarith [neg_abs_le (f u₀)]
      exact hle.trans_lt hfu₀_lt
    have hneg_g_U : StrongDual.toWeakDual (-g) ∈ U := by
      by_contra hnot
      exact lt_asymm hneg_g_lt (hl_gt (StrongDual.toWeakDual (-g)) ⟨hneg_g_K, hnot⟩)
    have hx_lt := hneg_g_U.1 x hx
    rw [StrongDual.toWeakDual_apply, neg_apply, ← map_neg] at hx_lt
    change |g (-x) - f x| < ε at hx_lt
    change |Metric.busemannRay (fun t : ℝ ↦ t • v) x - f x| < ε
    rw [← hgx]
    exact hx_lt

/-- Sharpness witness on $\mathbb{R}$: the zero functional lies in the closed dual unit ball
`Metric.closedBall (0 : StrongDual ℝ ℝ) 1`, yet fails to lie in the pointwise metric
compactification `closure (Set.range (Metric.metricInternalMap (0 : ℝ)))` because every element
$h$ of that closure satisfies $\max(h(1), h(-1)) = 1$. -/
theorem zero_mem_closedBall_and_notMem_closure_range_metricInternalMap_real :
    (0 : StrongDual ℝ ℝ) ∈ Metric.closedBall (0 : StrongDual ℝ ℝ) 1 ∧
      ((0 : StrongDual ℝ ℝ) : ℝ → ℝ) ∉
        closure (Set.range (Metric.metricInternalMap (0 : ℝ))) := by
  refine ⟨by simp, fun hmem ↦ ?_⟩
  let S : Set (ℝ → ℝ) := {h : ℝ → ℝ | max (h 1) (h (-1)) = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq ((continuous_apply 1).max (continuous_apply (-1))) continuous_const
  have hrange_sub : Set.range (Metric.metricInternalMap (0 : ℝ)) ⊆ S := by
    rintro _ ⟨w, rfl⟩
    simp only [S, Set.mem_ofPred_eq, Metric.metricInternalMap_apply, dist_zero_left, Real.dist_eq,
      Real.norm_eq_abs]
    have h1_le : |1 - w| - |w| ≤ 1 := by
      simpa only [Real.dist_eq, zero_sub, abs_neg, sub_zero, abs_one] using
        (abs_le.mp (abs_dist_sub_le (1 : ℝ) 0 w)).2
    have h2_le : |-1 - w| - |w| ≤ 1 := by
      simpa only [Real.dist_eq, zero_sub, abs_neg, sub_zero, abs_one] using
        (abs_le.mp (abs_dist_sub_le (-1 : ℝ) 0 w)).2
    rcases le_total 0 w with hw | hw
    · have h2 : |-1 - w| - |w| = 1 := by
        rw [show (-1 : ℝ) - w = -(1 + w) by ring, abs_neg, abs_of_nonneg (by linarith),
          abs_of_nonneg hw]
        ring
      rw [h2]
      exact max_eq_right h1_le
    · have h1 : |1 - w| - |w| = 1 := by
        rw [abs_of_nonneg (by linarith), abs_of_nonpos hw]
        ring
      rw [h1]
      exact max_eq_left h2_le
  have h0_eq : max (((0 : StrongDual ℝ ℝ) : ℝ → ℝ) 1) (((0 : StrongDual ℝ ℝ) : ℝ → ℝ) (-1)) = 1 :=
    closure_minimal hrange_sub hS_closed hmem
  norm_num at h0_eq

end BusemannAndWalsh

end NormedSpace

namespace ContinuousMap

section EvalHorofunctions

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- On any compact Hausdorff space $K$, evaluation at $t \in K$ lies in the pointwise metric
compactification `closure (Set.range (Metric.metricInternalMap (0 : C(K, ℝ))))`. -/
theorem eval_mem_closure_range_metricInternalMap (t : K) :
    (fun f : C(K, ℝ) ↦ f t) ∈ closure (Set.range (Metric.metricInternalMap (0 : C(K, ℝ)))) := by
  have : Nonempty K := ⟨t⟩
  have hext : (evalCLM ℝ t : StrongDual ℝ C(K, ℝ)) ∈
      Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1) :=
    mem_extremePoints_dual_closedBall_one_iff.mpr ⟨t, 1, norm_one, (one_smul ℝ _).symm⟩
  exact NormedSpace.extremePoints_dual_closedBall_subset_metricCompactification hext

/-- On any compact Hausdorff space $K$, negated evaluation $f \mapsto -f(t)$ at $t \in K$ lies in
the pointwise metric compactification
`closure (Set.range (Metric.metricInternalMap (0 : C(K, ℝ))))`. -/
theorem neg_eval_mem_closure_range_metricInternalMap (t : K) :
    (fun f : C(K, ℝ) ↦ -(f t)) ∈ closure (Set.range (Metric.metricInternalMap (0 : C(K, ℝ)))) := by
  have : Nonempty K := ⟨t⟩
  have hext : (-evalCLM ℝ t : StrongDual ℝ C(K, ℝ)) ∈
      Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1) :=
    mem_extremePoints_dual_closedBall_one_iff.mpr
      ⟨t, -1, by simp, (neg_one_smul ℝ _).symm⟩
  exact NormedSpace.extremePoints_dual_closedBall_subset_metricCompactification hext

/-- Positive concrete witness on `C([0, 1], ℝ)`: evaluation at $0$ lies in
`closure (Set.range (Metric.metricInternalMap (0 : C(Set.Icc (0 : ℝ) 1, ℝ))))`. -/
theorem eval_zero_mem_closure_range_metricInternalMap_Icc :
    (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f ⟨0, left_mem_Icc.mpr zero_le_one⟩) ∈
      closure (Set.range (Metric.metricInternalMap (0 : C(Set.Icc (0 : ℝ) 1, ℝ)))) :=
  eval_mem_closure_range_metricInternalMap
    (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1)

end EvalHorofunctions

end ContinuousMap
