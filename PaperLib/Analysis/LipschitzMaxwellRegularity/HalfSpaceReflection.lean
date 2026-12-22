module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.ChartSobolevMap
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.Analysis.Sobolev.Wkp.SmoothDensity
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Partitions of Unity and Half-Space Odd Reflection in $W^{2,2}$

This module provides two core building blocks for boundary-vanishing smooth approximation in
$W^{2,2}$:

* `MeasureTheory.exists_smooth_partition_of_unity_openCover`: finite smooth partition of unity on
  a compact subset of $\mathbb{R}^3$ subordinate to a finite open cover.
* `MeasureTheory.exists_contDiff_zero_hyperplane_halfSpace_approx`: every
  $W \in W^{2,2}(\mathbb{R}^3_+) \cap H^1_0(\mathbb{R}^3_+)$ is a $W^{2,2}(\mathbb{R}^3_+)$-norm
  limit of $C^\infty(\mathbb{R}^3)$ functions vanishing on $\{y_2 = 0\}$, constructed via odd
  reflection across $\{y_2 = 0\}$ and antisymmetrized whole-space mollification.
-/

@[expose] public section

namespace MeasureTheory

open Filter Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Finite smooth partition of unity on a compact set -/

section SmoothPartitionOfUnity

private lemma tsupport_finset_sum_subset {ι : Type*} (s : Finset ι) (f : ι → Euclid3 → ℝ) :
    tsupport (∑ i ∈ s, f i) ⊆ ⋃ i ∈ s, tsupport (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (tsupport_add (f a) (∑ i ∈ s, f i)).trans ?_
    intro x hx
    rcases hx with hx | hx
    · exact mem_iUnion₂.2 ⟨a, Finset.mem_insert_self a s, hx⟩
    · obtain ⟨b, hbs, hxb⟩ := mem_iUnion₂.1 (ih hx)
      exact mem_iUnion₂.2 ⟨b, Finset.mem_insert_of_mem hbs, hxb⟩

/-- Every compact set `K ⊆ ℝ³` covered by finitely many open sets `U i` admits a smooth,
compactly supported, nonnegative partition of unity `θ i` subordinate to `U i` summing to `1` on
`K`. -/
theorem exists_smooth_partition_of_unity_openCover {K : Set Euclid3} (hK : IsCompact K)
    {N : ℕ} {U : Fin N → Set Euclid3} (hU_open : ∀ i, IsOpen (U i))
    (hcov : K ⊆ ⋃ i : Fin N, U i) :
    ∃ θ : Fin N → Euclid3 → ℝ,
      (∀ i, ContDiff ℝ ∞ (θ i)) ∧
      (∀ i, HasCompactSupport (θ i)) ∧
      (∀ i, tsupport (θ i) ⊆ U i) ∧
      (∀ i x, 0 ≤ θ i x) ∧
      (∀ x ∈ K, ∑ i : Fin N, θ i x = 1) := by
  have hloc : ∀ x ∈ K, ∃ (i : Fin N) (r : ℝ), 0 < r ∧ Metric.closedBall x r ⊆ U i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 (hU_open i) x hi
    refine ⟨i, r / 2, half_pos hr_pos, ?_⟩
    exact (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  choose idx rad hrad_pos hrad_sub using fun x (hx : x ∈ K) ↦ hloc x hx
  have hK_cov : K ⊆ ⋃ x : K, Metric.ball (x : Euclid3) (rad x x.property / 2) := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hrad_pos x hx))⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : K ↦ Metric.ball (x : Euclid3) (rad x x.property / 2))
    (fun _ ↦ Metric.isOpen_ball) hK_cov
  let bump : K → ContDiffBump (0 : Euclid3) := fun x ↦
    ⟨rad x x.property / 2, rad x x.property, half_pos (hrad_pos x x.property), half_lt_self
        (hrad_pos x x.property)⟩
  let bf : K → Euclid3 → ℝ := fun x y ↦ bump x (y - x.val)
  have hbf_cd : ∀ x : K, ContDiff ℝ ∞ (bf x) := fun x ↦
    (bump x).contDiff.comp (contDiff_id.sub contDiff_const)
  have hbf_nonneg : ∀ x : K, ∀ y, 0 ≤ bf x y := fun x y ↦ (bump x).nonneg
  have hbf_tsupp : ∀ x : K, tsupport (bf x) ⊆ Metric.closedBall x.val (rad x x.property) := by
    intro x
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    rw [Function.mem_support] at hy
    have hmem : y - x.val ∈ Metric.closedBall (0 : Euclid3) (rad x x.property) := by
      have hts := subset_tsupport (bump x) (Function.mem_support.2 hy)
      rwa [(bump x).tsupport_eq] at hts
    simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
  have hbf_supp : ∀ x : K, HasCompactSupport (bf x) := fun x ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x.val (rad x x.property))
      ((subset_tsupport _).trans (hbf_tsupp x))
  let B : Fin N → Euclid3 → ℝ := fun i ↦
    ∑ x ∈ t.filter (fun x : K ↦ idx x x.property = i), bf x
  have hB_apply : ∀ i y,
      B i y = ∑ x ∈ t.filter (fun x : K ↦ idx x x.property = i), bf x y := fun i y ↦ by
    simp [B]
  have hB_cd : ∀ i, ContDiff ℝ ∞ (B i) := fun i ↦ by
    have hEq : B i = fun y ↦ ∑ x ∈ t.filter (fun x : K ↦ idx x x.property = i), bf x y :=
      funext (hB_apply i)
    rw [hEq]
    exact ContDiff.sum fun x _ ↦ hbf_cd x
  have hB_nonneg : ∀ i y, 0 ≤ B i y := fun i y ↦ by
    rw [hB_apply]
    exact Finset.sum_nonneg fun x _ ↦ hbf_nonneg x y
  have hB_supp : ∀ i, HasCompactSupport (B i) := fun i ↦
    HasCompactSupport.finset_sum fun x _ ↦ hbf_supp x
  have hB_tsupp : ∀ i, tsupport (B i) ⊆ U i := by
    intro i
    refine (tsupport_finset_sum_subset _ bf).trans ?_
    intro y hy
    obtain ⟨x, hx_mem, hyx⟩ := mem_iUnion₂.1 hy
    have hidx : idx x x.property = i := (Finset.mem_filter.1 hx_mem).2
    exact hidx ▸ hrad_sub x x.property (hbf_tsupp x hyx)
  let S : Euclid3 → ℝ := fun y ↦ ∑ i : Fin N, B i y
  have hS_cd : ContDiff ℝ ∞ S := ContDiff.sum fun i _ ↦ hB_cd i
  have hS_pos_open : IsOpen {y : Euclid3 | 0 < S y} :=
    isOpen_lt continuous_const hS_cd.continuous
  have hK_S_pos : K ⊆ {y : Euclid3 | 0 < S y} := by
    intro y hy
    obtain ⟨x, hx_t, hy_ball⟩ := mem_iUnion₂.1 (ht hy)
    have hbx1 : bf x y = 1 := by
      refine (bump x).one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Metric.mem_ball.1 hy_ball).le
    have hx_filt : x ∈ t.filter (fun z : K ↦ idx z z.property = idx x x.property) :=
      Finset.mem_filter.2 ⟨hx_t, rfl⟩
    have hB_ge : 1 ≤ B (idx x x.property) y := by
      rw [hB_apply]
      calc (1 : ℝ) = bf x y := hbx1.symm
        _ ≤ ∑ z ∈ t.filter (fun z : K ↦ idx z z.property = idx x x.property), bf z y :=
          Finset.single_le_sum (fun z _ ↦ hbf_nonneg z y) hx_filt
    have hS_ge : 1 ≤ S y := hB_ge.trans
      (Finset.single_le_sum (f := fun i ↦ B i y) (fun i _ ↦ hB_nonneg i y) (Finset.mem_univ _))
    exact zero_lt_one.trans_le hS_ge
  obtain ⟨ρ, hρ_cd, hρ_range, hρ_one, -, hρ_tsupp⟩ :=
    hK.exists_contDiff_cutoff hS_pos_open hK_S_pos
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := fun y ↦ (hρ_range (mem_range_self y)).1
  let θ : Fin N → Euclid3 → ℝ := fun i y ↦
    if 0 < S y then ρ y * B i y / S y else 0
  refine ⟨θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hSy : 0 < S y
    · have hev : θ i =ᶠ[𝓝 y] fun z ↦ ρ z * B i z / S z := by
        filter_upwards [hS_pos_open.mem_nhds hSy] with z hz
        simp [θ, hz]
      exact (((hρ_cd.contDiffAt.mul (hB_cd i).contDiffAt).div hS_cd.contDiffAt
        hSy.ne')).congr_of_eventuallyEq hev
    · have hy_not : y ∉ tsupport ρ := fun hm ↦ hSy (hρ_tsupp hm)
      have hev : θ i =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hy_not] with z hz
        have hρ0 : ρ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [θ, hρ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro i
    refine HasCompactSupport.of_support_subset_isCompact (hB_supp i).isCompact fun y hy ↦ ?_
    rw [Function.mem_support] at hy
    refine subset_tsupport (B i) (Function.mem_support.2 fun hBi0 ↦ hy ?_)
    simp [θ, hBi0]
  · intro i
    refine (closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport (B i))).trans (hB_tsupp i)
    rw [Function.mem_support] at hy
    exact subset_tsupport (B i) (Function.mem_support.2 fun hBi0 ↦ hy (by simp [θ, hBi0]))
  · intro i y
    dsimp only [θ]
    split_ifs with hSy
    · exact div_nonneg (mul_nonneg (hρ_nonneg y) (hB_nonneg i y)) hSy.le
    · exact le_rfl
  · intro y hy
    have hSy : 0 < S y := hK_S_pos hy
    have hρ1 : ρ y = 1 := interior_subset (hρ_one hy)
    simp only [θ, hSy, ↓reduceIte, hρ1, one_mul, ← Finset.sum_div]
    exact div_self hSy.ne'

end SmoothPartitionOfUnity

/-! ### Half-space odd reflection in $W^{2,2}$ -/

section HalfSpaceOddReflection

/-- The open upper half-space $\{y \in \mathbb{R}^3 \mid y_2 > 0\}$. -/
def halfSpacePos : Opens Euclid3 :=
  ⟨{y : Euclid3 | 0 < y 2},
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous⟩

lemma mem_halfSpacePos {y : Euclid3} :
    y ∈ (halfSpacePos : Set Euclid3) ↔ 0 < y 2 := Iff.rfl

/-- Orthogonal reflection across the hyperplane $\{y_2 = 0\}$ in $\mathbb{R}^3$. -/
noncomputable def reflectY2 : Euclid3 ≃ₗᵢ[ℝ] Euclid3 :=
  { toLinearEquiv :=
      { toFun := fun y : Euclid3 ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then -(y 2) else y i)
        map_add' := fun x y ↦ by
          ext i; fin_cases i <;> simp; ring
        map_smul' := fun c x ↦ by
          ext i; fin_cases i <;> simp
        invFun := fun y : Euclid3 ↦
          WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then -(y 2) else y i)
        left_inv := fun y ↦ by
          ext i; fin_cases i <;> simp
        right_inv := fun y ↦ by
          ext i; fin_cases i <;> simp }
    norm_map' := fun y ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Fin.sum_univ_three]
      simp }

@[simp] lemma reflectY2_apply_zero (y : Euclid3) : reflectY2 y 0 = y 0 := by
  simp [reflectY2]

@[simp] lemma reflectY2_apply_one (y : Euclid3) : reflectY2 y 1 = y 1 := by
  simp [reflectY2]

@[simp] lemma reflectY2_apply_two (y : Euclid3) : reflectY2 y 2 = -(y 2) := by
  simp [reflectY2]

@[simp] lemma reflectY2_reflectY2 (y : Euclid3) : reflectY2 (reflectY2 y) = y := by
  ext i; fin_cases i <;> simp

lemma reflectY2_symm_eq : reflectY2.symm = reflectY2 :=
  LinearIsometryEquiv.ext fun y ↦ reflectY2.injective (by simp)

lemma reflectY2_eq_self_of_two_eq_zero {y : Euclid3} (hy : y 2 = 0) : reflectY2 y = y := by
  ext i; fin_cases i <;> simp [hy]

private lemma reflectY2_single (i : Fin 3) :
    reflectY2 (EuclideanSpace.single i (1 : ℝ)) =
      (if i = 2 then (-1 : ℝ) else 1) • EuclideanSpace.single i (1 : ℝ) := by
  ext j; fin_cases i <;> fin_cases j <;> simp

private lemma volume_hyperplane_eq_zero : volume {y : Euclid3 | y 2 = 0} = 0 := by
  let S : Submodule ℝ Euclid3 :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap
  have hset : {y : Euclid3 | y 2 = 0} = (S : Set Euclid3) := rfl
  rw [hset]
  refine Measure.addHaar_submodule volume S ?_
  intro htop
  have hmem : e2V ∈ S := htop.symm ▸ Submodule.mem_top
  change e2V 2 = 0 at hmem
  simp [e2Vec_apply] at hmem

/-- Signed reflection extension of `f` from `{y_2 > 0}` to `ℝ³`: `s = -1` gives odd extension,
`s = 1` gives even extension. -/
private noncomputable def signedExt (s : ℝ) (f : Euclid3 → ℝ) (y : Euclid3) : ℝ :=
  if 0 < y 2 then f y else if y 2 < 0 then s * f (reflectY2 y) else 0

private lemma memLp_signedExt (s : ℝ) {f : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (halfSpacePos : Set Euclid3))) :
    MemLp (signedExt s f) 2 volume := by
  have hpos_m : MeasurableSet (halfSpacePos : Set Euclid3) := halfSpacePos.isOpen.measurableSet
  have h1 : MemLp ((halfSpacePos : Set Euclid3).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hpos_m.nullMeasurableSet).2 hf
  have h2 : MemLp (fun y ↦ s * ((halfSpacePos : Set Euclid3).indicator f) (reflectY2 y))
      2 volume :=
    (h1.comp_measurePreserving reflectY2.measurePreserving).const_mul s
  refine (h1.add h2).ae_eq (Eventually.of_forall fun y ↦ ?_)
  dsimp only [signedExt, Pi.add_apply]
  by_cases hy : 0 < y 2
  · have hmem : y ∈ (halfSpacePos : Set Euclid3) := hy
    have hnot : reflectY2 y ∉ (halfSpacePos : Set Euclid3) := by
      rw [mem_halfSpacePos, reflectY2_apply_two]; linarith
    simp only [hy, ↓reduceIte, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot,
      mul_zero, add_zero]
  · by_cases hy' : y 2 < 0
    · have hnot : y ∉ (halfSpacePos : Set Euclid3) := hy
      have hmem : reflectY2 y ∈ (halfSpacePos : Set Euclid3) := by
        rw [mem_halfSpacePos, reflectY2_apply_two]; linarith
      simp only [hy, hy', ↓reduceIte, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem,
        zero_add]
    · have hy0 : y 2 = 0 := le_antisymm (not_lt.1 hy) (not_lt.1 hy')
      have hnot1 : y ∉ (halfSpacePos : Set Euclid3) := hy
      have hnot2 : reflectY2 y ∉ (halfSpacePos : Set Euclid3) := by
        rw [mem_halfSpacePos, reflectY2_apply_two, hy0, neg_zero]; exact lt_irrefl 0
      simp only [hy, hy', ↓reduceIte, Set.indicator_of_notMem hnot1,
        Set.indicator_of_notMem hnot2, mul_zero, add_zero]

private lemma signedExt_congr_ae (s : ℝ) {f g : Euclid3 → ℝ}
    (hfg : f =ᵐ[volume.restrict (halfSpacePos : Set Euclid3)] g) :
    signedExt s f =ᵐ[volume] signedExt s g := by
  have h1 : ∀ᵐ y ∂volume, y ∈ (halfSpacePos : Set Euclid3) → f y = g y :=
    (ae_restrict_iff' halfSpacePos.isOpen.measurableSet).1 hfg
  filter_upwards [h1, reflectY2.measurePreserving.quasiMeasurePreserving.ae h1] with y hy hyR
  dsimp only [signedExt]
  split_ifs with hgt hlt
  · exact hy hgt
  · have hpos : reflectY2 y ∈ (halfSpacePos : Set Euclid3) := by
      rw [mem_halfSpacePos, reflectY2_apply_two]; linarith
    exact congrArg (s * ·) (hyR hpos)
  · rfl

private noncomputable def slabChi (n : ℕ) (y : Euclid3) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * y 2 - 1)

private lemma contDiff_slabChi (n : ℕ) : ContDiff ℝ ∞ (slabChi n) := by
  have haff : ContDiff ℝ ∞ (fun y : Euclid3 ↦ ((n : ℝ) + 1) * y 2 - 1) :=
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).sub contDiff_const
  exact Real.smoothTransition.contDiff.comp haff

private lemma hasFDerivAt_slabChi (n : ℕ) (y : Euclid3) :
    HasFDerivAt (slabChi n)
      (deriv Real.smoothTransition (((n : ℝ) + 1) * y 2 - 1) •
        (((n : ℝ) + 1) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) y := by
  have hproj : HasFDerivAt (fun z : Euclid3 ↦ ((n : ℝ) + 1) * z 2 - 1)
      (((n : ℝ) + 1) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul
      ((n : ℝ) + 1)).sub_const 1
  have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (((n : ℝ) + 1) * y 2 - 1)
  exact hs.hasDerivAt.comp_hasFDerivAt y hproj

private lemma tendsto_slabChi_one {y : Euclid3} (hy : y ∈ (halfSpacePos : Set Euclid3)) :
    Tendsto (fun n ↦ slabChi n y) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / y 2)
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hn_gt : 2 / y 2 < (n : ℝ) + 1 :=
    hN.trans_le ((Nat.cast_le.2 hn).trans (le_add_of_nonneg_right zero_le_one))
  have hge1 : 1 ≤ ((n : ℝ) + 1) * y 2 - 1 := by
    have := (div_lt_iff₀ hy).1 hn_gt
    linarith
  exact Real.smoothTransition.one_of_one_le hge1

private lemma slabCutoff_testFunction (n : ℕ) (ψ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    ∃ φ : 𝓓(halfSpacePos, ℝ),
      ∀ y : Euclid3, (φ : Euclid3 → ℝ) y = slabChi n y * ψ y := by
  have hsupp : HasCompactSupport (fun y ↦ slabChi n y * ψ y) := ψ.hasCompactSupport.mul_left
  have hts : tsupport (fun y ↦ slabChi n y * ψ y) ⊆ (halfSpacePos : Set Euclid3) := by
    have hclosed : IsClosed {y : Euclid3 | 1 / ((n : ℝ) + 1) ≤ y 2} :=
      isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    have hsub1 : Function.support (fun y ↦ slabChi n y * ψ y) ⊆
        {y : Euclid3 | 1 / ((n : ℝ) + 1) ≤ y 2} := by
      intro y hy
      rw [Function.mem_support] at hy
      by_contra hlt
      simp only [mem_ofPred_eq, not_le] at hlt
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : ((n : ℝ) + 1) * y 2 - 1 ≤ 0 := by
        have := (lt_div_iff₀' hn).1 hlt
        linarith
      exact hy (by simp [slabChi, Real.smoothTransition.zero_of_nonpos hle])
    refine (closure_minimal hsub1 hclosed).trans fun y hy ↦ ?_
    simp only [mem_ofPred_eq] at hy
    exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans_le hy
  exact ⟨⟨fun y ↦ slabChi n y * ψ y, (contDiff_slabChi n).mul ψ.contDiff, hsupp, hts⟩,
    fun _ ↦ rfl⟩

private lemma tendsto_integral_slabChi_mul {a g : Euclid3 → ℝ}
    (ha_cont : Continuous a) (ha_supp : HasCompactSupport a)
    (hg : MemLp g 2 (volume.restrict (halfSpacePos : Set Euclid3))) :
    Tendsto (fun n ↦ ∫ y in (halfSpacePos : Set Euclid3), slabChi n y * a y * g y) atTop
      (𝓝 (∫ y in (halfSpacePos : Set Euclid3), a y * g y)) := by
  have ha_lp : MemLp a 2 (volume.restrict (halfSpacePos : Set Euclid3)) :=
    (ha_cont.memLp_of_hasCompactSupport (μ := volume) ha_supp).restrict
      (halfSpacePos : Set Euclid3)
  have hbound : Integrable (fun y ↦ ‖a y‖ * ‖g y‖)
      (volume.restrict (halfSpacePos : Set Euclid3)) :=
    ha_lp.norm.integrable_mul hg.norm
  refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖a y‖ * ‖g y‖)
    (fun n ↦ (((contDiff_slabChi n).continuous.mul ha_cont).aestronglyMeasurable).mul
      hg.aestronglyMeasurable)
    hbound (fun n ↦ Eventually.of_forall fun y ↦ ?_) ?_
  · rw [norm_mul, norm_mul, Real.norm_eq_abs]
    dsimp only [slabChi]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc Real.smoothTransition (((n : ℝ) + 1) * y 2 - 1) * ‖a y‖ * ‖g y‖
        ≤ 1 * ‖a y‖ * ‖g y‖ := by gcongr; exact Real.smoothTransition.le_one _
      _ = ‖a y‖ * ‖g y‖ := by rw [one_mul]
  · filter_upwards [ae_restrict_mem halfSpacePos.isOpen.measurableSet] with y hy
    simpa using ((tendsto_slabChi_one hy).mul_const (a y)).mul_const (g y)

private lemma continuous_lineDeriv_testFunction
    (ψ : 𝓓((⊤ : Opens Euclid3), ℝ)) (v : Euclid3) :
    Continuous (fun y ↦ lineDeriv ℝ (ψ : Euclid3 → ℝ) y v) := by
  have hEq : (fun y ↦ lineDeriv ℝ (ψ : Euclid3 → ℝ) y v) =
      fun y ↦ fderiv ℝ (ψ : Euclid3 → ℝ) y v :=
    funext fun y ↦ (ψ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  rw [hEq]
  exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp
    (ψ.contDiff.continuous_fderiv (by simp))

private lemma hasCompactSupport_lineDeriv_testFunction (ψ : 𝓓((⊤ : Opens Euclid3), ℝ))
    (v : Euclid3) :
    HasCompactSupport (fun y ↦ lineDeriv ℝ (ψ : Euclid3 → ℝ) y v) := by
  have hEq : (fun y ↦ lineDeriv ℝ (ψ : Euclid3 → ℝ) y v) =
      (fun L : Euclid3 →L[ℝ] ℝ ↦ L v) ∘ fderiv ℝ (ψ : Euclid3 → ℝ) :=
    funext fun y ↦ (ψ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  rw [hEq]
  exact (ψ.hasCompactSupport.fderiv ℝ).comp_left rfl

private lemma memLp_inner_gradient_halfSpace (F : TauCeti.W1p volume halfSpacePos 2)
    (v : Euclid3) :
    MemLp (fun y ↦ ⟪TauCeti.W1p.gradient F y, v⟫_ℝ) 2
      (volume.restrict (halfSpacePos : Set Euclid3)) :=
  ((innerSL ℝ v).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient F))).ae_eq
    (Eventually.of_forall fun y ↦ by simp [real_inner_comm])

/-- Tangential integration by parts on the upper half-space for any `F ∈ W^{1,2}(ℝ³_+)` and any
whole-space test function `ψ ∈ C_c^∞(ℝ³)`. -/
private lemma integral_halfSpace_lineDeriv_tangential (F : TauCeti.W1p volume halfSpacePos 2)
    (i : Fin 3) (hi : i ≠ 2) (ψ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    ∫ y in (halfSpacePos : Set Euclid3),
        lineDeriv ℝ (ψ : Euclid3 → ℝ) y (EuclideanSpace.single i 1) * TauCeti.W1p.value F y =
      -∫ y in (halfSpacePos : Set Euclid3),
        (ψ : Euclid3 → ℝ) y *
          ⟪TauCeti.W1p.gradient F y, EuclideanSpace.single i 1⟫_ℝ := by
  let ei : Euclid3 := EuclideanSpace.single i 1
  have hei2 : ei 2 = 0 := by simp [ei, hi.symm]
  have hwd : TauCeti.HasWeakLineDerivOn volume halfSpacePos (TauCeti.W1p.value F)
      (fun y ↦ ⟪TauCeti.W1p.gradient F y, ei⟫_ℝ) ei := by
    simpa [innerSL_apply_apply, real_inner_comm] using
      (TauCeti.W1p.hasWeakFDerivOn F).hasWeakLineDerivOn ei
  have hstep : ∀ n : ℕ,
      ∫ y in (halfSpacePos : Set Euclid3),
          slabChi n y * lineDeriv ℝ (ψ : Euclid3 → ℝ) y ei * TauCeti.W1p.value F y =
        -∫ y in (halfSpacePos : Set Euclid3),
          slabChi n y * (ψ : Euclid3 → ℝ) y * ⟪TauCeti.W1p.gradient F y, ei⟫_ℝ := by
    intro n
    obtain ⟨φ, hφ⟩ := slabCutoff_testFunction n ψ
    have hibp := hwd.integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ ei,
      ← TauCeti.setIntegral_smul_eq_integral_smul φ] at hibp
    have hφ_eq : (φ : Euclid3 → ℝ) = slabChi n * (ψ : Euclid3 → ℝ) := funext hφ
    have hld : ∀ y, lineDeriv ℝ (φ : Euclid3 → ℝ) y ei =
        slabChi n y * lineDeriv ℝ (ψ : Euclid3 → ℝ) y ei := fun y ↦ by
      rw [hφ_eq]
      have hψd : DifferentiableAt ℝ (ψ : Euclid3 → ℝ) y :=
        ψ.contDiff.differentiable (by simp) y
      have hmul := ((hasFDerivAt_slabChi n y).mul hψd.hasFDerivAt).hasLineDerivAt ei
      rw [hmul.lineDeriv, hψd.lineDeriv_eq_fderiv]
      simp [hei2]
    have hl : (∫ y in (halfSpacePos : Set Euclid3),
        lineDeriv ℝ (φ : Euclid3 → ℝ) y ei • TauCeti.W1p.value F y) =
        ∫ y in (halfSpacePos : Set Euclid3),
          slabChi n y * lineDeriv ℝ (ψ : Euclid3 → ℝ) y ei * TauCeti.W1p.value F y :=
      setIntegral_congr_fun halfSpacePos.isOpen.measurableSet fun y _ ↦ by
        rw [hld y, smul_eq_mul]
    have hr : (∫ y in (halfSpacePos : Set Euclid3),
        (φ : Euclid3 → ℝ) y • ⟪TauCeti.W1p.gradient F y, ei⟫_ℝ) =
        ∫ y in (halfSpacePos : Set Euclid3),
          slabChi n y * (ψ : Euclid3 → ℝ) y * ⟪TauCeti.W1p.gradient F y, ei⟫_ℝ :=
      setIntegral_congr_fun halfSpacePos.isOpen.measurableSet fun y _ ↦ by
        rw [hφ y, smul_eq_mul]
    rw [← hl, ← hr, hibp]
  have hLHS := tendsto_integral_slabChi_mul (continuous_lineDeriv_testFunction ψ ei)
    (hasCompactSupport_lineDeriv_testFunction ψ ei) (Lp.memLp (TauCeti.W1p.value F))
  have hRHS := (tendsto_integral_slabChi_mul ψ.contDiff.continuous ψ.hasCompactSupport
    (memLp_inner_gradient_halfSpace F ei)).neg
  exact tendsto_nhds_unique hLHS (by simpa only [← hstep] using hRHS)

/-- Normal integration by parts on the upper half-space for any `F ∈ W^{1,2}(ℝ³_+)` and any
whole-space test function `ψ ∈ C_c^∞(ℝ³)` vanishing on `{y_2 = 0}`. -/
private lemma integral_halfSpace_lineDeriv_normal_of_zero_boundary
    (F : TauCeti.W1p volume halfSpacePos 2) (ψ : 𝓓((⊤ : Opens Euclid3), ℝ))
    (hψ0 : ∀ y : Euclid3, y 2 = 0 → (ψ : Euclid3 → ℝ) y = 0) :
    ∫ y in (halfSpacePos : Set Euclid3),
        lineDeriv ℝ (ψ : Euclid3 → ℝ) y e2V * TauCeti.W1p.value F y =
      -∫ y in (halfSpacePos : Set Euclid3),
        (ψ : Euclid3 → ℝ) y * ⟪TauCeti.W1p.gradient F y, e2V⟫_ℝ := by
  let dχ : ℕ → Euclid3 → ℝ := fun n y ↦
    ((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * y 2 - 1)
  have hwd : TauCeti.HasWeakLineDerivOn volume halfSpacePos (TauCeti.W1p.value F)
      (fun y ↦ ⟪TauCeti.W1p.gradient F y, e2V⟫_ℝ) e2V := by
    simpa [innerSL_apply_apply, real_inner_comm] using
      (TauCeti.W1p.hasWeakFDerivOn F).hasWeakLineDerivOn e2V
  obtain ⟨M₁, hM₁⟩ :=
    ((ψ.contDiff.continuous_fderiv (by simp)).norm).bddAbove_range_of_hasCompactSupport
      ((ψ.hasCompactSupport.fderiv ℝ).norm)
  let K : ℝ := max M₁ 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hψ_fderiv_le : ∀ y, ‖fderiv ℝ (ψ : Euclid3 → ℝ) y‖ ≤ K := fun y ↦
    (hM₁ ⟨y, rfl⟩).trans (le_max_left _ _)
  have hψ_lip : LipschitzWith ⟨K, hK_nn⟩ (ψ : Euclid3 → ℝ) :=
    lipschitzWith_of_nnNorm_fderiv_le (ψ.contDiff.differentiable (by simp))
      (fun y ↦ by exact_mod_cast hψ_fderiv_le y)
  have hψ_bd_y2 : ∀ y : Euclid3, |(ψ : Euclid3 → ℝ) y| ≤ K * |y 2| := fun y ↦ by
    let y₀ : Euclid3 := y - y 2 • e2V
    have hy₀2 : y₀ 2 = 0 := by simp [y₀, e2Vec_apply]
    have hdist : ‖y - y₀‖ = |y 2| := by
      have hsub : y - y₀ = y 2 • e2V := by simp [y₀]
      rw [hsub, norm_smul, Real.norm_eq_abs, norm_e2V, mul_one]
    have hlip := hψ_lip.dist_le_mul y y₀
    rw [Real.dist_eq, hψ0 y₀ hy₀2, sub_zero, dist_eq_norm, hdist] at hlip
    exact hlip
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL₁_nn : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
  obtain ⟨ρ, hρ_cd, hρ_range, hρ_one, hρ_supp, -⟩ :=
    ψ.hasCompactSupport.isCompact.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := fun y ↦ (hρ_range (mem_range_self y)).1
  have hdom_int : Integrable (fun y ↦ (2 * L₁ * K) * (ρ y * ‖TauCeti.W1p.value F y‖))
      (volume.restrict (halfSpacePos : Set Euclid3)) := by
    have hρ_lp : MemLp ρ 2 (volume.restrict (halfSpacePos : Set Euclid3)) :=
      (hρ_cd.continuous.memLp_of_hasCompactSupport (μ := volume) hρ_supp).restrict
        (halfSpacePos : Set Euclid3)
    exact (hρ_lp.integrable_mul (Lp.memLp (TauCeti.W1p.value F)).norm).const_mul (2 * L₁ * K)
  have hrem_bd : ∀ n y, y ∈ (halfSpacePos : Set Euclid3) →
      ‖dχ n y * (ψ : Euclid3 → ℝ) y * TauCeti.W1p.value F y‖ ≤
        (2 * L₁ * K) * (ρ y * ‖TauCeti.W1p.value F y‖) := by
    intro n y hy
    by_cases hy_ts : y ∈ tsupport (ψ : Euclid3 → ℝ)
    · have hρ1 : ρ y = 1 := interior_subset (hρ_one hy_ts)
      rw [hρ1, one_mul]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      by_cases hy_big : 2 / ((n : ℝ) + 1) < y 2
      · have hgt1 : 1 < ((n : ℝ) + 1) * y 2 - 1 := by
          have := (div_lt_iff₀' hn).1 hy_big
          linarith
        have hd0 : dχ n y = 0 := by simp [dχ, Real.smoothTransition.deriv_of_one_le hgt1.le]
        rw [hd0, zero_mul, zero_mul, norm_zero]
        positivity
      · have hy_le : y 2 ≤ 2 / ((n : ℝ) + 1) := not_lt.1 hy_big
        have hd_le : |dχ n y| ≤ ((n : ℝ) + 1) * L₁ := by
          rw [abs_mul, abs_of_pos hn]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using hL₁ (((n : ℝ) + 1) * y 2 - 1)) hn.le
        have hψ_le : |(ψ : Euclid3 → ℝ) y| ≤ K * (2 / ((n : ℝ) + 1)) := by
          have hy_pos : 0 < y 2 := hy
          have := hψ_bd_y2 y
          rw [abs_of_pos hy_pos] at this
          exact this.trans (mul_le_mul_of_nonneg_left hy_le hK_nn)
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hprod : |dχ n y| * |(ψ : Euclid3 → ℝ) y| ≤ 2 * L₁ * K := by
          calc |dχ n y| * |(ψ : Euclid3 → ℝ) y|
              ≤ (((n : ℝ) + 1) * L₁) * (K * (2 / ((n : ℝ) + 1))) :=
                mul_le_mul hd_le hψ_le (abs_nonneg _) (by positivity)
            _ = 2 * L₁ * K := by field_simp [hn.ne']
        exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hy_ts, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (hρ_nonneg y) (norm_nonneg _))
  have hcont_dχ : ∀ n, Continuous (dχ n) := fun n ↦
    continuous_const.mul
      (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
        ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).sub
          continuous_const))
  have hstep : ∀ n : ℕ,
      (∫ y in (halfSpacePos : Set Euclid3),
          slabChi n y * lineDeriv ℝ (ψ : Euclid3 → ℝ) y e2V * TauCeti.W1p.value F y) +
      (∫ y in (halfSpacePos : Set Euclid3),
          dχ n y * (ψ : Euclid3 → ℝ) y * TauCeti.W1p.value F y) =
        -∫ y in (halfSpacePos : Set Euclid3),
          slabChi n y * (ψ : Euclid3 → ℝ) y * ⟪TauCeti.W1p.gradient F y, e2V⟫_ℝ := by
    intro n
    obtain ⟨φ, hφ⟩ := slabCutoff_testFunction n ψ
    have hibp := hwd.integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ e2V,
      ← TauCeti.setIntegral_smul_eq_integral_smul φ] at hibp
    have hφ_eq : (φ : Euclid3 → ℝ) = slabChi n * (ψ : Euclid3 → ℝ) := funext hφ
    have hld : ∀ y, lineDeriv ℝ (φ : Euclid3 → ℝ) y e2V =
        slabChi n y * lineDeriv ℝ (ψ : Euclid3 → ℝ) y e2V + dχ n y * ψ y := fun y ↦ by
      rw [hφ_eq]
      have hψd : DifferentiableAt ℝ (ψ : Euclid3 → ℝ) y :=
        ψ.contDiff.differentiable (by simp) y
      have hmul := (((hasFDerivAt_slabChi n y).mul hψd.hasFDerivAt).hasLineDerivAt e2V).lineDeriv
      rw [hmul, hψd.lineDeriv_eq_fderiv]
      simp [dχ, e2Vec_apply, mul_comm]
    have hint1 : Integrable (fun y ↦
        slabChi n y * lineDeriv ℝ (ψ : Euclid3 → ℝ) y e2V * TauCeti.W1p.value F y)
        (volume.restrict (halfSpacePos : Set Euclid3)) := by
      have ha_lp : MemLp (fun y ↦ slabChi n y * lineDeriv ℝ (ψ : Euclid3 → ℝ) y e2V) 2
          (volume.restrict (halfSpacePos : Set Euclid3)) :=
        (((contDiff_slabChi n).continuous.mul
          (continuous_lineDeriv_testFunction ψ e2V)).memLp_of_hasCompactSupport (μ := volume)
          (hasCompactSupport_lineDeriv_testFunction ψ e2V).mul_left).restrict
          (halfSpacePos : Set Euclid3)
      exact ha_lp.integrable_mul (Lp.memLp (TauCeti.W1p.value F))
    have hint2 : Integrable (fun y ↦ dχ n y * (ψ : Euclid3 → ℝ) y * TauCeti.W1p.value F y)
        (volume.restrict (halfSpacePos : Set Euclid3)) :=
      hdom_int.mono'
        (((hcont_dχ n).mul ψ.contDiff.continuous).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _))
        (by filter_upwards [ae_restrict_mem halfSpacePos.isOpen.measurableSet] with y hy
            exact hrem_bd n y hy)
    rw [← integral_add hint1 hint2]
    have hl : (∫ y in (halfSpacePos : Set Euclid3),
        lineDeriv ℝ (φ : Euclid3 → ℝ) y e2V • TauCeti.W1p.value F y) =
        ∫ y in (halfSpacePos : Set Euclid3),
          (slabChi n y * lineDeriv ℝ (ψ : Euclid3 → ℝ) y e2V * TauCeti.W1p.value F y +
            dχ n y * (ψ : Euclid3 → ℝ) y * TauCeti.W1p.value F y) :=
      setIntegral_congr_fun halfSpacePos.isOpen.measurableSet fun y _ ↦ by
        rw [hld y, smul_eq_mul, add_mul]
    have hr : (∫ y in (halfSpacePos : Set Euclid3),
        (φ : Euclid3 → ℝ) y • ⟪TauCeti.W1p.gradient F y, e2V⟫_ℝ) =
        ∫ y in (halfSpacePos : Set Euclid3),
          slabChi n y * (ψ : Euclid3 → ℝ) y * ⟪TauCeti.W1p.gradient F y, e2V⟫_ℝ :=
      setIntegral_congr_fun halfSpacePos.isOpen.measurableSet fun y _ ↦ by
        rw [hφ y, smul_eq_mul]
    rw [← hl, ← hr, hibp]
  have hLHS1 := tendsto_integral_slabChi_mul (continuous_lineDeriv_testFunction ψ e2V)
    (hasCompactSupport_lineDeriv_testFunction ψ e2V) (Lp.memLp (TauCeti.W1p.value F))
  have hLHS2 : Tendsto (fun n ↦ ∫ y in (halfSpacePos : Set Euclid3),
        dχ n y * (ψ : Euclid3 → ℝ) y * TauCeti.W1p.value F y) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in (halfSpacePos : Set Euclid3), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ (2 * L₁ * K) * (ρ y * ‖TauCeti.W1p.value F y‖))
      (fun n ↦ ((hcont_dχ n).mul ψ.contDiff.continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _))
      hdom_int
      (fun n ↦ by
        filter_upwards [ae_restrict_mem halfSpacePos.isOpen.measurableSet] with y hy
        exact hrem_bd n y hy)
      ?_
    filter_upwards [ae_restrict_mem halfSpacePos.isOpen.measurableSet] with y hy
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / y 2)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hn_gt : 2 / y 2 < (n : ℝ) + 1 :=
      hN.trans_le ((Nat.cast_le.2 hn).trans (le_add_of_nonneg_right zero_le_one))
    have hgt1 : 1 < ((n : ℝ) + 1) * y 2 - 1 := by
      have := (div_lt_iff₀ hy).1 hn_gt
      linarith
    simp [dχ, Real.smoothTransition.deriv_of_one_le hgt1.le]
  have hRHS := (tendsto_integral_slabChi_mul ψ.contDiff.continuous ψ.hasCompactSupport
    (memLp_inner_gradient_halfSpace F e2V)).neg
  have hsum := hLHS1.add hLHS2
  rw [add_zero] at hsum
  exact tendsto_nhds_unique hsum (by simpa only [← hstep] using hRHS)

private lemma integral_split_halfSpace (g : Euclid3 → ℝ) (hg : Integrable g volume) :
    ∫ y, g y =
      (∫ y in (halfSpacePos : Set Euclid3), g y) +
      (∫ y in (halfSpacePos : Set Euclid3), g (reflectY2 y)) := by
  have hneg_m : MeasurableSet {y : Euclid3 | y 2 < 0} :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      continuous_const).measurableSet
  have hdisj : Disjoint (halfSpacePos : Set Euclid3) {y : Euclid3 | y 2 < 0} :=
    Set.disjoint_left.2 fun y h1 h2 ↦ not_lt.2 (le_of_lt (mem_halfSpacePos.1 h1)) h2
  have hunion : volume ((halfSpacePos : Set Euclid3) ∪ {y : Euclid3 | y 2 < 0})ᶜ = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) volume_hyperplane_eq_zero
    simp only [mem_compl_iff, mem_union, mem_halfSpacePos, mem_ofPred_eq, not_or, not_lt] at hy ⊢
    exact le_antisymm hy.1 hy.2
  have htot : ∫ y, g y =
      ∫ y in (halfSpacePos : Set Euclid3) ∪ {y : Euclid3 | y 2 < 0}, g y := by
    have hres : volume.restrict ((halfSpacePos : Set Euclid3) ∪ {y : Euclid3 | y 2 < 0}) =
        volume :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hunion)
    rw [hres]
  rw [htot, setIntegral_union hdisj hneg_m hg.integrableOn hg.integrableOn]
  congr 1
  have himg : reflectY2 '' (halfSpacePos : Set Euclid3) = {y : Euclid3 | y 2 < 0} := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_halfSpacePos] at hz
      simp only [mem_ofPred_eq, reflectY2_apply_two]
      linarith
    · intro hy
      refine ⟨reflectY2 y, ?_, reflectY2_reflectY2 y⟩
      rw [mem_halfSpacePos, reflectY2_apply_two]
      simp only [mem_ofPred_eq] at hy
      linarith
  rw [← himg, reflectY2.measurePreserving.setIntegral_image_emb
    reflectY2.toHomeomorph.isOpenEmbedding.measurableEmbedding]

private lemma testFunction_comp_reflectY2 (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    ∃ φR : 𝓓((⊤ : Opens Euclid3), ℝ),
      ∀ y, (φR : Euclid3 → ℝ) y = φ (reflectY2 y) :=
  ⟨⟨fun y ↦ φ (reflectY2 y), φ.contDiff.comp reflectY2.contDiff,
    φ.hasCompactSupport.comp_homeomorph reflectY2.toHomeomorph, subset_univ _⟩, fun _ ↦ rfl⟩

private lemma lineDeriv_comp_reflectY2 (φ : 𝓓((⊤ : Opens Euclid3), ℝ))
    (i : Fin 3) (y : Euclid3) :
    lineDeriv ℝ (fun z ↦ (φ : Euclid3 → ℝ) (reflectY2 z)) y (EuclideanSpace.single i 1) =
      (if i = 2 then (-1 : ℝ) else 1) *
        lineDeriv ℝ (φ : Euclid3 → ℝ) (reflectY2 y) (EuclideanSpace.single i 1) := by
  have hd : DifferentiableAt ℝ (φ : Euclid3 → ℝ) (reflectY2 y) :=
    φ.contDiff.differentiable (by simp) (reflectY2 y)
  have hcomp : HasFDerivAt (fun z ↦ (φ : Euclid3 → ℝ) (reflectY2 z))
      ((fderiv ℝ (φ : Euclid3 → ℝ) (reflectY2 y)).comp reflectY2.toContinuousLinearMap) y :=
    hd.hasFDerivAt.comp y reflectY2.toContinuousLinearMap.hasFDerivAt
  rw [(hcomp.hasLineDerivAt (EuclideanSpace.single i 1)).lineDeriv, hd.lineDeriv_eq_fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ (φ : Euclid3 → ℝ) (reflectY2 y) (reflectY2 (EuclideanSpace.single i 1)) = _
  rw [reflectY2_single i, map_smul, smul_eq_mul]

private lemma integrable_lineDeriv_mul_of_memLp
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) (v : Euclid3)
    {u : Euclid3 → ℝ} (hu : MemLp u 2 volume) :
    Integrable (fun y ↦ lineDeriv ℝ (φ : Euclid3 → ℝ) y v • u y) volume := by
  have hφ_lp : MemLp (fun y ↦ lineDeriv ℝ (φ : Euclid3 → ℝ) y v) 2 volume :=
    (continuous_lineDeriv_testFunction φ v).memLp_of_hasCompactSupport (μ := volume)
      (hasCompactSupport_lineDeriv_testFunction φ v)
  exact (hφ_lp.integrable_mul hu).congr
    (Eventually.of_forall fun y ↦ by simp [Pi.mul_apply, smul_eq_mul])

private lemma integrable_testFunction_mul_of_memLp (φ : 𝓓((⊤ : Opens Euclid3), ℝ))
    {g : Euclid3 → ℝ} (hg : MemLp g 2 volume) :
    Integrable (fun y ↦ (φ : Euclid3 → ℝ) y • g y) volume := by
  have hφ_lp : MemLp (φ : Euclid3 → ℝ) 2 volume :=
    φ.contDiff.continuous.memLp_of_hasCompactSupport (μ := volume) φ.hasCompactSupport
  exact (hφ_lp.integrable_mul hg).congr
    (Eventually.of_forall fun y ↦ by simp [Pi.mul_apply, smul_eq_mul])

private lemma integral_halfSpace_signed_combine (s : ℝ) {a g : Euclid3 → ℝ}
    (hint : Integrable (fun y ↦ a y • signedExt s g y) volume) :
    (∫ y in (halfSpacePos : Set Euclid3), a y • signedExt s g y) +
      (∫ y in (halfSpacePos : Set Euclid3),
        a (reflectY2 y) • signedExt s g (reflectY2 y)) =
      ∫ y in (halfSpacePos : Set Euclid3), (a y + s * a (reflectY2 y)) * g y := by
  have hintR : IntegrableOn (fun y ↦ a (reflectY2 y) • signedExt s g (reflectY2 y))
      (halfSpacePos : Set Euclid3) volume :=
    (reflectY2.measurePreserving.integrable_comp_of_integrable hint).integrableOn
  rw [← integral_add hint.integrableOn hintR]
  refine setIntegral_congr_fun halfSpacePos.isOpen.measurableSet fun y hy ↦ ?_
  have hneg : (reflectY2 y) 2 < 0 := by
    rw [reflectY2_apply_two]
    linarith [mem_halfSpacePos.1 hy]
  have hnot : ¬ 0 < (reflectY2 y) 2 := not_lt.2 hneg.le
  simp only [signedExt, mem_halfSpacePos.1 hy, ↓reduceIte, hnot, hneg, reflectY2_reflectY2,
    smul_eq_mul]
  ring

private lemma hasWeakLineDerivOn_signedExt_tangential (s : ℝ)
    (F : TauCeti.W1p volume halfSpacePos 2) (i : Fin 3) (hi : i ≠ 2) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (signedExt s (TauCeti.W1p.value F))
      (signedExt s (fun y ↦ ⟪TauCeti.W1p.gradient F y, EuclideanSpace.single i 1⟫_ℝ))
      (EuclideanSpace.single i 1) := by
  have hu_lp := memLp_signedExt s (Lp.memLp (TauCeti.W1p.value F))
  have hg_lp := memLp_signedExt s (memLp_inner_gradient_halfSpace F (EuclideanSpace.single i 1))
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hu_lp.locallyIntegrable (by simp) |>.locallyIntegrableOn _,
    hg_lp.locallyIntegrable (by simp) |>.locallyIntegrableOn _, fun φ ↦ ?_⟩
  obtain ⟨φR, hφR⟩ := testFunction_comp_reflectY2 φ
  let ψ : 𝓓((⊤ : Opens Euclid3), ℝ) := φ + s • φR
  have hψ_val : ∀ y, (ψ : Euclid3 → ℝ) y = φ y + s * φ (reflectY2 y) := fun y ↦ by
    simp [ψ, hφR]
  have hψ_ld : ∀ y, lineDeriv ℝ (ψ : Euclid3 → ℝ) y (EuclideanSpace.single i 1) =
      lineDeriv ℝ (φ : Euclid3 → ℝ) y (EuclideanSpace.single i 1) +
        s * lineDeriv ℝ (φ : Euclid3 → ℝ) (reflectY2 y) (EuclideanSpace.single i 1) := by
    intro y
    have hφd : DifferentiableAt ℝ (φ : Euclid3 → ℝ) y :=
      φ.contDiff.differentiable (by simp) y
    have hφRd : DifferentiableAt ℝ (φR : Euclid3 → ℝ) y :=
      φR.contDiff.differentiable (by simp) y
    have hφR_eq : (φR : Euclid3 → ℝ) = fun z ↦ φ (reflectY2 z) := funext hφR
    have h2' := lineDeriv_comp_reflectY2 φ i y
    simp only [hi, ↓reduceIte, one_mul, ← hφR_eq] at h2'
    have hψ_fun :
        (ψ : Euclid3 → ℝ) = (φ : Euclid3 → ℝ) + s • (φR : Euclid3 → ℝ) :=
      funext fun z ↦ by simp [ψ]
    have hadd := ((hφd.hasFDerivAt.add (hφRd.hasFDerivAt.const_smul s)).hasLineDerivAt
      (EuclideanSpace.single i 1)).lineDeriv
    rw [hψ_fun, hadd]
    change fderiv ℝ (φ : Euclid3 → ℝ) y (EuclideanSpace.single i 1) +
      s * fderiv ℝ (φR : Euclid3 → ℝ) y (EuclideanSpace.single i 1) = _
    rw [← hφd.lineDeriv_eq_fderiv, ← hφRd.lineDeriv_eq_fderiv, h2']
  have hintL := integrable_lineDeriv_mul_of_memLp φ (EuclideanSpace.single i 1) hu_lp
  have hintR := integrable_testFunction_mul_of_memLp φ hg_lp
  rw [integral_split_halfSpace _ hintL, integral_split_halfSpace _ hintR,
    integral_halfSpace_signed_combine s hintL, integral_halfSpace_signed_combine s hintR]
  have h1 : (∫ y in (halfSpacePos : Set Euclid3),
      (lineDeriv ℝ (φ : Euclid3 → ℝ) y (EuclideanSpace.single i 1) +
        s * lineDeriv ℝ (φ : Euclid3 → ℝ) (reflectY2 y) (EuclideanSpace.single i 1)) *
        TauCeti.W1p.value F y) =
      ∫ y in (halfSpacePos : Set Euclid3),
        lineDeriv ℝ (ψ : Euclid3 → ℝ) y (EuclideanSpace.single i 1) *
          TauCeti.W1p.value F y :=
    setIntegral_congr_fun halfSpacePos.isOpen.measurableSet fun y _ ↦ by rw [hψ_ld y]
  have h2 : (∫ y in (halfSpacePos : Set Euclid3),
      ((φ : Euclid3 → ℝ) y + s * (φ : Euclid3 → ℝ) (reflectY2 y)) *
        ⟪TauCeti.W1p.gradient F y, EuclideanSpace.single i 1⟫_ℝ) =
      ∫ y in (halfSpacePos : Set Euclid3),
        (ψ : Euclid3 → ℝ) y *
          ⟪TauCeti.W1p.gradient F y, EuclideanSpace.single i 1⟫_ℝ :=
    setIntegral_congr_fun halfSpacePos.isOpen.measurableSet fun y _ ↦ by rw [hψ_val y]
  rw [h1, h2]
  exact integral_halfSpace_lineDeriv_tangential F i hi ψ

private lemma hasWeakLineDerivOn_evenExt_normal (F : TauCeti.W1p volume halfSpacePos 2) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (signedExt 1 (TauCeti.W1p.value F))
      (signedExt (-1) (fun y ↦ ⟪TauCeti.W1p.gradient F y, e2V⟫_ℝ)) e2V := by
  have hu_lp := memLp_signedExt 1 (Lp.memLp (TauCeti.W1p.value F))
  have hg_lp := memLp_signedExt (-1) (memLp_inner_gradient_halfSpace F e2V)
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hu_lp.locallyIntegrable (by simp) |>.locallyIntegrableOn _,
    hg_lp.locallyIntegrable (by simp) |>.locallyIntegrableOn _, fun φ ↦ ?_⟩
  obtain ⟨φR, hφR⟩ := testFunction_comp_reflectY2 φ
  let ψ : 𝓓((⊤ : Opens Euclid3), ℝ) := φ - φR
  have hψ_val : ∀ y, (ψ : Euclid3 → ℝ) y = φ y - φ (reflectY2 y) := fun y ↦ by
    simp [ψ, hφR]
  have hψ0 : ∀ y : Euclid3, y 2 = 0 → (ψ : Euclid3 → ℝ) y = 0 := fun y hy ↦ by
    rw [hψ_val y, reflectY2_eq_self_of_two_eq_zero hy, sub_self]
  have hψ_ld : ∀ y, lineDeriv ℝ (ψ : Euclid3 → ℝ) y e2V =
      lineDeriv ℝ (φ : Euclid3 → ℝ) y e2V +
        lineDeriv ℝ (φ : Euclid3 → ℝ) (reflectY2 y) e2V := fun y ↦ by
    have hφd : DifferentiableAt ℝ (φ : Euclid3 → ℝ) y :=
      φ.contDiff.differentiable (by simp) y
    have hφRd : DifferentiableAt ℝ (φR : Euclid3 → ℝ) y :=
      φR.contDiff.differentiable (by simp) y
    have hφR_eq : (φR : Euclid3 → ℝ) = fun z ↦ φ (reflectY2 z) := funext hφR
    have h2' := lineDeriv_comp_reflectY2 φ 2 y
    simp only [↓reduceIte, neg_one_mul, ← hφR_eq] at h2'
    change lineDeriv ℝ (φR : Euclid3 → ℝ) y e2V =
      -lineDeriv ℝ (φ : Euclid3 → ℝ) (reflectY2 y) e2V at h2'
    have hψ_fun : (ψ : Euclid3 → ℝ) = (φ : Euclid3 → ℝ) - (φR : Euclid3 → ℝ) :=
      funext fun z ↦ by simp [ψ]
    have hsub := ((hφd.hasFDerivAt.sub hφRd.hasFDerivAt).hasLineDerivAt e2V).lineDeriv
    rw [hψ_fun, hsub]
    change fderiv ℝ (φ : Euclid3 → ℝ) y e2V -
      fderiv ℝ (φR : Euclid3 → ℝ) y e2V = _
    rw [← hφd.lineDeriv_eq_fderiv, ← hφRd.lineDeriv_eq_fderiv, h2', sub_neg_eq_add]
  have hintL := integrable_lineDeriv_mul_of_memLp φ e2V hu_lp
  have hintR := integrable_testFunction_mul_of_memLp φ hg_lp
  rw [integral_split_halfSpace _ hintL, integral_split_halfSpace _ hintR,
    integral_halfSpace_signed_combine 1 hintL, integral_halfSpace_signed_combine (-1) hintR]
  have h1 : (∫ y in (halfSpacePos : Set Euclid3),
      (lineDeriv ℝ (φ : Euclid3 → ℝ) y e2V +
        1 * lineDeriv ℝ (φ : Euclid3 → ℝ) (reflectY2 y) e2V) *
        TauCeti.W1p.value F y) =
      ∫ y in (halfSpacePos : Set Euclid3),
        lineDeriv ℝ (ψ : Euclid3 → ℝ) y e2V * TauCeti.W1p.value F y :=
    setIntegral_congr_fun halfSpacePos.isOpen.measurableSet fun y _ ↦ by
      rw [one_mul, hψ_ld y]
  have h2 : (∫ y in (halfSpacePos : Set Euclid3),
      ((φ : Euclid3 → ℝ) y + (-1) * (φ : Euclid3 → ℝ) (reflectY2 y)) *
        ⟪TauCeti.W1p.gradient F y, e2V⟫_ℝ) =
      ∫ y in (halfSpacePos : Set Euclid3),
        (ψ : Euclid3 → ℝ) y * ⟪TauCeti.W1p.gradient F y, e2V⟫_ℝ :=
    setIntegral_congr_fun halfSpacePos.isOpen.measurableSet fun y _ ↦ by
      rw [hψ_val y]; ring
  rw [h1, h2]
  exact integral_halfSpace_lineDeriv_normal_of_zero_boundary F ψ hψ0

/-- Precomposition by reflection `reflectY2` on whole-space `W^{2,2}(ℝ³)`. -/
private noncomputable def pullReflectWkp :
    TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2 →L[ℝ]
      TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2 :=
  TauCeti.Wkp.compL
    (TauCeti.Wkp.IsChangeOfVariables.continuousLinearEquiv
      (U := (⊤ : Opens Euclid3)) (V := (⊤ : Opens Euclid3)) (k := 2)
      reflectY2.toContinuousLinearEquiv (mapsTo_univ _ _))

private lemma value_pullReflectWkp_ae (u : TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2) :
    (TauCeti.Wkp.value 2 (pullReflectWkp u) : Euclid3 → ℝ) =ᵐ[volume]
      fun y ↦ TauCeti.Wkp.value 2 u (reflectY2 y) := by
  dsimp only [pullReflectWkp]
  have h := TauCeti.Wkp.value_compL_ae
    (TauCeti.Wkp.IsChangeOfVariables.continuousLinearEquiv
      (U := (⊤ : Opens Euclid3)) (V := (⊤ : Opens Euclid3)) (k := 2)
      reflectY2.toContinuousLinearEquiv (mapsTo_univ _ _)) u
  simpa only [Opens.coe_top, Measure.restrict_univ,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h

/-- Odd reflection across `{y_2 = 0}` lifts any `W ∈ W^{2,2}(ℝ³_+)` with zero boundary trace
(`W ∈ H¹₀(ℝ³_+)`) to an odd `W_odd ∈ W^{2,2}(ℝ³)` agreeing with `W` on `ℝ³_+`. -/
private lemma exists_odd_reflection_wkp_two (W : TauCeti.Wkp volume halfSpacePos 2 2)
    (hW0 : TauCeti.Wkp.lowerOrder 1 W ∈ TauCeti.w1p0Submodule volume halfSpacePos 2) :
    ∃ W_odd : TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2,
      TauCeti.Wkp.restrictL le_top 2 W_odd = W ∧
      pullReflectWkp W_odd = -W_odd := by
  let u₀ : TauCeti.W1p volume (⊤ : Opens Euclid3) 2 :=
    (TauCeti.W1p0.extendByZeroL (Omega := halfSpacePos) (Omega' := ⊤) le_top
      ⟨TauCeti.Wkp.lowerOrder 1 W, hW0⟩ : TauCeti.W1p volume (⊤ : Opens Euclid3) 2)
  have hR_cov := TauCeti.Wkp.IsChangeOfVariables.continuousLinearEquiv
    (U := (⊤ : Opens Euclid3)) (V := (⊤ : Opens Euclid3)) (k := 1)
    reflectY2.toContinuousLinearEquiv (mapsTo_univ _ _)
  let pullR1 : TauCeti.W1p volume (⊤ : Opens Euclid3) 2 →L[ℝ]
      TauCeti.W1p volume (⊤ : Opens Euclid3) 2 :=
    TauCeti.W1p.compL reflectY2.toContinuousLinearEquiv (by simp)
      hR_cov.differentiableOn hR_cov.injOn hR_cov.mapsTo hR_cov.norm_fderiv_le hR_cov.pos
      hR_cov.le_abs_det
  let U_odd : TauCeti.W1p volume (⊤ : Opens Euclid3) 2 := u₀ - pullR1 u₀
  have hu₀_val : (TauCeti.W1p.value u₀ : Euclid3 → ℝ) =ᵐ[volume]
      (halfSpacePos : Set Euclid3).indicator (TauCeti.Wkp.value 2 W) := by
    have h : (TauCeti.W1p.value u₀ : Euclid3 → ℝ) =ᵐ[volume]
        (halfSpacePos : Set Euclid3).indicator
          (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 W)) := by
      dsimp only [u₀]
      rw [TauCeti.W1p0.value_extendByZeroL]
      simpa only [Measure.restrict_univ] using
        TauCeti.coeFn_extendByZeroLpₗᵢ ℝ halfSpacePos.isOpen.measurableSet.nullMeasurableSet
          (subset_univ _) (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 W))
    rw [← TauCeti.Wkp.value_one, ← TauCeti.Wkp.value_succ 1 W] at h
    exact h
  have hu₀_grad : (TauCeti.W1p.gradient u₀ : Euclid3 → Euclid3) =ᵐ[volume]
      (halfSpacePos : Set Euclid3).indicator
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W)) := by
    rw [TauCeti.W1p0.gradient_extendByZeroL]
    simpa only [Measure.restrict_univ] using
      TauCeti.coeFn_extendByZeroLpₗᵢ ℝ halfSpacePos.isOpen.measurableSet.nullMeasurableSet
        (subset_univ _) (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W))
  have hmp : MeasurePreserving reflectY2 volume volume := reflectY2.measurePreserving
  have hnz : ∀ᵐ y : Euclid3 ∂volume, y 2 ≠ 0 := by
    rw [ae_iff]; simpa [not_ne_iff] using volume_hyperplane_eq_zero
  have hU_val : (TauCeti.W1p.value U_odd : Euclid3 → ℝ) =ᵐ[volume]
      signedExt (-1) (TauCeti.Wkp.value 2 W) := by
    have hpv : (TauCeti.W1p.value (pullR1 u₀) : Euclid3 → ℝ) =ᵐ[volume]
        fun y ↦ TauCeti.W1p.value u₀ (reflectY2 y) := by
      dsimp only [pullR1]
      simpa only [Opens.coe_top, Measure.restrict_univ,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
        TauCeti.W1p.value_compL_ae reflectY2.toContinuousLinearEquiv (by simp)
          hR_cov.differentiableOn hR_cov.injOn hR_cov.mapsTo hR_cov.norm_fderiv_le hR_cov.pos
          hR_cov.le_abs_det u₀
    have hsub_ae : (TauCeti.W1p.value U_odd : Euclid3 → ℝ) =ᵐ[volume]
        (TauCeti.W1p.value u₀ : Euclid3 → ℝ) -
          (TauCeti.W1p.value (pullR1 u₀) : Euclid3 → ℝ) := by
      dsimp only [U_odd]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        TauCeti.W1p.value_sub_ae u₀ (pullR1 u₀)
    filter_upwards [hsub_ae, hu₀_val, hpv, hmp.quasiMeasurePreserving.ae hu₀_val, hnz]
      with y hsub h1 h2 h3 hny0
    rw [hsub, Pi.sub_apply, h1, h2, h3]
    dsimp only [signedExt]
    rcases lt_or_gt_of_ne hny0 with hlt | hgt
    · have hpos' : reflectY2 y ∈ (halfSpacePos : Set Euclid3) := by
        rw [mem_halfSpacePos, reflectY2_apply_two]; linarith
      have hnot : y ∉ (halfSpacePos : Set Euclid3) := not_lt.2 hlt.le
      have hnot' : ¬ 0 < y 2 := hnot
      simp only [hnot', ↓reduceIte, hlt, Set.indicator_of_notMem hnot,
        Set.indicator_of_mem hpos']
      ring
    · have hnot' : reflectY2 y ∉ (halfSpacePos : Set Euclid3) := by
        rw [mem_halfSpacePos, reflectY2_apply_two]; linarith
      have hmem : y ∈ (halfSpacePos : Set Euclid3) := hgt
      simp only [hgt, ↓reduceIte, Set.indicator_of_mem hmem,
        Set.indicator_of_notMem hnot', sub_zero]
  have hU_grad : ∀ j : Fin 3,
      (fun y ↦ ⟪TauCeti.W1p.gradient U_odd y, EuclideanSpace.single j 1⟫_ℝ) =ᵐ[volume]
        signedExt (if j = 2 then 1 else -1)
          (fun y ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W) y,
            EuclideanSpace.single j 1⟫_ℝ) := by
    intro j
    have hpg : (TauCeti.W1p.gradient (pullR1 u₀) : Euclid3 → Euclid3) =ᵐ[volume]
        fun y ↦ (fderiv ℝ reflectY2.toContinuousLinearEquiv y).adjoint
          (TauCeti.W1p.gradient u₀ (reflectY2 y)) := by
      dsimp only [pullR1]
      simpa only [Opens.coe_top, Measure.restrict_univ,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
        TauCeti.W1p.gradient_compL_ae reflectY2.toContinuousLinearEquiv (by simp)
          hR_cov.differentiableOn hR_cov.injOn hR_cov.mapsTo hR_cov.norm_fderiv_le hR_cov.pos
          hR_cov.le_abs_det u₀
    have hgsub_ae : (TauCeti.W1p.gradient U_odd : Euclid3 → Euclid3) =ᵐ[volume]
        (TauCeti.W1p.gradient u₀ : Euclid3 → Euclid3) -
          (TauCeti.W1p.gradient (pullR1 u₀) : Euclid3 → Euclid3) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        TauCeti.W1p.gradient_sub_ae u₀ (pullR1 u₀)
    filter_upwards [hgsub_ae, hu₀_grad, hpg, hmp.quasiMeasurePreserving.ae hu₀_grad, hnz]
      with y hsub h1 h2 h3 hny0
    rw [hsub, Pi.sub_apply, inner_sub_left, h1, h2, reflectY2.toContinuousLinearEquiv.fderiv,
      ContinuousLinearMap.adjoint_inner_left, h3]
    change ⟪(halfSpacePos : Set Euclid3).indicator _ y, EuclideanSpace.single j 1⟫_ℝ -
        ⟪(halfSpacePos : Set Euclid3).indicator _ (reflectY2 y),
          reflectY2 (EuclideanSpace.single j 1)⟫_ℝ = _
    rw [reflectY2_single j, inner_smul_right]
    dsimp only [signedExt]
    rcases lt_or_gt_of_ne hny0 with hlt | hgt
    · have hpos' : reflectY2 y ∈ (halfSpacePos : Set Euclid3) := by
        rw [mem_halfSpacePos, reflectY2_apply_two]; linarith
      have hnot : y ∉ (halfSpacePos : Set Euclid3) := not_lt.2 hlt.le
      have hnot' : ¬ 0 < y 2 := hnot
      simp only [hnot', ↓reduceIte, hlt, Set.indicator_of_notMem hnot,
        Set.indicator_of_mem hpos', inner_zero_left, zero_sub]
      split_ifs <;> ring
    · have hnot' : reflectY2 y ∉ (halfSpacePos : Set Euclid3) := by
        rw [mem_halfSpacePos, reflectY2_apply_two]; linarith
      have hmem : y ∈ (halfSpacePos : Set Euclid3) := hgt
      simp only [hgt, ↓reduceIte, Set.indicator_of_mem hmem,
        Set.indicator_of_notMem hnot', inner_zero_left, mul_zero, sub_zero]
  -- Extract first-order derivatives `D j ∈ W^{1,2}(halfSpacePos)` of `W`.
  have hD_exists : ∀ j : Fin 3, ∃ D : TauCeti.W1p volume halfSpacePos 2,
      (TauCeti.W1p.value D : Euclid3 → ℝ) =ᵐ[volume.restrict (halfSpacePos : Set Euclid3)]
        fun y ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W) y,
          EuclideanSpace.single j 1⟫_ℝ := fun j ↦ by
    obtain ⟨d, hd_val, -⟩ :=
      TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq W
        (EuclideanSpace.single j 1)
    have h1 : TauCeti.HasWeakLineDerivOn volume halfSpacePos (TauCeti.Wkp.value 2 W)
        (fun y ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 W) y,
          EuclideanSpace.single j 1⟫_ℝ) (EuclideanSpace.single j 1) := by
      have h := (TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.lowerOrder 1 W)).hasWeakLineDerivOn
        (EuclideanSpace.single j 1)
      rw [← TauCeti.Wkp.value_one, ← TauCeti.Wkp.value_succ 1 W] at h
      exact h.congr_ae_deriv
        (Eventually.of_forall fun y ↦ by simp [innerSL_apply_apply, real_inner_comm])
    exact ⟨d, hd_val.ae_eq h1⟩
  choose D hD_val using hD_exists
  -- Verify all 9 weak second partial derivatives of `U_odd` lie in `L²(ℝ³)`.
  have h2nd : ∀ i j : Fin 3,
      ∃ G : Lp ℝ 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)),
        TauCeti.HasWeakLineDerivOn volume ⊤
          (fun y ↦ ⟪TauCeti.W1p.gradient U_odd y, EuclideanSpace.single j 1⟫_ℝ)
          G (EuclideanSpace.single i 1) := by
    intro i j
    have hU_D : ∀ l : Fin 3,
        (fun y ↦ ⟪TauCeti.W1p.gradient U_odd y, EuclideanSpace.single l 1⟫_ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
          signedExt (if l = 2 then 1 else -1) (TauCeti.W1p.value (D l)) := fun l ↦
      ae_restrict_of_ae ((hU_grad l).trans (signedExt_congr_ae _ (hD_val l)).symm)
    by_cases hj : j = 2
    · subst hj
      by_cases hi : i = 2
      · subst hi
        have hg_lp : MemLp
            (signedExt (-1) (fun y ↦ ⟪TauCeti.W1p.gradient (D 2) y, e2V⟫_ℝ)) 2
            (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
          (memLp_signedExt (-1) (memLp_inner_gradient_halfSpace (D 2) e2V)).restrict
            ((⊤ : Opens Euclid3) : Set Euclid3)
        refine ⟨hg_lp.toLp _, ?_⟩
        have hwd := hasWeakLineDerivOn_evenExt_normal (D 2)
        have hU2 := hU_D 2
        simp only [↓reduceIte] at hU2
        exact (hwd.congr_ae hU2.symm).congr_ae_deriv hg_lp.coeFn_toLp.symm
      · have hg_lp : MemLp
            (signedExt 1 (fun y ↦
              ⟪TauCeti.W1p.gradient (D 2) y, EuclideanSpace.single i 1⟫_ℝ)) 2
            (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
          (memLp_signedExt 1
            (memLp_inner_gradient_halfSpace (D 2) (EuclideanSpace.single i 1))).restrict
            ((⊤ : Opens Euclid3) : Set Euclid3)
        refine ⟨hg_lp.toLp _, ?_⟩
        have hwd := hasWeakLineDerivOn_signedExt_tangential 1 (D 2) i hi
        have hU2 := hU_D 2
        simp only [↓reduceIte] at hU2
        exact (hwd.congr_ae hU2.symm).congr_ae_deriv hg_lp.coeFn_toLp.symm
    · by_cases hi : i = 2
      · subst hi
        -- Mixed derivative `∂_2 ∂_j U_odd = ∂_j ∂_2 U_odd` via `HasWeakLineDerivOn.comm`.
        have hg_lp : MemLp
            (signedExt 1 (fun y ↦
              ⟪TauCeti.W1p.gradient (D 2) y, EuclideanSpace.single j 1⟫_ℝ)) 2
            (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
          (memLp_signedExt 1
            (memLp_inner_gradient_halfSpace (D 2) (EuclideanSpace.single j 1))).restrict
            ((⊤ : Opens Euclid3) : Set Euclid3)
        refine ⟨hg_lp.toLp _, ?_⟩
        have h1 : TauCeti.HasWeakLineDerivOn volume ⊤ (TauCeti.W1p.value U_odd)
            (fun y ↦ ⟪TauCeti.W1p.gradient U_odd y, e2V⟫_ℝ) e2V := by
          simpa [innerSL_apply_apply, real_inner_comm] using
            (TauCeti.W1p.hasWeakFDerivOn U_odd).hasWeakLineDerivOn e2V
        have h2 : TauCeti.HasWeakLineDerivOn volume ⊤ (TauCeti.W1p.value U_odd)
            (fun y ↦ ⟪TauCeti.W1p.gradient U_odd y, EuclideanSpace.single j 1⟫_ℝ)
            (EuclideanSpace.single j 1) := by
          simpa [innerSL_apply_apply, real_inner_comm] using
            (TauCeti.W1p.hasWeakFDerivOn U_odd).hasWeakLineDerivOn (EuclideanSpace.single j 1)
        have hU2 := hU_D 2
        simp only [↓reduceIte] at hU2
        have h12 : TauCeti.HasWeakLineDerivOn volume ⊤
            (fun y ↦ ⟪TauCeti.W1p.gradient U_odd y, e2V⟫_ℝ)
            (hg_lp.toLp _) (EuclideanSpace.single j 1) :=
          ((hasWeakLineDerivOn_signedExt_tangential 1 (D 2) j hj).congr_ae
            (by simpa [e2Vec_def] using hU2.symm)).congr_ae_deriv hg_lp.coeFn_toLp.symm
        exact h1.comm h12 h2
      · have hg_lp : MemLp
            (signedExt (-1) (fun y ↦
              ⟪TauCeti.W1p.gradient (D j) y, EuclideanSpace.single i 1⟫_ℝ)) 2
            (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
          (memLp_signedExt (-1)
            (memLp_inner_gradient_halfSpace (D j) (EuclideanSpace.single i 1))).restrict
            ((⊤ : Opens Euclid3) : Set Euclid3)
        refine ⟨hg_lp.toLp _, ?_⟩
        have hwd := hasWeakLineDerivOn_signedExt_tangential (-1) (D j) i hi
        have hUj := hU_D j
        simp only [hj, ↓reduceIte] at hUj
        exact (hwd.congr_ae hUj.symm).congr_ae_deriv hg_lp.coeFn_toLp.symm
  choose G hG using h2nd
  obtain ⟨W_odd, hW_low, -, -⟩ := exists_wkp_two_of_entry_weakLineDeriv U_odd G hG
  have hW_odd_val : (TauCeti.Wkp.value 2 W_odd : Euclid3 → ℝ) =ᵐ[volume]
      signedExt (-1) (TauCeti.Wkp.value 2 W) := by
    rw [TauCeti.Wkp.value_succ 1 W_odd, TauCeti.Wkp.value_one, hW_low]
    exact hU_val
  refine ⟨W_odd, ?_, ?_⟩
  · refine TauCeti.Wkp.restrictL_eq_of_value_ae_eq le_top 2 ?_
    filter_upwards [ae_restrict_of_ae hW_odd_val,
      ae_restrict_mem halfSpacePos.isOpen.measurableSet] with y h1 hy
    rw [h1]
    simp [signedExt, mem_halfSpacePos.1 hy]
  · refine TauCeti.Wkp.ext 2 (Lp.ext ?_)
    have hval_neg : (TauCeti.Wkp.value 2 (-W_odd) : Euclid3 → ℝ) =ᵐ[volume]
        -(TauCeti.Wkp.value 2 W_odd : Euclid3 → ℝ) := by
      have hneg : TauCeti.Wkp.value 2 (-W_odd) = -(TauCeti.Wkp.value 2 W_odd) := by
        rw [← TauCeti.Wkp.valueL_apply, map_neg, TauCeti.Wkp.valueL_apply]
      rw [hneg]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_neg (TauCeti.Wkp.value 2 W_odd)
    refine ae_restrict_of_ae ?_
    filter_upwards [value_pullReflectWkp_ae W_odd, hmp.quasiMeasurePreserving.ae hW_odd_val,
      hW_odd_val, hval_neg, hnz] with y h1 h2 h3 h4 hny0
    rw [h1, h2, h4, Pi.neg_apply, h3]
    dsimp only [signedExt]
    rcases lt_or_gt_of_ne hny0 with hlt | hgt
    · have hpos' : 0 < (reflectY2 y) 2 := by rw [reflectY2_apply_two]; linarith
      have hnot : ¬ 0 < y 2 := not_lt.2 hlt.le
      simp only [hpos', ↓reduceIte, hnot, hlt]
      ring
    · have hneg' : (reflectY2 y) 2 < 0 := by rw [reflectY2_apply_two]; linarith
      have hnot' : ¬ 0 < (reflectY2 y) 2 := not_lt.2 hneg'.le
      simp only [hnot', ↓reduceIte, hneg', hgt, reflectY2_reflectY2]
      ring

/-- Smooth half-space approximation with zero boundary values on `{y_2 = 0}` via antisymmetrized
mollification of the odd reflection. -/
theorem exists_contDiff_zero_hyperplane_halfSpace_approx
    (W : TauCeti.Wkp volume halfSpacePos 2 2)
    (hW0 : TauCeti.Wkp.lowerOrder 1 W ∈ TauCeti.w1p0Submodule volume halfSpacePos 2) :
    ∃ (g : ℕ → Euclid3 → ℝ) (u : ℕ → TauCeti.Wkp volume halfSpacePos 2 2),
      (∀ m, ContDiff ℝ ∞ (g m)) ∧
      (∀ m, ∀ y : Euclid3, y 2 = 0 → g m y = 0) ∧
      (∀ m, (TauCeti.Wkp.value 2 (u m) : Euclid3 → ℝ) =ᵐ[
        volume.restrict (halfSpacePos : Set Euclid3)] g m) ∧
      Tendsto u atTop (𝓝 W) := by
  obtain ⟨W_odd, hres, hanti⟩ := exists_odd_reflection_wkp_two W hW0
  obtain ⟨v, f, hf_cd, hf_ae, -, hv_tend⟩ :=
    TauCeti.Wkp.exists_contDiff_approximation_norm_le (mu := volume) (p := 2) (by simp) 2 W_odd
  let u_top : ℕ → TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2 :=
    fun m ↦ (2⁻¹ : ℝ) • (v m - pullReflectWkp (v m))
  let g : ℕ → Euclid3 → ℝ := fun m y ↦ (2⁻¹ : ℝ) * (f m y - f m (reflectY2 y))
  let u : ℕ → TauCeti.Wkp volume halfSpacePos 2 2 :=
    fun m ↦ TauCeti.Wkp.restrictL le_top 2 (u_top m)
  refine ⟨g, u, ?_, ?_, ?_, ?_⟩
  · intro m
    exact contDiff_const.mul ((hf_cd m).sub ((hf_cd m).comp reflectY2.contDiff))
  · intro m y hy
    simp [g, reflectY2_eq_self_of_two_eq_zero hy]
  · intro m
    have htop_ae : (TauCeti.Wkp.value 2 (u_top m) : Euclid3 → ℝ) =ᵐ[volume] g m := by
      have hf_ae' : (TauCeti.Wkp.value 2 (v m) : Euclid3 → ℝ) =ᵐ[volume] f m := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hf_ae m
      have hsm : (TauCeti.Wkp.value 2 (u_top m) : Euclid3 → ℝ) =ᵐ[volume]
          fun y ↦ (2⁻¹ : ℝ) * (TauCeti.Wkp.value 2 (v m) y -
            TauCeti.Wkp.value 2 (pullReflectWkp (v m)) y) := by
        let a := TauCeti.Wkp.value 2 (v m)
        let b := TauCeti.Wkp.value 2 (pullReflectWkp (v m))
        have hv_eq : TauCeti.Wkp.value 2 (u_top m) = (2⁻¹ : ℝ) • (a - b) := by
          dsimp only [u_top, a, b]
          simp only [← TauCeti.Wkp.valueL_apply, map_smul, map_sub]
        rw [hv_eq]
        have h1 : (⇑((2⁻¹ : ℝ) • (a - b)) : Euclid3 → ℝ) =ᵐ[volume]
            (2⁻¹ : ℝ) • (⇑(a - b) : Euclid3 → ℝ) := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            Lp.coeFn_smul (2⁻¹ : ℝ) (a - b)
        have h2 : (⇑(a - b) : Euclid3 → ℝ) =ᵐ[volume]
            (⇑a : Euclid3 → ℝ) - (⇑b : Euclid3 → ℝ) := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.coeFn_sub a b
        filter_upwards [h1, h2] with y hy1 hy2
        rw [hy1, Pi.smul_apply, smul_eq_mul, hy2, Pi.sub_apply]
      filter_upwards [hsm, hf_ae', value_pullReflectWkp_ae (v m),
        reflectY2.measurePreserving.quasiMeasurePreserving.ae hf_ae'] with y h1 h2 h3 h4
      rw [h1, h2, h3, h4]
    filter_upwards [TauCeti.Wkp.value_restrictL_ae (Omega := ⊤) (U := halfSpacePos) le_top 2
      (u_top m), ae_restrict_of_ae htop_ae] with y h1 h2
    exact h1.trans h2
  · have htop_tend : Tendsto u_top atTop (𝓝 W_odd) := by
      have h1 : Tendsto (fun m ↦ v m - pullReflectWkp (v m)) atTop
          (𝓝 (W_odd - pullReflectWkp W_odd)) :=
        hv_tend.sub ((pullReflectWkp.continuous.tendsto W_odd).comp hv_tend)
      have h2 := h1.const_smul (2⁻¹ : ℝ)
      have htarget : (2⁻¹ : ℝ) • (W_odd - pullReflectWkp W_odd) = W_odd := by
        rw [hanti, sub_neg_eq_add, ← two_smul ℝ W_odd, smul_smul]
        norm_num
      rwa [htarget] at h2
    have hres_tend := ((TauCeti.Wkp.restrictL (mu := volume) (Omega := ⊤) (U := halfSpacePos)
      le_top (p := 2) 2).continuous.tendsto W_odd).comp htop_tend
    dsimp only [u]
    rw [← hres]
    exact hres_tend

end HalfSpaceOddReflection

end MeasureTheory
