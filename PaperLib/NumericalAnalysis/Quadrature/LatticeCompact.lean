module

public import PaperLib.NumericalAnalysis.Quadrature.LatticePeriodic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Periodization and Compact-Support Multi-Dimensional Lattice Quadrature

This module develops `ε`-periodization on `EuclideanSpace ℝ (Fin d)` and proves Raviart's
compact-support Cartesian lattice quadrature error bound and discrete `ℓ¹` lattice-trace
stability bound for functions in $C_c^m(\mathbb{R}^d)$ ($d \le m$).

## Main declarations

- `Quadrature.periodize`: `ε`-periodization `x ↦ ∑' k : Fin d → ℤ, f (x + latticePoint d ε k)`.
- `Quadrature.periodize_periodic`, `Quadrature.summable_latticePoint_of_hasCompactSupport`,
  `Quadrature.contDiff_periodize_of_hasCompactSupport`,
  `Quadrature.integral_unitCube_periodize_one`: periodicity, finite-support summability, $C^m$
  smoothness, and unit-cube periodization integration identity.
- `Quadrature.abs_integral_sub_latticeSum_le_of_hasCompactSupport`: Raviart's
  $(2^d - 1)\varepsilon^m \int \|D^m f\|$ quadrature error bound for $f \in C_c^m(\mathbb{R}^d)$
  with $d \le m$.
- `Quadrature.latticeSum_abs_le_of_contDiff_hasCompactSupport`: discrete $\ell^1(\mathbb{Z}^d)$
  lattice-trace bound `∑' k, εᵈ |f(x + k ε)| ≤ ∑_{r=0}^d C(d, r) εʳ ∫ ‖Dʳ f‖` for
  $f \in C_c^d(\mathbb{R}^d)$.

## References

* Rafael Bailo, Julie Binard, Pierre Degond, Pascal Noble, *A Particle method for stationary
  transport equations*, arXiv:2511.08774 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Quadrature

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Topology

/-! ### Periodization of compactly supported functions -/

/-- The `ε`-periodization `x ↦ ∑' k : Fin d → ℤ, f (x + latticePoint d ε k)`. -/
def periodize (d : ℕ) (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' k : Fin d → ℤ, f (x + latticePoint d ε k)

theorem periodize_def (d : ℕ) (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    periodize d ε f x = ∑' k : Fin d → ℤ, f (x + latticePoint d ε k) := by rfl

/-- The `ε`-periodization of any function is `ε`-periodic along every coordinate axis. -/
theorem periodize_periodic (d : ℕ) (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    periodize d ε f (x + ε • EuclideanSpace.single j 1) = periodize d ε f x := by
  rw [periodize_def, periodize_def,
    ← (Equiv.addRight (Pi.single j (1 : ℤ) : Fin d → ℤ)).tsum_eq
      (fun k ↦ f (x + latticePoint d ε k))]
  refine tsum_congr fun k ↦ ?_
  have heq : latticePoint d ε (k + Pi.single j (1 : ℤ)) =
      latticePoint d ε k + ε • EuclideanSpace.single j 1 := by
    ext l; by_cases hl : l = j <;> simp [hl]
  change f (x + ε • EuclideanSpace.single j 1 + latticePoint d ε k) =
    f (x + latticePoint d ε (k + Pi.single j (1 : ℤ)))
  rw [heq, add_assoc, add_comm (ε • _), ← add_assoc]

private theorem exists_finset_lattice_subset {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {B K : Set (EuclideanSpace ℝ (Fin d))} (hB : Bornology.IsBounded B) (hK : IsCompact K) :
    ∃ S : Finset (Fin d → ℤ), ∀ k ∉ S, ∀ x ∈ B, x + latticePoint d ε k ∉ K := by
  obtain ⟨R₁, hR₁⟩ := hB.subset_closedBall 0; obtain ⟨R₂, hR₂⟩ := hK.isBounded.subset_closedBall 0
  let M : ℤ := ⌈(max R₁ 0 + max R₂ 0) / ε⌉
  refine ⟨Fintype.piFinset fun _ ↦ Finset.Icc (-M) M, fun k hk x hx hxK ↦ hk ?_⟩
  refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 (abs_le.1 ?_)
  have h1 : ‖x‖ ≤ max R₁ 0 := (mem_closedBall_zero_iff.1 (hR₁ hx)).trans (le_max_left _ _)
  have h2 : ‖x + latticePoint d ε k‖ ≤ max R₂ 0 :=
    (mem_closedBall_zero_iff.1 (hR₂ hxK)).trans (le_max_left _ _)
  have h3 : |(k i : ℝ)| * ε ≤ ‖latticePoint d ε k‖ := by
    calc |(k i : ℝ)| * ε = ‖(k i : ℝ) * ε‖ := by rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      _ = ‖latticePoint d ε k i‖ := by rw [latticePoint_apply]
      _ ≤ ‖latticePoint d ε k‖ := PiLp.norm_apply_le _ i
  have h4 : ‖latticePoint d ε k‖ ≤ max R₁ 0 + max R₂ 0 := by
    have := norm_sub_le (x + latticePoint d ε k) x; rw [add_sub_cancel_left] at this; linarith
  exact_mod_cast ((le_div_iff₀ hε).2 (h3.trans h4)).trans (Int.le_ceil _)

/-- For a compactly supported function `f` and step `ε > 0`, `k ↦ f(x + k ε)` is finitely
supported, hence summable. -/
theorem summable_latticePoint_of_hasCompactSupport {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable (fun k : Fin d → ℤ ↦ f (x + latticePoint d ε k)) := by
  obtain ⟨S, hS⟩ :=
    exists_finset_lattice_subset hε (Bornology.isBounded_singleton (x := x)) hf.isCompact
  exact summable_of_ne_finset_zero (s := S) fun k hk ↦
    image_eq_zero_of_notMem_tsupport (hS k hk x rfl)

private theorem periodize_eq_sum_of_bounded {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasCompactSupport f)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Bornology.IsBounded B) :
    ∃ S : Finset (Fin d → ℤ), (∀ k ∉ S, ∀ x ∈ B, x + latticePoint d ε k ∉ tsupport f) ∧
      ∀ x ∈ B, periodize d ε f x = ∑ k ∈ S, f (x + latticePoint d ε k) := by
  obtain ⟨S, hS⟩ := exists_finset_lattice_subset hε hB hf.isCompact
  refine ⟨S, hS, fun x hx ↦ ?_⟩
  rw [periodize_def]
  exact tsum_eq_sum fun k hk ↦ image_eq_zero_of_notMem_tsupport (hS k hk x hx)

/-- The `ε`-periodization of a compactly supported `Cᵐ` function is globally `Cᵐ`. -/
theorem contDiff_periodize_of_hasCompactSupport {d m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ m f) (hf : HasCompactSupport f) :
    ContDiff ℝ m (periodize d ε f) := by
  rw [contDiff_iff_contDiffAt]; intro x₀
  obtain ⟨S, -, hS⟩ := periodize_eq_sum_of_bounded hε hf (Metric.isBounded_ball (x := x₀) (r := 1))
  exact (ContDiff.sum (n := (m : ℕ∞)) fun k _ ↦ hf_cd.comp (contDiff_id.add contDiff_const)
    ).contDiffAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x₀ one_pos) hS)

private theorem norm_iteratedFDeriv_periodize_le {d m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ m f) (hf : HasCompactSupport f)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ m (periodize d ε f) x₀‖ ≤
      ∑' k : Fin d → ℤ, ‖iteratedFDeriv ℝ m f (x₀ + latticePoint d ε k)‖ := by
  obtain ⟨S, hSn, hS⟩ :=
    periodize_eq_sum_of_bounded hε hf (Metric.isBounded_ball (x := x₀) (r := 1))
  have hev : periodize d ε f =ᶠ[𝓝 x₀] fun x ↦ ∑ k ∈ S, f (x + latticePoint d ε k) :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x₀ one_pos) hS
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds,
    iteratedFDeriv_sum (u := S) (f := fun k x ↦ f (x + latticePoint d ε k))
      fun k _ ↦ hf_cd.comp (contDiff_id.add contDiff_const), Finset.sum_apply]
  calc ‖∑ k ∈ S, iteratedFDeriv ℝ m (fun x ↦ f (x + latticePoint d ε k)) x₀‖
      ≤ ∑ k ∈ S, ‖iteratedFDeriv ℝ m (fun x ↦ f (x + latticePoint d ε k)) x₀‖ := norm_sum_le _ _
    _ = ∑ k ∈ S, ‖iteratedFDeriv ℝ m f (x₀ + latticePoint d ε k)‖ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [iteratedFDeriv_comp_add_right']
    _ = ∑' k : Fin d → ℤ, ‖iteratedFDeriv ℝ m f (x₀ + latticePoint d ε k)‖ :=
        (tsum_eq_sum fun k hk ↦ by
          have hn : x₀ + latticePoint d ε k ∉ Function.support (iteratedFDeriv ℝ m f) := fun hm ↦
            hSn k hk x₀ (Metric.mem_ball_self one_pos) (support_iteratedFDeriv_subset m hm)
          rw [Function.notMem_support.1 hn, norm_zero]).symm

private def halfOpenCube (d : ℕ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Set.pi Set.univ (fun i ↦ Set.Ico (k i : ℝ) ((k i : ℝ) + 1))

private theorem measurableSet_halfOpenCube (d : ℕ) (k : Fin d → ℤ) :
    MeasurableSet (halfOpenCube d k) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage (PiLp.continuous_ofLp 2 _).measurable

private theorem pairwise_disjoint_halfOpenCube (d : ℕ) :
    ∀ ⦃j k : Fin d → ℤ⦄, j ≠ k → Disjoint (halfOpenCube d j) (halfOpenCube d k) := by
  intro j k hjk; rw [Set.disjoint_left]; intro y hyj hyk
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hjk
  exact hi ((Int.floor_eq_iff.2 (hyj i (Set.mem_univ i))).symm.trans
    (Int.floor_eq_iff.2 (hyk i (Set.mem_univ i))))

private theorem halfOpenCube_preimage_add (d : ℕ) (k : Fin d → ℤ) :
    (fun y ↦ y + latticePoint d 1 k) ⁻¹' halfOpenCube d k = halfOpenCube d 0 := by
  ext y; simp only [Set.mem_preimage, halfOpenCube, Set.mem_univ_pi, PiLp.add_apply,
    latticePoint_apply, mul_one, Pi.zero_apply, Int.cast_zero, zero_add, Set.mem_Ico]
  exact forall_congr' fun _ ↦
    ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩

private theorem unitCube_ae_halfOpenCube (d : ℕ) : unitCube d =ᵐ[volume] halfOpenCube d 0 := by
  have hQ0_sub : halfOpenCube d 0 ⊆ unitCube d := fun y hy ↦ mem_unitCube_iff.2 fun i ↦
    Set.Ico_subset_Icc_self (by simpa using hy i (Set.mem_univ i))
  have hQ0_vol : volume (halfOpenCube d 0) = 1 := by
    rw [halfOpenCube, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet,
      volume_pi_pi, Finset.prod_eq_one (fun _ _ ↦ by simp)]
  exact (measure_symmDiff_eq_zero_iff.1 <| by
    rw [symmDiff_of_le hQ0_sub, measure_sdiff hQ0_sub
      (measurableSet_halfOpenCube d 0).nullMeasurableSet
      (by rw [hQ0_vol]; exact ENNReal.one_ne_top), volume_unitCube, hQ0_vol, tsub_self]).symm

private theorem setIntegral_unitCube_add_latticePoint_one {d : ℕ} (k : Fin d → ℤ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y in unitCube d, H (y + latticePoint d 1 k) = ∫ z in halfOpenCube d k, H z := by
  rw [setIntegral_congr_set (unitCube_ae_halfOpenCube d)]
  simpa only [MeasurableEquiv.coe_addRight, halfOpenCube_preimage_add d k] using
    MeasurePreserving.setIntegral_preimage_emb
      (measurePreserving_add_right volume (latticePoint d 1 k))
      (MeasurableEquiv.addRight (latticePoint d 1 k)).measurableEmbedding H (halfOpenCube d k)

private theorem setIntegral_finset_sum_aux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {ι : Type*} (S : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ S, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ S, f i x) s μ ∧
      ∫ x in s, ∑ i ∈ S, f i x ∂μ = ∑ i ∈ S, ∫ x in s, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
      have haI := hf a (Finset.mem_insert_self a T)
      obtain ⟨hT_int, hT_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      exact ⟨haI.add hT_int, (integral_add haI hT_int).trans (congrArg _ hT_eq)⟩

/-- Integrating the `1`-periodization of a continuous compactly supported function over
`unitCube d` recovers its whole-space Lebesgue integral. -/
theorem integral_unitCube_periodize_one {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_c : Continuous g) (hg : HasCompactSupport g) :
    ∫ y in unitCube d, periodize d 1 g y = ∫ z, g z := by
  obtain ⟨S, hSn, hS⟩ := periodize_eq_sum_of_bounded zero_lt_one hg (isCompact_unitCube d).isBounded
  have hQ0_sub : halfOpenCube d 0 ⊆ unitCube d := fun y hy ↦ mem_unitCube_iff.2 fun i ↦
    Set.Ico_subset_Icc_self (by simpa using hy i (Set.mem_univ i))
  have hsupp_sub : Function.support g ⊆ ⋃ k ∈ S, halfOpenCube d k := by
    intro z hz; let k : Fin d → ℤ := fun i ↦ ⌊z i⌋
    have hzk : z ∈ halfOpenCube d k := fun i _ ↦ ⟨Int.floor_le (z i), Int.lt_floor_add_one (z i)⟩
    refine Set.mem_biUnion (by_contra fun hkn ↦ ?_) hzk
    have hy0 : z - latticePoint d 1 k ∈ unitCube d := hQ0_sub (by
      rw [← halfOpenCube_preimage_add d k, Set.mem_preimage, sub_add_cancel]; exact hzk)
    have hns := hSn k hkn _ hy0; rw [sub_add_cancel] at hns; exact hns (subset_closure hz)
  have hU_int : ∫ y in unitCube d, periodize d 1 g y =
      ∑ k ∈ S, ∫ y in unitCube d, g (y + latticePoint d 1 k) := by
    rw [setIntegral_congr_fun (measurableSet_unitCube d) hS]
    exact (setIntegral_finset_sum_aux S fun k _ ↦
      (hg_c.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
        (isCompact_unitCube d)).2
  calc ∫ y in unitCube d, periodize d 1 g y
      = ∑ k ∈ S, ∫ z in halfOpenCube d k, g z :=
        hU_int.trans (Finset.sum_congr rfl fun k _ ↦ setIntegral_unitCube_add_latticePoint_one k g)
    _ = ∫ z in ⋃ k ∈ S, halfOpenCube d k, g z :=
        (integral_biUnion_finset S (fun k _ ↦ measurableSet_halfOpenCube d k)
          (fun j _ k _ hjk ↦ pairwise_disjoint_halfOpenCube d hjk)
          (fun k _ ↦ (hg_c.integrable_of_hasCompactSupport hg).integrableOn)).symm
    _ = ∫ z, g z := setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
        Function.notMem_support.1 fun hzs ↦ hz (hsupp_sub hzs)

/-! ### Scaled compact-support quadrature error and `l¹` lattice stability -/

private theorem hasCompactSupport_comp_smul {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun y : EuclideanSpace ℝ (Fin d) ↦ f (ε • y)) :=
  hf.comp_homeomorph (Homeomorph.smul (Units.mk0 ε hε.ne'))

private theorem integral_smul_euclidean {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) : ∫ y, h (ε • y) = (ε ^ d)⁻¹ * ∫ z, h z := by
  simpa [finrank_euclideanSpace_fin] using
    Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d))) h ε
      (hR := hε.le)

private theorem norm_iteratedFDeriv_comp_add_smul {d m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (a : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ m f)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ m (fun z ↦ f (a + ε • z)) y‖ =
      ε ^ m * ‖iteratedFDeriv ℝ m f (a + ε • y)‖ := by
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ f (a + w)
  have hf₀ : ContDiff ℝ m f₀ := hf.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ m (f₀ ∘ (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) y‖ = _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hf₀ y le_rfl]
  have heq : (iteratedFDeriv ℝ m f₀ (ε • y)).compContinuousLinearMap
      (fun _ ↦ ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) =
      (ε ^ m) • iteratedFDeriv ℝ m f₀ (ε • y) := by
    ext v; simp [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const]
  simp only [smul_apply, ContinuousLinearMap.id_apply] at heq ⊢
  rw [heq, norm_smul, Real.norm_of_nonneg (pow_nonneg hε m),
    show iteratedFDeriv ℝ m f₀ (ε • y) = iteratedFDeriv ℝ m f (a + ε • y) from
      iteratedFDeriv_comp_add_left m a (ε • y)]

/-- **Raviart's quadrature error bound for compactly supported `Cᵐ` functions (`d ≤ m`).** -/
theorem abs_integral_sub_latticeSum_le_of_hasCompactSupport {d m : ℕ} (hm : d ≤ m)
    {ε : ℝ} (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ m f)
    (hf : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin d)) :
    |(∫ y, f y) - ∑' k : Fin d → ℤ, ε ^ d * f (x + latticePoint d ε k)| ≤
      ((2 : ℝ) ^ d - 1) * ε ^ m * ∫ y, ‖iteratedFDeriv ℝ m f y‖ := by
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f (x + z)
  have hf₀_cd : ContDiff ℝ m f₀ := hf_cd.comp (contDiff_const.add contDiff_id)
  have hf₀ : HasCompactSupport f₀ := hf.comp_homeomorph (Homeomorph.addLeft x)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f₀ (ε • y)
  have hg_cd : ContDiff ℝ m g := hf₀_cd.comp (contDiff_id.const_smul ε)
  have hg : HasCompactSupport g := hasCompactSupport_comp_smul hε hf₀
  let G : EuclideanSpace ℝ (Fin d) → ℝ := periodize d 1 g
  have hG_cd : ContDiff ℝ m G := contDiff_periodize_of_hasCompactSupport zero_lt_one hg_cd hg
  have hG_per : ∀ j y, G (y + EuclideanSpace.single j 1) = G y := fun j y ↦ by
    simpa only [one_smul] using periodize_periodic d 1 g j y
  have hosc := abs_eval_sub_integral_unitCube_le_of_periodic hm hG_per hG_cd 0
  have hG0 : ε ^ d * G 0 = ∑' k : Fin d → ℤ, ε ^ d * f (x + latticePoint d ε k) := by
    dsimp only [G]; rw [periodize_def,
      ← (summable_latticePoint_of_hasCompactSupport zero_lt_one hg 0).tsum_mul_left]
    exact tsum_congr fun k ↦ by simp only [g, f₀, zero_add, smul_latticePoint_one]
  have hGint : ε ^ d * (∫ y in unitCube d, G y) = ∫ y, f y := by
    rw [integral_unitCube_periodize_one hg_cd.continuous hg, integral_smul_euclidean hε f₀,
      ← mul_assoc, mul_inv_cancel₀ (pow_pos hε d).ne', one_mul]
    exact integral_add_left_eq_self f x
  have hderiv_g : ∀ y, ‖iteratedFDeriv ℝ m g y‖ = ε ^ m * ‖iteratedFDeriv ℝ m f₀ (ε • y)‖ :=
    fun y ↦ by simpa [g] using norm_iteratedFDeriv_comp_add_smul hε.le 0 hf₀_cd y
  have hGnorm : ε ^ d * (∫ y in unitCube d, ‖iteratedFDeriv ℝ m G y‖) ≤
      ε ^ m * ∫ y, ‖iteratedFDeriv ℝ m f y‖ := by
    have hnorm_cd : Continuous fun y ↦ ‖iteratedFDeriv ℝ m f₀ (ε • y)‖ :=
      (hf₀_cd.continuous_iteratedFDeriv le_rfl).norm.comp (continuous_id.const_smul ε)
    have hnorm_supp : HasCompactSupport fun y ↦ ‖iteratedFDeriv ℝ m f₀ (ε • y)‖ :=
      hasCompactSupport_comp_smul hε (hf₀.iteratedFDeriv m).norm
    have hle1 : ∫ y in unitCube d, ‖iteratedFDeriv ℝ m G y‖ ≤
        ε ^ m * ∫ y in unitCube d, periodize d 1 (fun z ↦ ‖iteratedFDeriv ℝ m f₀ (ε • z)‖) y := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        ((hG_cd.continuous_iteratedFDeriv le_rfl).norm.continuousOn.integrableOn_compact
          (isCompact_unitCube d))
        ((contDiff_periodize_of_hasCompactSupport zero_lt_one (m := 0)
          (contDiff_zero.2 hnorm_cd) hnorm_supp).continuous.const_mul (ε ^ m)
          |>.continuousOn.integrableOn_compact (isCompact_unitCube d))
        (measurableSet_unitCube d) fun y _ ↦ ?_
      refine (norm_iteratedFDeriv_periodize_le zero_lt_one hg_cd hg y).trans_eq ?_
      rw [periodize_def, ← (summable_latticePoint_of_hasCompactSupport zero_lt_one hnorm_supp y
        ).tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [hderiv_g, smul_add, smul_latticePoint_one]
    have heq2 : ε ^ d * (ε ^ m * ∫ y in unitCube d,
        periodize d 1 (fun z ↦ ‖iteratedFDeriv ℝ m f₀ (ε • z)‖) y) =
        ε ^ m * ∫ y, ‖iteratedFDeriv ℝ m f y‖ := by
      rw [integral_unitCube_periodize_one hnorm_cd hnorm_supp,
        integral_smul_euclidean hε (fun z ↦ ‖iteratedFDeriv ℝ m f₀ z‖)]
      have htr : ∫ z, ‖iteratedFDeriv ℝ m f₀ z‖ = ∫ z, ‖iteratedFDeriv ℝ m f z‖ := by
        simp_rw [show ∀ z, iteratedFDeriv ℝ m f₀ z = iteratedFDeriv ℝ m f (x + z) from
          fun z ↦ iteratedFDeriv_comp_add_left m x z]
        exact integral_add_left_eq_self (fun z ↦ ‖iteratedFDeriv ℝ m f z‖) x
      rw [htr]; field_simp
    exact (mul_le_mul_of_nonneg_left hle1 (pow_nonneg hε.le d)).trans_eq heq2
  calc |(∫ y, f y) - ∑' k : Fin d → ℤ, ε ^ d * f (x + latticePoint d ε k)|
      = ε ^ d * |G 0 - ∫ y in unitCube d, G y| := by
        rw [← hGint, ← hG0, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hε.le d), abs_sub_comm]
    _ ≤ ε ^ d * (((2 : ℝ) ^ d - 1) * ∫ y in unitCube d, ‖iteratedFDeriv ℝ m G y‖) :=
        mul_le_mul_of_nonneg_left hosc (pow_nonneg hε.le d)
    _ ≤ ((2 : ℝ) ^ d - 1) * (ε ^ m * ∫ y, ‖iteratedFDeriv ℝ m f y‖) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hGnorm
          (sub_nonneg.2 (by exact_mod_cast Nat.one_le_pow d 2 (by norm_num)))
    _ = ((2 : ℝ) ^ d - 1) * ε ^ m * ∫ y, ‖iteratedFDeriv ℝ m f y‖ := by ring

/-- **Coordinate-slice `l¹` lattice-sum stability** for compactly supported `Cᵈ` functions:
`∑' k, εᵈ |f(x + k ε)| ≤ ∑_{r=0}^d C(d, r) εʳ ∫ ‖Dʳ f‖`. -/
theorem latticeSum_abs_le_of_contDiff_hasCompactSupport {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ d f) (hf : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑' k : Fin d → ℤ, ε ^ d * |f (x + latticePoint d ε k)| ≤
      ∑ r ∈ Finset.range (d + 1),
        ((d.choose r : ℝ) * ε ^ r * ∫ y, ‖iteratedFDeriv ℝ r f y‖) := by
  obtain ⟨B, hBn⟩ :=
    exists_finset_lattice_subset hε (Bornology.isBounded_singleton (x := x)) hf.isCompact
  have htsum_B : ∑' k : Fin d → ℤ, ε ^ d * |f (x + latticePoint d ε k)| =
      ∑ k ∈ B, ε ^ d * |f (x + latticePoint d ε k)| :=
    tsum_eq_sum fun k hk ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hBn k hk x rfl), abs_zero, mul_zero]
  have hpoint : ∀ k : Fin d → ℤ,
      ε ^ d * |f (x + latticePoint d ε k)| ≤ ∑ S : Finset (Fin d),
        ε ^ S.card * ∫ z in unitCube d,
          ε ^ d * ‖iteratedFDeriv ℝ S.card f (x + latticePoint d ε k + ε • z)‖ := fun k ↦ by
    let Gk : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f (x + latticePoint d ε k + ε • z)
    have hGk_cd : ContDiff ℝ d Gk := hf_cd.comp (contDiff_const.add (contDiff_id.const_smul ε))
    have hle := abs_eval_zero_le_sum_integral_unitCube hGk_cd
    rw [show Gk 0 = f (x + latticePoint d ε k) by simp [Gk]] at hle
    calc ε ^ d * |f (x + latticePoint d ε k)|
        ≤ ε ^ d * ∑ S : Finset (Fin d), ∫ z in unitCube d, ‖iteratedFDeriv ℝ S.card Gk z‖ :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg hε.le _)
      _ = ∑ S : Finset (Fin d), ε ^ S.card * ∫ z in unitCube d,
            ε ^ d * ‖iteratedFDeriv ℝ S.card f (x + latticePoint d ε k + ε • z)‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
          have hS_le : S.card ≤ d := by simpa using Finset.card_le_univ S
          have hS_cd : ContDiff ℝ S.card f := hf_cd.of_le (by exact_mod_cast hS_le)
          simp_rw [Gk, norm_iteratedFDeriv_comp_add_smul hε.le _ hS_cd, integral_const_mul]; ring
  have hcell : ∀ r ≤ d, ∑ k ∈ B, ∫ z in unitCube d,
      ε ^ d * ‖iteratedFDeriv ℝ r f (x + latticePoint d ε k + ε • z)‖ ≤
      ∫ y, ‖iteratedFDeriv ℝ r f y‖ := fun r hr ↦ by
    let H : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖iteratedFDeriv ℝ r f (x + ε • z)‖
    have hH_cd : Continuous H :=
      ((hf_cd.of_le (by exact_mod_cast hr)).continuous_iteratedFDeriv le_rfl).norm.comp
        (continuous_const.add (continuous_id.const_smul ε))
    have hH_supp : HasCompactSupport H :=
      hasCompactSupport_comp_smul hε
        ((hf.iteratedFDeriv r).norm.comp_homeomorph (Homeomorph.addLeft x))
    have hterm : ∀ k ∈ B, ∫ z in unitCube d,
        ε ^ d * ‖iteratedFDeriv ℝ r f (x + latticePoint d ε k + ε • z)‖ =
        ε ^ d * ∫ w in halfOpenCube d k, H w := fun k _ ↦ by
      rw [integral_const_mul]; congr 1
      simp_rw [show ∀ z, ‖iteratedFDeriv ℝ r f (x + latticePoint d ε k + ε • z)‖ =
        H (z + latticePoint d 1 k) from fun z ↦ by
          simp only [H, smul_add, smul_latticePoint_one, add_assoc, add_comm (latticePoint d ε k)]]
      exact setIntegral_unitCube_add_latticePoint_one k H
    calc ∑ k ∈ B, ∫ z in unitCube d,
            ε ^ d * ‖iteratedFDeriv ℝ r f (x + latticePoint d ε k + ε • z)‖
        = ε ^ d * ∑ k ∈ B, ∫ w in halfOpenCube d k, H w := by
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      _ = ε ^ d * ∫ w in ⋃ k ∈ B, halfOpenCube d k, H w := by
            rw [integral_biUnion_finset B (fun k _ ↦ measurableSet_halfOpenCube d k)
              (fun j _ k _ hjk ↦ pairwise_disjoint_halfOpenCube d hjk)
              (fun k _ ↦ (hH_cd.integrable_of_hasCompactSupport hH_supp).integrableOn)]
      _ ≤ ε ^ d * ∫ w, H w :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral (hH_cd.integrable_of_hasCompactSupport hH_supp)
                (ae_of_all _ fun _ ↦ norm_nonneg _)) (pow_nonneg hε.le _)
      _ = ∫ y, ‖iteratedFDeriv ℝ r f y‖ := by
            simp_rw [H]
            rw [integral_smul_euclidean hε (fun z ↦ ‖iteratedFDeriv ℝ r f (x + z)‖),
              ← mul_assoc, mul_inv_cancel₀ (pow_pos hε d).ne', one_mul,
              integral_add_left_eq_self (fun z ↦ ‖iteratedFDeriv ℝ r f z‖) x]
  have hsum : ∑' k : Fin d → ℤ, ε ^ d * |f (x + latticePoint d ε k)| ≤
      ∑ S : Finset (Fin d), ε ^ S.card * ∫ y, ‖iteratedFDeriv ℝ S.card f y‖ := by
    rw [htsum_B]
    calc ∑ k ∈ B, ε ^ d * |f (x + latticePoint d ε k)|
        ≤ ∑ k ∈ B, ∑ S : Finset (Fin d), ε ^ S.card * ∫ z in unitCube d,
            ε ^ d * ‖iteratedFDeriv ℝ S.card f (x + latticePoint d ε k + ε • z)‖ :=
          Finset.sum_le_sum fun k _ ↦ hpoint k
      _ = ∑ S : Finset (Fin d), ε ^ S.card * ∑ k ∈ B, ∫ z in unitCube d,
            ε ^ d * ‖iteratedFDeriv ℝ S.card f (x + latticePoint d ε k + ε • z)‖ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ ↦ by rw [Finset.mul_sum]
      _ ≤ ∑ S : Finset (Fin d), ε ^ S.card * ∫ y, ‖iteratedFDeriv ℝ S.card f y‖ :=
          Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left
            (hcell S.card (by simpa using Finset.card_le_univ S)) (pow_nonneg hε.le _)
  refine hsum.trans_eq ?_
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin d))),
      S.card ∈ Finset.range (d + 1) :=
    fun S _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfilt : (Finset.univ : Finset (Finset (Fin d))).filter (fun S ↦ S.card = r) =
      Finset.powersetCard r (Finset.univ : Finset (Fin d)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hcon : ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin d)),
      ε ^ S.card * ∫ y, ‖iteratedFDeriv ℝ S.card f y‖ =
      ∑ _S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin d)),
        ε ^ r * ∫ y, ‖iteratedFDeriv ℝ r f y‖ :=
    Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.1 hS).2]
  rw [hcon, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

end Quadrature

end
