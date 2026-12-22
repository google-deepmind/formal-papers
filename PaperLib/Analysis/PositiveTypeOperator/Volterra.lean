module

public import PaperLib.Analysis.PositiveTypeOperator.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Function.Lp.Dual

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Volterra Integration Operator on $L^\infty(0, 1)$

This module formalizes the Volterra integration operator $G \in \mathcal{L}(L^\infty(0, 1))$
given by $(G u)(x) = \int_0^x u(\xi)\,\mathrm{d}\xi$ for $x \in [0, 1]$ as an injective compact
bounded linear operator of positive type ($\kappa = 2$) with non-dense range
$\overline{\mathrm{ran}(G)} = C_0[0, 1]$ and unbounded inverse on the infinite-dimensional Banach
space $L^\infty(0, 1)$, together with its compact pre-adjoint $\tilde{G}$ on the separable predual
$L^1(0, 1)$ and weak*-to-norm sequential continuity.

## Main declarations

* `MeasureTheory.volterraFun`, `MeasureTheory.volterraLinf`,
  `MeasureTheory.norm_volterraLinf_eq_sSup`, `MeasureTheory.volterraLinf_injective`,
  `MeasureTheory.not_boundedBelow_volterraLinf`,
  `MeasureTheory.not_finiteDimensional_Linf_Icc01`, `MeasureTheory.separableSpace_L1_Icc01`.
* `MeasureTheory.volterraResolventFun`, `MeasureTheory.volterraResolvent`,
  `MeasureTheory.norm_volterraResolvent_le`, `MeasureTheory.isPositiveType_volterraLinf`,
  `MeasureTheory.posResolvent_volterraLinf`.
* `MeasureTheory.volterraPreadjointFun`, `MeasureTheory.volterraPreadjoint`,
  `MeasureTheory.volterraLinf_preadjoint`, `MeasureTheory.isCompactOperator_volterraPreadjoint`,
  `MeasureTheory.isCompactOperator_volterraLinf`,
  `MeasureTheory.tendsto_volterraLinf_of_weakStarTendsto`.
* `MeasureTheory.one_le_norm_const_one_sub_volterraLinf`,
  `MeasureTheory.const_one_not_mem_closure_range_volterraLinf`,
  `MeasureTheory.continuous_zero_mem_closure_range_volterraLinf`,
  `MeasureTheory.mem_closure_range_volterraLinf_iff`.

##;
see also R. Plato, *Fractional Powers of Operators and Their Approximations* (1995), R. Gorenflo
and S. Vessella, *Abel Integral Equations* (Lecture Notes in Math. 1461, Springer, 1991), and
H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer,
2011).

## References

* Bernd Hofmann, Chantal Klinkhammer, Robert Plato, *New results for variational regularization
  with oversmoothing penalty term in Banach spaces*, arXiv:2305.00232 (2023) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace MeasureTheory

local notation "μ01" => volume.restrict (Icc (0 : ℝ) 1)

private theorem integrableOn_Icc_coeFn_Linf (u : Lp ℝ ∞ μ01) :
    IntegrableOn (u : ℝ → ℝ) (Icc (0 : ℝ) 1) volume :=
  memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent (by simp))

private theorem integrableOn_Icc_coeFn_L1 (v : Lp ℝ 1 μ01) :
    IntegrableOn (v : ℝ → ℝ) (Icc (0 : ℝ) 1) volume :=
  memLp_one_iff_integrable.mp (Lp.memLp v)

private theorem uIoc_subset_Icc01 {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : uIoc a b ⊆ Icc (0 : ℝ) 1 := by
  intro x hx; rcases le_total a b with hab | hba
  · rw [uIoc_of_le hab] at hx; exact ⟨ha.1.trans hx.1.le, hx.2.trans hb.2⟩
  · rw [uIoc_of_ge hba] at hx; exact ⟨hb.1.trans hx.1.le, hx.2.trans ha.2⟩

private theorem intervalIntegrable_coeFn_Linf (u : Lp ℝ ∞ μ01) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (u : ℝ → ℝ) volume a b :=
  intervalIntegrable_iff.mpr ((integrableOn_Icc_coeFn_Linf u).mono_set (uIoc_subset_Icc01 ha hb))

private theorem ae_le_norm_Linf_Icc (u : Lp ℝ ∞ μ01) :
    ∀ᵐ ξ ∂volume, ξ ∈ Icc (0 : ℝ) 1 → |(u : ℝ → ℝ) ξ| ≤ ‖u‖ := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.ae_norm_le_norm_top u)]
    with ξ hξ hm
  simpa [Real.norm_eq_abs] using hξ hm

private def stepIco (n k : ℕ) : Set ℝ := Ico ((k : ℝ) / n) (((k : ℝ) + 1) / n)

private theorem stepIco_subset_Icc01 {n k : ℕ} (hk : k < n) : stepIco n k ⊆ Icc (0 : ℝ) 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
  exact fun x hx ↦ ⟨(div_nonneg (Nat.cast_nonneg k) hn.le).trans hx.1,
    hx.2.le.trans (div_le_one_of_le₀ (by exact_mod_cast hk) hn.le)⟩

private theorem pairwiseDisjoint_stepIco {n : ℕ} (hn : 0 < n) :
    ((Finset.range n : Set ℕ)).PairwiseDisjoint (stepIco n) := by
  have hnR : 0 < (n : ℝ) := by positivity
  intro j _ k _ hjk; rw [Function.onFun, Set.disjoint_left]; intro x hxj hxk
  rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
  · linarith [hxj.2, hxk.1,
      div_le_div_of_nonneg_right (by exact_mod_cast hlt : (j : ℝ) + 1 ≤ k) hnR.le]
  · linarith [hxk.2, hxj.1,
      div_le_div_of_nonneg_right (by exact_mod_cast hgt : (k : ℝ) + 1 ≤ j) hnR.le]

private theorem biUnion_stepIco {n : ℕ} (hn : 0 < n) :
    ⋃ k ∈ Finset.range n, stepIco n k = Ico (0 : ℝ) 1 := by
  have hnR : 0 < (n : ℝ) := by positivity
  ext x; simp only [mem_iUnion, Finset.mem_range]
  refine ⟨fun ⟨k, hk, hx⟩ ↦ ⟨(div_nonneg (Nat.cast_nonneg k) hnR.le).trans hx.1,
    hx.2.trans_le (div_le_one_of_le₀ (by exact_mod_cast hk) hnR.le)⟩, fun hx ↦ ?_⟩
  have hxn : 0 ≤ x * n := mul_nonneg hx.1 hnR.le
  exact ⟨⌊x * n⌋₊, (Nat.floor_lt hxn).mpr (by simpa using mul_lt_mul_of_pos_right hx.2 hnR),
    (div_le_iff₀ hnR).mpr (Nat.floor_le hxn), (lt_div_iff₀ hnR).mpr (Nat.lt_floor_add_one _)⟩

private theorem coeFn_sum_smul_indicator {p : ℝ≥0∞} (n : ℕ) (c : ℕ → ℝ) (s : ℕ → Set ℝ)
    (hs : ∀ k, MeasurableSet (s k)) :
    (∑ k ∈ Finset.range n, c k • indicatorConstLp p (hs k) (measure_ne_top μ01 _) (1 : ℝ) :
      Lp ℝ p μ01) =ᵐ[μ01]
      fun x ↦ ∑ k ∈ Finset.range n, c k * (s k).indicator (fun _ ↦ (1 : ℝ)) x := by
  induction n with
  | zero => filter_upwards [Lp.coeFn_zero ℝ p μ01] with x hx; simpa using hx
  | succ m ih =>
      rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range m,
          c k • indicatorConstLp p (hs k) (measure_ne_top μ01 _) (1 : ℝ))
          (c m • indicatorConstLp p (hs m) (measure_ne_top μ01 _) (1 : ℝ)),
        Lp.coeFn_smul (c m) (indicatorConstLp p (hs m) (measure_ne_top μ01 _) (1 : ℝ)),
        indicatorConstLp_coeFn (μ := μ01) (p := p) (s := s m) (hs := hs m)
          (hμs := measure_ne_top _ _) (c := (1 : ℝ)), ih] with x hadd hsmul hind hm_eq
      rw [hadd, Pi.add_apply, hm_eq, hsmul, Pi.smul_apply, smul_eq_mul, hind,
        Finset.sum_range_succ]

/-! ### 1. Pointwise Volterra integral on `[0, 1]` -/

/-- The pointwise Volterra integration function `volterraFun u x = ∫ ξ in (0 : ℝ)..x, u ξ`. -/
def volterraFun (u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, (u : ℝ → ℝ) ξ

/-- Definitional unfolding of `volterraFun`. -/
theorem volterraFun_def (u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))) (x : ℝ) :
    volterraFun u x = ∫ ξ in (0 : ℝ)..x, (u : ℝ → ℝ) ξ := by rfl

/-- Vanishing of `volterraFun u` at `0`. -/
@[simp, grind =]
theorem volterraFun_zero (u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))) :
    volterraFun u 0 = 0 := by simp [volterraFun]

/-- Lipschitz bound on `[0, 1]`: `|volterraFun u x - volterraFun u y| ≤ ‖u‖ * |x - y|`. -/
theorem abs_volterraFun_sub_le (u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)))
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |volterraFun u x - volterraFun u y| ≤ ‖u‖ * |x - y| := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [volterraFun_def, volterraFun_def, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_coeFn_Linf u h0 hx) (intervalIntegrable_coeFn_Linf u h0 hy),
    ← Real.norm_eq_abs]
  have hae : ∀ᵐ ξ ∂volume, ξ ∈ uIoc y x → ‖(u : ℝ → ℝ) ξ‖ ≤ ‖u‖ := by
    filter_upwards [ae_le_norm_Linf_Icc u] with ξ hξ hm
    simpa [Real.norm_eq_abs] using hξ (uIoc_subset_Icc01 hy hx hm)
  simpa [abs_sub_comm] using intervalIntegral.norm_integral_le_of_norm_le_const_ae hae

/-- Continuity of `volterraFun u` on `[0, 1]`. -/
theorem continuousOn_volterraFun (u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))) :
    ContinuousOn (volterraFun u) (Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  refine ⟨ε / (‖u‖ + 1), by positivity, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc |volterraFun u y - volterraFun u x|
      ≤ (‖u‖ + 1) * |y - x| := (abs_volterraFun_sub_le u hy hx).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    _ < (‖u‖ + 1) * (ε / (‖u‖ + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Pointwise bound on `[0, 1]`: `|volterraFun u x| ≤ ‖u‖ * x`. -/
theorem abs_volterraFun_le_mul (u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |volterraFun u x| ≤ ‖u‖ * x := by
  simpa [volterraFun_zero, abs_of_nonneg hx.1] using
    abs_volterraFun_sub_le u hx ⟨le_rfl, zero_le_one⟩

/-- Uniform pointwise bound on `[0, 1]`: `|volterraFun u x| ≤ ‖u‖`. -/
theorem abs_volterraFun_le (u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |volterraFun u x| ≤ ‖u‖ :=
  (abs_volterraFun_le_mul u hx).trans (mul_le_of_le_one_right (norm_nonneg u) hx.2)

/-- Additivity of `volterraFun` on `[0, 1]`. -/
theorem volterraFun_add (u v : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    volterraFun (u + v) x = volterraFun u x + volterraFun v x := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [volterraFun_def, volterraFun_def, volterraFun_def, ← intervalIntegral.integral_add
    (intervalIntegrable_coeFn_Linf u h0 hx) (intervalIntegrable_coeFn_Linf v h0 hx)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add u v)] with ξ hξ hm
  simpa [Pi.add_apply] using hξ (uIoc_subset_Icc01 h0 hx hm)

/-- Scalar multiplication compatibility of `volterraFun` on `[0, 1]`. -/
theorem volterraFun_smul (c : ℝ) (u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    volterraFun (c • u) x = c * volterraFun u x := by
  rw [volterraFun_def, volterraFun_def, ← smul_eq_mul, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul c u)] with ξ hξ hm
  simpa [Pi.smul_apply, smul_eq_mul] using hξ (uIoc_subset_Icc01 ⟨le_rfl, zero_le_one⟩ hx hm)

/-! ### 2. The Volterra operator `volterraLinf` on `L^∞(0, 1)` -/

private theorem memLp_volterraFun (u : Lp ℝ ∞ μ01) : MemLp (volterraFun u) ∞ μ01 := by
  refine memLp_top_of_bound
    ((continuousOn_volterraFun u).aestronglyMeasurable measurableSet_Icc) ‖u‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simpa [Real.norm_eq_abs] using abs_volterraFun_le u hx

/-- The Volterra integration operator `u ↦ (x ↦ ∫ ξ in (0 : ℝ)..x, u ξ)` on `L^∞(0, 1)`. -/
def volterraLinf :
    Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_volterraFun u).toLp (volterraFun u)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_volterraFun (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_volterraFun u).toLp _) ((memLp_volterraFun v).toLp _),
          (memLp_volterraFun u).coeFn_toLp, (memLp_volterraFun v).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4, volterraFun_add u v hx]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_volterraFun (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_volterraFun u).toLp _), (memLp_volterraFun u).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 hx
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, volterraFun_smul c u hx] }
    1 fun u ↦ by
      change ‖(memLp_volterraFun u).toLp (volterraFun u)‖ ≤ 1 * ‖u‖
      rw [one_mul]; refine Lp.norm_le_of_ae_bound_top (norm_nonneg u) ?_
      filter_upwards [(memLp_volterraFun u).coeFn_toLp, ae_restrict_mem measurableSet_Icc]
        with x hx hm
      rw [hx, Real.norm_eq_abs]; exact abs_volterraFun_le u hm

/-- Almost-everywhere representative of `volterraLinf u` on `[0, 1]` is `volterraFun u`. -/
theorem volterraLinf_coeFn_ae (u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))) :
    (volterraLinf u : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] volterraFun u :=
  (memLp_volterraFun u).coeFn_toLp

/-- Operator-norm bound `‖volterraLinf‖ ≤ 1`. -/
theorem norm_volterraLinf_le_one : ‖volterraLinf‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For every `x ∈ [0, 1]`, `|volterraFun u x| ≤ ‖volterraLinf u‖`. -/
theorem abs_volterraFun_le_norm_volterraLinf
    (u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |volterraFun u x| ≤ ‖volterraLinf u‖ := by
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp (continuousOn_volterraFun u).abs x hx
    ((|volterraFun u x| - ‖volterraLinf u‖) / 2) (by linarith)
  have hx0 : 0 ≤ x := hx.1; have hx1 : x ≤ 1 := hx.2; have hδpos : 0 < δ := hδ
  let a : ℝ := max 0 (x - δ / 2); let b : ℝ := min 1 (x + δ / 2)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub_Icc : Icc a b ⊆ Icc (0 : ℝ) 1 := fun y hy ↦
    ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
  have hae : ∀ᵐ y ∂μ01, |volterraFun u y| ≤ ‖volterraLinf u‖ := by
    filter_upwards [volterraLinf_coeFn_ae u, Lp.ae_norm_le_norm_top (volterraLinf u)]
      with y hy hle
    simpa [hy, Real.norm_eq_abs] using hle
  have hsub_bad : Icc a b ⊆ {y | ¬ |volterraFun u y| ≤ ‖volterraLinf u‖} := fun y hy ↦ by
    have hgt := hball y (hsub_Icc hy) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right 0 (x - δ / 2)).trans hy.1],
        by linarith [hy.2.trans (min_le_right 1 (x + δ / 2))]⟩)
    rw [Real.dist_eq, abs_lt] at hgt; exact not_le.mpr (by linarith [hgt.1])
  have hmeas_zero : μ01 (Icc a b) = 0 := measure_mono_null hsub_bad (ae_iff.mp hae)
  rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub_Icc,
    Real.volume_Icc] at hmeas_zero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hmeas_zero

/-- Exact supremum norm formula: `‖volterraLinf u‖ = sSup ((|volterraFun u ·|) '' Icc 0 1)`. -/
theorem norm_volterraLinf_eq_sSup (u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))) :
    ‖volterraLinf u‖ = sSup ((fun x ↦ |volterraFun u x|) '' Icc (0 : ℝ) 1) := by
  let S : Set ℝ := (fun x ↦ |volterraFun u x|) '' Icc (0 : ℝ) 1
  have hcomp : IsCompact S := isCompact_Icc.image_of_continuousOn (continuousOn_volterraFun u).abs
  have h0S : (0 : ℝ) ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  refine le_antisymm ?_ (csSup_le ⟨0, h0S⟩ fun _ ⟨x, hx, hy⟩ ↦
    hy ▸ abs_volterraFun_le_norm_volterraLinf u hx)
  refine Lp.norm_le_of_ae_bound_top (le_csSup hcomp.bddAbove h0S) ?_
  filter_upwards [volterraLinf_coeFn_ae u, ae_restrict_mem measurableSet_Icc] with x hx hmem
  rw [hx, Real.norm_eq_abs]; exact le_csSup hcomp.bddAbove ⟨x, hmem, rfl⟩

/-- Injectivity of the Volterra operator `volterraLinf` on `L^∞(0, 1)`. -/
theorem volterraLinf_injective : Function.Injective volterraLinf := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hfun : ∀ x ∈ Icc (0 : ℝ) 1, volterraFun u x = 0 := fun x hx ↦
    abs_eq_zero.mp (le_antisymm (by simpa [hu] using abs_volterraFun_le_norm_volterraLinf u hx)
      (abs_nonneg _))
  have hint : Integrable (u : ℝ → ℝ) μ01 := integrableOn_Icc_coeFn_Linf u
  have hv : Measure.withDensityᵥ μ01 (u : ℝ → ℝ) = Measure.withDensityᵥ μ01 (0 : ℝ → ℝ) := by
    refine VectorMeasure.ext_of_Icc _ _ fun a b _ ↦ ?_
    rw [withDensityᵥ_zero, zero_apply, withDensityᵥ_apply hint measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, Icc_inter_Icc]
    rcases le_or_gt (max a 0) (min b 1) with hab' | hba'
    · have ha' : max a 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, hab'.trans (min_le_right _ _)⟩
      have hb' : min b 1 ∈ Icc (0 : ℝ) 1 := ⟨(le_max_right _ _).trans hab', min_le_right _ _⟩
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab',
        ← intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_coeFn_Linf u ⟨le_rfl, zero_le_one⟩ hb')
          (intervalIntegrable_coeFn_Linf u ⟨le_rfl, zero_le_one⟩ ha'),
        ← volterraFun_def, ← volterraFun_def, hfun _ hb', hfun _ ha', sub_zero]
    · rw [Icc_eq_empty_of_lt hba', Measure.restrict_empty, integral_zero_measure]
  exact Lp.eq_zero_iff_ae_eq_zero.mpr (hint.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _) hv)

/-- The Volterra operator `volterraLinf` is not bounded from below on `L^∞(0, 1)`. -/
theorem not_boundedBelow_volterraLinf :
    ¬ ∃ C : ℝ, ∀ u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)), ‖u‖ ≤ C * ‖volterraLinf u‖ := by
  rintro ⟨C, hC⟩; obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  let δ : ℝ := 1 / ((n : ℝ) + 2)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hmeas_pos : μ01 (Icc 0 δ) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Icc,
      inter_eq_self_of_subset_left (Icc_subset_Icc_right hδ1), Real.volume_Icc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hδ0).ne'
  let u : Lp ℝ ∞ μ01 :=
    indicatorConstLp ∞ (s := Icc 0 δ) measurableSet_Icc (measure_ne_top _ _) (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by
    simpa using norm_indicatorConstLp_top (μ := μ01) (hs := measurableSet_Icc)
      (hμs := measure_ne_top _ _) (c := (1 : ℝ)) hmeas_pos
  have hu_Gu : ‖volterraLinf u‖ ≤ δ := by
    refine Lp.norm_le_of_ae_bound_top hδ0.le ?_
    filter_upwards [volterraLinf_coeFn_ae u, ae_restrict_mem measurableSet_Icc] with x hx hmem
    rw [hx, Real.norm_eq_abs]
    rcases le_or_gt x δ with hxδ | hδx
    · simpa [hu_norm] using (abs_volterraFun_le_mul u hmem).trans (by nlinarith)
    · have htail : ∫ ξ in δ..x, (u : ℝ → ℝ) ξ = 0 := by
        have hc : ∫ ξ in δ..x, (u : ℝ → ℝ) ξ = ∫ _ξ in δ..x, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (indicatorConstLp_coeFn
            (μ := μ01) (p := ∞) (hs := measurableSet_Icc (a := (0 : ℝ)) (b := δ))
            (hμs := measure_ne_top _ _) (c := (1 : ℝ)))] with ξ hξ hξm
          rw [uIoc_of_le hδx.le] at hξm
          simpa [indicator_of_notMem (fun h : ξ ∈ Icc 0 δ ↦ hξm.1.not_ge h.2)] using
            hξ ⟨hδ0.le.trans hξm.1.le, hξm.2.trans hmem.2⟩
        simpa using hc
      rw [volterraFun_def, ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_coeFn_Linf u ⟨le_rfl, zero_le_one⟩ ⟨hδ0.le, hδ1⟩)
        (intervalIntegrable_coeFn_Linf u ⟨hδ0.le, hδ1⟩ hmem), htail, add_zero, ← volterraFun_def]
      simpa [hu_norm] using abs_volterraFun_le_mul u ⟨hδ0.le, hδ1⟩
  have h1 : (1 : ℝ) ≤ max C 0 * δ := (hu_norm.symm.le.trans (hC u)).trans <|
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hu_Gu (le_max_right _ _))
  have hlt : max C 0 * δ < 1 := by
    dsimp [δ]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
  linarith

/-- The Banach space `L^∞(0, 1)` is infinite-dimensional. -/
theorem not_finiteDimensional_Linf_Icc01 :
    ¬ FiniteDimensional ℝ (Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))) := by
  intro hfd
  let N : ℕ := Module.finrank ℝ (Lp ℝ ∞ μ01) + 1
  have hN : 0 < N := Nat.succ_pos _
  let e : Fin N → Lp ℝ ∞ μ01 := fun k ↦
    indicatorConstLp ∞ (s := stepIco N k) measurableSet_Ico (measure_ne_top _ _) (1 : ℝ)
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]; intro g hg j
    let c (k : ℕ) : ℝ := if hk : k < N then g ⟨k, hk⟩ else 0
    have hsum_eq : (∑ k : Fin N, g k • e k : Lp ℝ ∞ μ01) =
        ∑ k ∈ Finset.range N, c k • indicatorConstLp ∞ (s := stepIco N k)
          measurableSet_Ico (measure_ne_top _ _) (1 : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ c k •
        indicatorConstLp ∞ (s := stepIco N k) measurableSet_Ico (measure_ne_top _ _) (1 : ℝ))]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [c, e, k.isLt]
    have hae_zero : ∀ᵐ x ∂μ01, x ∈ stepIco N j → g j = 0 := by
      filter_upwards [hsum_eq ▸ coeFn_sum_smul_indicator (p := ∞) N c (stepIco N)
          (fun _ ↦ measurableSet_Ico), hg ▸ Lp.coeFn_zero ℝ ∞ μ01] with x hx h0 hxj
      have hval : ∑ k ∈ Finset.range N,
          c k * (stepIco N k).indicator (fun _ ↦ (1 : ℝ)) x = g j := by
        rw [Finset.sum_eq_single (j : ℕ) (fun k hk hkj ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_range.mpr j.isLt)))]
        · simp [c, j.isLt, indicator_of_mem hxj]
        · have hnot : x ∉ stepIco N k := Set.disjoint_left.mp
            (pairwiseDisjoint_stepIco hN (Finset.mem_range.mpr j.isLt) hk (Ne.symm hkj)) hxj
          simp [indicator_of_notMem hnot]
      have h0' : (∑ k : Fin N, g k • e k : Lp ℝ ∞ μ01) x = 0 := by simpa [Pi.zero_apply] using h0
      linarith
    by_contra hgj
    have hnull : μ01 (stepIco N j) = 0 :=
      measure_mono_null (fun x hx ↦ by push Not; exact ⟨hx, hgj⟩) (ae_iff.mp hae_zero)
    have hsub := stepIco_subset_Icc01 j.isLt
    rw [stepIco] at hnull hsub
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_self_of_subset_left hsub,
      Real.volume_Ico] at hnull
    have hlen : 0 < (((j : ℝ) + 1) / N) - ((j : ℝ) / N) := by
      rw [← sub_div, add_sub_cancel_left]; positivity
    exact (ENNReal.ofReal_pos.mpr hlen).ne' hnull
  have hcard := hli.fintype_card_le_finrank
  simp [Fintype.card_fin, N] at hcard

/-- The predual space `L^1(0, 1)` is separable. -/
theorem separableSpace_L1_Icc01 :
    TopologicalSpace.SeparableSpace (Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  infer_instance

/-! ### 3. Explicit resolvent and positive-type property with `κ = 2` -/

private theorem setIntegral_Ioc_mul_setIntegral_Ioc {a : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioc 0 a) volume) (hψ : IntegrableOn ψ (Ioc 0 a) volume) :
    ∫ t in Ioc 0 a, φ t * (∫ ξ in Ioc 0 t, ψ ξ) =
      ∫ ξ in Ioc 0 a, (∫ t in Ioc ξ a, φ t) * ψ ξ := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 a)
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hF : Integrable (Function.uncurry fun t ξ ↦
      S.indicator (fun p ↦ φ p.1 * ψ p.2) (t, ξ)) (ν.prod ν) :=
    (hφ.mul_prod hψ).indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  have hlhs : (∫ t in Ioc 0 a, ∫ ξ in Ioc 0 a, S.indicator (fun p ↦ φ p.1 * ψ p.2) (t, ξ)) =
      ∫ t in Ioc 0 a, φ t * ∫ ξ in Ioc 0 t, ψ ξ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    change ∫ ξ in Ioc 0 a, (Iic t).indicator (fun ξ ↦ φ t * ψ ξ) ξ = _
    have hinter : Ioc 0 a ∩ Iic t = Ioc 0 t :=
      Set.ext fun ξ ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    rw [setIntegral_indicator measurableSet_Iic, hinter, integral_const_mul]
  have hrhs : (∫ ξ in Ioc 0 a, ∫ t in Ioc 0 a, S.indicator (fun p ↦ φ p.1 * ψ p.2) (t, ξ)) =
      ∫ ξ in Ioc 0 a, (∫ t in Ioc ξ a, φ t) * ψ ξ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
    change ∫ t in Ioc 0 a, (Ici ξ).indicator (fun t ↦ φ t * ψ ξ) t = _
    have hinter : Ioc 0 a ∩ Ici ξ = Icc ξ a :=
      Set.ext fun t ↦ ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨lt_of_lt_of_le hξ.1 h.1, h.2⟩, h.1⟩⟩
    rw [setIntegral_indicator measurableSet_Ici, hinter, integral_Icc_eq_integral_Ioc,
      integral_mul_const]
  exact hlhs.symm.trans ((integral_integral_swap hF).trans hrhs)

private theorem integral_exp_neg_div {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    ∫ t in a..b, Real.exp (-t / s) = s * (Real.exp (-a / s) - Real.exp (-b / s)) := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun t ↦ -s * Real.exp (-t / s)) (Real.exp (-t / s)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun t ↦ -t / s) (-1 / s) t := by
      simpa [neg_div] using (hasDerivAt_id' t).neg.div_const s
    convert h1.exp.const_mul (-s) using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t ↦ Real.exp (-t / s)).intervalIntegrable a b)]; ring

private theorem integral_exp_neg_sub_div {s : ℝ} (hs : s ≠ 0) (x a : ℝ) :
    ∫ ξ in a..x, Real.exp (-(x - ξ) / s) = s * (1 - Real.exp (-(x - a) / s)) := by
  have hd : ∀ ξ ∈ uIcc a x,
      HasDerivAt (fun ξ ↦ s * Real.exp (-(x - ξ) / s)) (Real.exp (-(x - ξ) / s)) ξ :=
    fun ξ _ ↦ by
      have h1 : HasDerivAt (fun ξ ↦ -(x - ξ) / s) (1 / s) ξ := by
        convert (((hasDerivAt_const ξ x).sub (hasDerivAt_id' ξ)).neg.div_const s) using 1; ring
      convert h1.exp.const_mul s using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun ξ ↦ Real.exp (-(x - ξ) / s)).intervalIntegrable a x)]
  simp [sub_self]; ring

private theorem memLp_mulExp (a : ℝ) (f : Lp ℝ ∞ μ01) :
    MemLp (fun x ↦ Real.exp (a * x) * (f : ℝ → ℝ) x) ∞ μ01 := by
  refine memLp_top_of_bound
    (((by fun_prop : Continuous fun x ↦ Real.exp (a * x)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)) (Real.exp |a| * ‖f‖) ?_
  filter_upwards [Lp.ae_norm_le_norm_top f, ae_restrict_mem measurableSet_Icc] with x hx hm
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)) hx
    (norm_nonneg _) (Real.exp_pos _).le
  rw [abs_mul, abs_of_nonneg hm.1]; exact mul_le_of_le_one_right (abs_nonneg a) hm.2

private def mulExpOp (a : ℝ) : Lp ℝ ∞ μ01 →L[ℝ] Lp ℝ ∞ μ01 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mulExp a f).toLp (fun x ↦ Real.exp (a * x) * (f : ℝ → ℝ) x)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_mulExp a (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mulExp a f).toLp _) ((memLp_mulExp a g).toLp _),
          (memLp_mulExp a f).coeFn_toLp, (memLp_mulExp a g).coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 hfg
        rw [h1, h2, Pi.add_apply, h3, h4, hfg, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_mulExp a (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulExp a f).toLp _), (memLp_mulExp a f).coeFn_toLp,
          Lp.coeFn_smul c f] with x h1 h2 h3 hcf
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, hcf, Pi.smul_apply,
          smul_eq_mul, mul_left_comm] }
    (Real.exp |a|) fun f ↦ by
      change ‖(memLp_mulExp a f).toLp _‖ ≤ Real.exp |a| * ‖f‖
      refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
      filter_upwards [(memLp_mulExp a f).coeFn_toLp, Lp.ae_norm_le_norm_top f,
        ae_restrict_mem measurableSet_Icc] with x hx hf hm
      rw [hx, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)) hf
        (norm_nonneg _) (Real.exp_pos _).le
      rw [abs_mul, abs_of_nonneg hm.1]; exact mul_le_of_le_one_right (abs_nonneg a) hm.2

private def volterraExpOp (s : ℝ) : Lp ℝ ∞ μ01 →L[ℝ] Lp ℝ ∞ μ01 :=
  (mulExpOp (-s⁻¹)).comp (volterraLinf.comp (mulExpOp s⁻¹))

private theorem volterraExpOp_coeFn_ae (s : ℝ) (f : Lp ℝ ∞ μ01) :
    (volterraExpOp s f : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ ∫ ξ in (0 : ℝ)..x, Real.exp (-(x - ξ) / s) * (f : ℝ → ℝ) ξ := by
  dsimp [volterraExpOp]
  filter_upwards [(memLp_mulExp (-s⁻¹) (volterraLinf (mulExpOp s⁻¹ f))).coeFn_toLp,
    volterraLinf_coeFn_ae (mulExpOp s⁻¹ f), ae_restrict_mem measurableSet_Icc] with x h1 h2 hx
  have h1' : (mulExpOp (-s⁻¹) (volterraLinf (mulExpOp s⁻¹ f)) : ℝ → ℝ) x =
      Real.exp (-s⁻¹ * x) * (volterraLinf (mulExpOp s⁻¹ f) : ℝ → ℝ) x := h1
  rw [h1', h2, volterraFun_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (memLp_mulExp s⁻¹ f).coeFn_toLp] with ξ hξ hm
  have hξ' : (mulExpOp s⁻¹ f : ℝ → ℝ) ξ = Real.exp (s⁻¹ * ξ) * (f : ℝ → ℝ) ξ :=
    hξ (uIoc_subset_Icc01 ⟨le_rfl, zero_le_one⟩ hx hm)
  rw [hξ', ← mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem norm_volterraExpOp_le {s : ℝ} (hs : 0 < s) : ‖volterraExpOp s‖ ≤ s := by
  refine ContinuousLinearMap.opNorm_le_bound _ hs.le fun f ↦ ?_
  refine Lp.norm_le_of_ae_bound_top (mul_nonneg hs.le (norm_nonneg f)) ?_
  filter_upwards [volterraExpOp_coeFn_ae s f, ae_restrict_mem measurableSet_Icc] with x hx hmem
  rw [hx]
  have hae : ∀ᵐ ξ ∂volume, ξ ∈ Ioc 0 x →
      ‖Real.exp (-(x - ξ) / s) * (f : ℝ → ℝ) ξ‖ ≤ Real.exp (-(x - ξ) / s) * ‖f‖ := by
    filter_upwards [ae_le_norm_Linf_Icc f] with ξ hξ hm
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hξ ⟨hm.1.le, hm.2.trans hmem.2⟩) (Real.exp_pos _).le
  calc ‖∫ ξ in (0 : ℝ)..x, Real.exp (-(x - ξ) / s) * (f : ℝ → ℝ) ξ‖
      ≤ ∫ ξ in (0 : ℝ)..x, Real.exp (-(x - ξ) / s) * ‖f‖ :=
        intervalIntegral.norm_integral_le_of_norm_le hmem.1 hae
          ((by fun_prop : Continuous fun ξ ↦ Real.exp (-(x - ξ) / s) * ‖f‖).intervalIntegrable
            0 x)
    _ = s * (1 - Real.exp (-x / s)) * ‖f‖ := by
        rw [intervalIntegral.integral_mul_const, integral_exp_neg_sub_div hs.ne' x 0, sub_zero]
    _ ≤ s * 1 * ‖f‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-x / s)]) hs.le) (norm_nonneg f)
    _ = s * ‖f‖ := by ring

private theorem intervalIntegral_s_one_sub_exp (s : ℝ) (f : Lp ℝ ∞ μ01) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ ξ in Ioc 0 x, s * (1 - Real.exp (-(x - ξ) / s)) * (f : ℝ → ℝ) ξ =
      s * volterraFun f x -
        s * (∫ ξ in (0 : ℝ)..x, Real.exp (-(x - ξ) / s) * (f : ℝ → ℝ) ξ) := by
  have hint : IntegrableOn (fun ξ ↦ Real.exp (s⁻¹ * ξ) * (f : ℝ → ℝ) ξ) (Icc (0 : ℝ) 1) volume :=
    memLp_one_iff_integrable.mp ((memLp_mulExp s⁻¹ f).mono_exponent (by simp))
  have h1 : IntervalIntegrable (fun ξ ↦ Real.exp (s⁻¹ * ξ) * (f : ℝ → ℝ) ξ) volume 0 x :=
    intervalIntegrable_iff.mpr (hint.mono_set (uIoc_subset_Icc01 ⟨le_rfl, zero_le_one⟩ hx))
  have hexp : IntervalIntegrable
      (fun ξ ↦ s * (Real.exp (-(x - ξ) / s) * (f : ℝ → ℝ) ξ)) volume 0 x := by
    refine (h1.const_mul (s * Real.exp (-x / s))).congr fun ξ _ ↦ ?_
    calc s * Real.exp (-x / s) * (Real.exp (s⁻¹ * ξ) * (f : ℝ → ℝ) ξ)
        = s * ((Real.exp (-x / s) * Real.exp (s⁻¹ * ξ)) * (f : ℝ → ℝ) ξ) := by ring
      _ = s * (Real.exp (-(x - ξ) / s) * (f : ℝ → ℝ) ξ) := by rw [← Real.exp_add]; congr 3; ring
  rw [← intervalIntegral.integral_of_le hx.1]
  have hcongr : ∫ ξ in (0 : ℝ)..x, s * (1 - Real.exp (-(x - ξ) / s)) * (f : ℝ → ℝ) ξ =
      ∫ ξ in (0 : ℝ)..x, (s * (f : ℝ → ℝ) ξ -
        s * (Real.exp (-(x - ξ) / s) * (f : ℝ → ℝ) ξ)) :=
    intervalIntegral.integral_congr fun ξ _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_sub
    ((intervalIntegrable_coeFn_Linf f ⟨le_rfl, zero_le_one⟩ hx).const_mul s) hexp,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← volterraFun_def]

private theorem volterraLinf_comp_volterraExpOp {s : ℝ} (hs : 0 < s) :
    volterraLinf.comp (volterraExpOp s) = s • volterraLinf - s • volterraExpOp s := by
  ext f : 1; rw [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, smul_apply]
  refine Lp.ext ?_
  filter_upwards [volterraLinf_coeFn_ae (volterraExpOp s f),
    Lp.coeFn_sub (s • volterraLinf f) (s • volterraExpOp s f),
    Lp.coeFn_smul s (volterraLinf f), Lp.coeFn_smul s (volterraExpOp s f),
    volterraLinf_coeFn_ae f, volterraExpOp_coeFn_ae s f,
    ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 h4 h5 h6 hx
  rw [h1, h2, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    h5, h6, volterraFun_def, intervalIntegral.integral_of_le hx.1]
  have hcongr : ∫ t in Ioc 0 x, (volterraExpOp s f : ℝ → ℝ) t =
      ∫ t in Ioc 0 x, Real.exp (-t / s) * ∫ ξ in Ioc 0 t, Real.exp (ξ / s) * (f : ℝ → ℝ) ξ := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (volterraExpOp_coeFn_ae s f)] with t ht hm
    rw [ht ⟨hm.1.le, hm.2.trans hx.2⟩, intervalIntegral.integral_of_le hm.1.le,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hm : IntegrableOn (fun ξ ↦ Real.exp (s⁻¹ * ξ) * (f : ℝ → ℝ) ξ) (Icc (0 : ℝ) 1) volume :=
    memLp_one_iff_integrable.mp ((memLp_mulExp s⁻¹ f).mono_exponent (by simp))
  have hψ : IntegrableOn (fun ξ ↦ Real.exp (ξ / s) * (f : ℝ → ℝ) ξ) (Ioc 0 x) volume :=
    (hm.mono_set fun ξ (hξ : ξ ∈ Ioc 0 x) ↦ ⟨hξ.1.le, hξ.2.trans hx.2⟩).congr_fun
      (fun ξ _ ↦ by dsimp only; rw [mul_comm s⁻¹, ← div_eq_mul_inv]) measurableSet_Ioc
  rw [hcongr, setIntegral_Ioc_mul_setIntegral_Ioc
    ((by fun_prop : Continuous fun t ↦ Real.exp (-t / s)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) hψ, ← intervalIntegral_s_one_sub_exp s f hx]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
  rw [← intervalIntegral.integral_of_le hξ.2, integral_exp_neg_div hs.ne' ξ x]
  have hexp1 : Real.exp (-ξ / s) * Real.exp (ξ / s) = 1 := by
    rw [← Real.exp_add, show -ξ / s + ξ / s = 0 by ring, Real.exp_zero]
  have hexp2 : Real.exp (-x / s) * Real.exp (ξ / s) = Real.exp (-(x - ξ) / s) := by
    rw [← Real.exp_add]; congr 1; ring
  calc s * (Real.exp (-ξ / s) - Real.exp (-x / s)) * (Real.exp (ξ / s) * (f : ℝ → ℝ) ξ)
      = s * (Real.exp (-ξ / s) * Real.exp (ξ / s) -
          Real.exp (-x / s) * Real.exp (ξ / s)) * (f : ℝ → ℝ) ξ := by ring
    _ = s * (1 - Real.exp (-(x - ξ) / s)) * (f : ℝ → ℝ) ξ := by rw [hexp1, hexp2]

private theorem volterraExpOp_comm_volterraLinf {s : ℝ} (hs : 0 < s) :
    (volterraExpOp s).comp volterraLinf = volterraLinf.comp (volterraExpOp s) := by
  rw [volterraLinf_comp_volterraExpOp hs]; ext u : 1
  rw [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, smul_apply]
  refine Lp.ext ?_
  filter_upwards [volterraExpOp_coeFn_ae s (volterraLinf u),
    Lp.coeFn_sub (s • volterraLinf u) (s • volterraExpOp s u),
    Lp.coeFn_smul s (volterraLinf u), Lp.coeFn_smul s (volterraExpOp s u),
    volterraLinf_coeFn_ae u, volterraExpOp_coeFn_ae s u,
    ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 h4 h5 h6 hx
  rw [h1, h2, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    h5, h6, intervalIntegral.integral_of_le hx.1]
  have hlhs : ∫ ξ in Ioc 0 x, Real.exp (-(x - ξ) / s) * (volterraLinf u : ℝ → ℝ) ξ =
      ∫ ξ in Ioc 0 x, Real.exp (-(x - ξ) / s) * ∫ η in Ioc 0 ξ, (u : ℝ → ℝ) η := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (volterraLinf_coeFn_ae u)]
      with ξ hξ hm
    rw [hξ ⟨hm.1.le, hm.2.trans hx.2⟩, volterraFun_def, intervalIntegral.integral_of_le hm.1.le]
  have hexp : Continuous fun ξ ↦ Real.exp (-(x - ξ) / s) := by fun_prop
  rw [hlhs, setIntegral_Ioc_mul_setIntegral_Ioc
    (hexp.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((integrableOn_Icc_coeFn_Linf u).mono_set fun η hη ↦ ⟨hη.1.le, hη.2.trans hx.2⟩),
    ← intervalIntegral_s_one_sub_exp s u hx]
  refine setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
  rw [← intervalIntegral.integral_of_le hη.2, integral_exp_neg_sub_div hs.ne' x η]

/-- Pointwise representative of the explicit resolvent `(volterraLinf + s • id)⁻¹` on `[0, 1]`. -/
def volterraResolventFun (s : ℝ) (f : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))) (x : ℝ) : ℝ :=
  s⁻¹ * (f : ℝ → ℝ) x - (s ^ 2)⁻¹ * ∫ ξ in (0 : ℝ)..x, Real.exp (-(x - ξ) / s) * (f : ℝ → ℝ) ξ

/-- Definitional unfolding of `volterraResolventFun`. -/
theorem volterraResolventFun_def (s : ℝ) (f : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)))
    (x : ℝ) :
    volterraResolventFun s f x = s⁻¹ * (f : ℝ → ℝ) x -
      (s ^ 2)⁻¹ * ∫ ξ in (0 : ℝ)..x, Real.exp (-(x - ξ) / s) * (f : ℝ → ℝ) ξ := by rfl

/-- Explicit bounded resolvent `Q_s = (volterraLinf + s • id)⁻¹` on `L^∞(0, 1)`. -/
def volterraResolvent (s : ℝ) :
    Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)) :=
  s⁻¹ • ContinuousLinearMap.id ℝ _ - (s ^ 2)⁻¹ • volterraExpOp s

/-- Almost-everywhere representative of `volterraResolvent s f` on `[0, 1]`. -/
theorem volterraResolvent_coeFn_ae (s : ℝ) (f : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))) :
    (volterraResolvent s f : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      volterraResolventFun s f := by
  rw [volterraResolvent, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply]
  filter_upwards [Lp.coeFn_sub (s⁻¹ • f) ((s ^ 2)⁻¹ • volterraExpOp s f),
    Lp.coeFn_smul s⁻¹ f, Lp.coeFn_smul (s ^ 2)⁻¹ (volterraExpOp s f),
    volterraExpOp_coeFn_ae s f] with x hsub h1 h2 hexp
  rw [hsub, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hexp,
    volterraResolventFun_def]

/-- Operator-norm bound `‖volterraResolvent s‖ ≤ 2 / s` for `s > 0`. -/
theorem norm_volterraResolvent_le {s : ℝ} (hs : 0 < s) : ‖volterraResolvent s‖ ≤ 2 / s := by
  dsimp [volterraResolvent]
  calc ‖s⁻¹ • ContinuousLinearMap.id ℝ (Lp ℝ ∞ μ01) - (s ^ 2)⁻¹ • volterraExpOp s‖
      ≤ ‖s⁻¹ • ContinuousLinearMap.id ℝ (Lp ℝ ∞ μ01)‖ + ‖(s ^ 2)⁻¹ • volterraExpOp s‖ :=
        norm_sub_le _ _
    _ ≤ s⁻¹ * 1 + (s ^ 2)⁻¹ * s := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
          Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
        exact add_le_add (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
          (inv_nonneg.mpr hs.le)) (mul_le_mul_of_nonneg_left (norm_volterraExpOp_le hs)
          (inv_nonneg.mpr (sq_nonneg s)))
    _ = 2 / s := by field_simp; ring

/-- Right-inverse identity `(volterraLinf + s • id) ∘L volterraResolvent s = id` for `s > 0`. -/
theorem volterraLinf_add_smul_id_comp_volterraResolvent {s : ℝ} (hs : 0 < s) :
    (volterraLinf + s • ContinuousLinearMap.id ℝ _).comp (volterraResolvent s) =
      ContinuousLinearMap.id ℝ _ := by
  dsimp [volterraResolvent]
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp,
    volterraLinf_comp_volterraExpOp hs]
  ext f : 1
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_sub, smul_smul]
  rw [inv_mul_cancel₀ hs.ne', show (s ^ 2)⁻¹ * s = s⁻¹ by field_simp, one_smul]; abel

/-- Left-inverse identity `volterraResolvent s ∘L (volterraLinf + s • id) = id` for `s > 0`. -/
theorem volterraResolvent_comp_volterraLinf_add_smul_id {s : ℝ} (hs : 0 < s) :
    (volterraResolvent s).comp (volterraLinf + s • ContinuousLinearMap.id ℝ _) =
      ContinuousLinearMap.id ℝ _ := by
  have hQ : (volterraResolvent s).comp volterraLinf =
      volterraLinf.comp (volterraResolvent s) := by
    dsimp [volterraResolvent]
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
      volterraExpOp_comm_volterraLinf hs]
  have hcomm : (volterraResolvent s).comp (volterraLinf + s • ContinuousLinearMap.id ℝ _) =
      (volterraLinf + s • ContinuousLinearMap.id ℝ _).comp (volterraResolvent s) := by
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hQ,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  rw [hcomm, volterraLinf_add_smul_id_comp_volterraResolvent hs]

/-- The Volterra operator on `L^∞(0, 1)` is of positive type with resolvent constant `κ = 2`. -/
theorem isPositiveType_volterraLinf : volterraLinf.IsPositiveType 2 := by
  rw [ContinuousLinearMap.isPositiveType_iff]
  refine ⟨by norm_num, fun s hs ↦ ?_⟩
  let e : Lp ℝ ∞ μ01 ≃L[ℝ] Lp ℝ ∞ μ01 :=
    ContinuousLinearEquiv.ofContinuousLinearMap (volterraLinf + s • ContinuousLinearMap.id ℝ _)
      (volterraResolvent s)
      (volterraLinf_add_smul_id_comp_volterraResolvent hs)
      (volterraResolvent_comp_volterraLinf_add_smul_id hs)
  exact ⟨e, rfl, norm_volterraResolvent_le hs⟩

/-- Identification of `volterraLinf.posResolvent s` with `volterraResolvent s` for `s > 0`. -/
theorem posResolvent_volterraLinf {s : ℝ} (hs : 0 < s) :
    volterraLinf.posResolvent s = volterraResolvent s :=
  volterraLinf.posResolvent_eq_of_right_inv isPositiveType_volterraLinf hs
    (volterraLinf_add_smul_id_comp_volterraResolvent hs)

/-! ### 4. Pre-adjoint on `L^1(0, 1)`, compactness, and weak*-to-norm continuity -/

/-- Pointwise representative `(volterraPreadjointFun v)(x) = ∫ ξ in x..1, v ξ` on `[0, 1]`. -/
def volterraPreadjointFun (v : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) (x : ℝ) : ℝ :=
  ∫ ξ in x..(1 : ℝ), (v : ℝ → ℝ) ξ

/-- Definitional unfolding of `volterraPreadjointFun`. -/
theorem volterraPreadjointFun_def (v : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) (x : ℝ) :
    volterraPreadjointFun v x = ∫ ξ in x..(1 : ℝ), (v : ℝ → ℝ) ξ := by rfl

private theorem abs_volterraPreadjointFun_le (v : Lp ℝ 1 μ01) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : |volterraPreadjointFun v x| ≤ ‖v‖ := by
  rw [volterraPreadjointFun_def, intervalIntegral.integral_of_le hx.2, ← Real.norm_eq_abs,
    L1.norm_eq_integral_norm v]
  exact (norm_integral_le_integral_norm _).trans <| setIntegral_mono_set
    (integrableOn_Icc_coeFn_L1 v).norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun ξ hξ ↦ ⟨hx.1.trans hξ.1.le, hξ.2⟩)

private theorem memLp_volterraPreadjointFun (v : Lp ℝ 1 μ01) :
    MemLp (volterraPreadjointFun v) 1 μ01 := by
  have hint : IntegrableOn (v : ℝ → ℝ) (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]; exact integrableOn_Icc_coeFn_L1 v
  have hcont : ContinuousOn (volterraPreadjointFun v) (Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun x ↦ ∫ ξ in x..(1 : ℝ), (v : ℝ → ℝ) ξ) (Icc (0 : ℝ) 1)
    simpa [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval_left hint
  refine (memLp_top_of_bound (hcont.aestronglyMeasurable measurableSet_Icc) ‖v‖ ?_).mono_exponent
    (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simpa [Real.norm_eq_abs] using abs_volterraPreadjointFun_le v hx

/-- The pre-adjoint operator `v ↦ (x ↦ ∫ ξ in x..1, v ξ)` on `L^1(0, 1)`. -/
def volterraPreadjoint :
    Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_volterraPreadjointFun v).toLp (volterraPreadjointFun v)
      map_add' := fun v w ↦ Lp.ext <| by
        filter_upwards [(memLp_volterraPreadjointFun (v + w)).coeFn_toLp,
          Lp.coeFn_add ((memLp_volterraPreadjointFun v).toLp _)
            ((memLp_volterraPreadjointFun w).toLp _),
          (memLp_volterraPreadjointFun v).coeFn_toLp,
          (memLp_volterraPreadjointFun w).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 h4 hx
        have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
        rw [h1, h2, Pi.add_apply, h3, h4, volterraPreadjointFun_def, volterraPreadjointFun_def,
          volterraPreadjointFun_def, ← intervalIntegral.integral_add
            (intervalIntegrable_iff.mpr ((integrableOn_Icc_coeFn_L1 v).mono_set
              (uIoc_subset_Icc01 hx h1m)))
            (intervalIntegrable_iff.mpr ((integrableOn_Icc_coeFn_L1 w).mono_set
              (uIoc_subset_Icc01 hx h1m)))]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add v w)] with ξ hξ hm
        simpa [Pi.add_apply] using hξ (uIoc_subset_Icc01 hx h1m hm)
      map_smul' := fun c v ↦ Lp.ext <| by
        filter_upwards [(memLp_volterraPreadjointFun (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_volterraPreadjointFun v).toLp _),
          (memLp_volterraPreadjointFun v).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 hx
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3,
          volterraPreadjointFun_def, volterraPreadjointFun_def, ← smul_eq_mul,
          ← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul c v)]
          with ξ hξ hm
        simpa [Pi.smul_apply, smul_eq_mul] using
          hξ (uIoc_subset_Icc01 hx ⟨zero_le_one, le_rfl⟩ hm) }
    1 fun v ↦ by
      change ‖(memLp_volterraPreadjointFun v).toLp (volterraPreadjointFun v)‖ ≤ 1 * ‖v‖
      rw [one_mul, L1.norm_eq_integral_norm]
      have hae : ∀ᵐ x ∂μ01,
          ‖((memLp_volterraPreadjointFun v).toLp (volterraPreadjointFun v) : ℝ → ℝ) x‖ ≤ ‖v‖ := by
        filter_upwards [(memLp_volterraPreadjointFun v).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x hx hm
        rw [hx, Real.norm_eq_abs]; exact abs_volterraPreadjointFun_le v hm
      calc ∫ x, ‖((memLp_volterraPreadjointFun v).toLp (volterraPreadjointFun v) : ℝ → ℝ) x‖ ∂μ01
          ≤ ∫ _x, ‖v‖ ∂μ01 := integral_mono_ae
            (memLp_one_iff_integrable.mp (Lp.memLp ((memLp_volterraPreadjointFun v).toLp _))).norm
            (integrable_const _) hae
        _ = ‖v‖ := by simp [Measure.real_def, Real.volume_Icc]

/-- Almost-everywhere representative of `volterraPreadjoint v` on `[0, 1]`. -/
theorem volterraPreadjoint_coeFn_ae (v : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    (volterraPreadjoint v : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] volterraPreadjointFun v :=
  (memLp_volterraPreadjointFun v).coeFn_toLp

/-- Operator-norm bound `‖volterraPreadjoint‖ ≤ 1`. -/
theorem norm_volterraPreadjoint_le_one : ‖volterraPreadjoint‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pre-adjoint duality identity between `volterraLinf` on `L^∞(0, 1)` and `volterraPreadjoint`
on `L^1(0, 1)` under `MeasureTheory.Lp.dualEquiv`. -/
theorem volterraLinf_preadjoint (u : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)))
    (v : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    Lp.dualEquiv ℝ (volume.restrict (Icc (0 : ℝ) 1)) ∞ 1 ENNReal.one_ne_top (volterraLinf u) v =
      Lp.dualEquiv ℝ (volume.restrict (Icc (0 : ℝ) 1)) ∞ 1 ENNReal.one_ne_top u
        (volterraPreadjoint v) := by
  simp only [Lp.dualEquiv_apply]
  have hlhs : ∫ x, (volterraLinf u : ℝ → ℝ) x * (v : ℝ → ℝ) x ∂μ01 =
      ∫ x in Ioc (0 : ℝ) 1, (v : ℝ → ℝ) x * ∫ ξ in Ioc 0 x, (u : ℝ → ℝ) ξ := by
    have h1 : ∫ x, (volterraLinf u : ℝ → ℝ) x * (v : ℝ → ℝ) x ∂μ01 =
        ∫ x in Icc (0 : ℝ) 1, volterraFun u x * (v : ℝ → ℝ) x :=
      integral_congr_ae ((volterraLinf_coeFn_ae u).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [h1, integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [volterraFun_def, intervalIntegral.integral_of_le hx.1.le, mul_comm]
  have hrhs : ∫ ξ, (u : ℝ → ℝ) ξ * (volterraPreadjoint v : ℝ → ℝ) ξ ∂μ01 =
      ∫ ξ in Ioc (0 : ℝ) 1, (∫ x in Ioc ξ 1, (v : ℝ → ℝ) x) * (u : ℝ → ℝ) ξ := by
    have h1 : ∫ ξ, (u : ℝ → ℝ) ξ * (volterraPreadjoint v : ℝ → ℝ) ξ ∂μ01 =
        ∫ ξ in Icc (0 : ℝ) 1, (u : ℝ → ℝ) ξ * volterraPreadjointFun v ξ :=
      integral_congr_ae ((volterraPreadjoint_coeFn_ae v).mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    rw [h1, integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
    rw [volterraPreadjointFun_def, intervalIntegral.integral_of_le hξ.2, mul_comm]
  rw [hlhs, hrhs]
  exact setIntegral_Ioc_mul_setIntegral_Ioc
    ((integrableOn_Icc_coeFn_L1 v).mono_set Ioc_subset_Icc_self)
    ((integrableOn_Icc_coeFn_Linf u).mono_set Ioc_subset_Icc_self)

private theorem isCompactOperator_sum_smulRight {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (φ : ℕ → E →L[ℝ] ℝ) (y : ℕ → E) :
    IsCompactOperator (∑ k ∈ Finset.range n, (φ k).smulRight (y k) : E →L[ℝ] E) := by
  induction n with
  | zero => simpa using (isCompactOperator_zero : IsCompactOperator (0 : E → E))
  | succ m ih =>
      rw [Finset.sum_range_succ]
      refine IsCompactOperator.add ih ?_
      have h1 : IsCompactOperator (φ m) := isCompactOperator_of_locallyCompactSpace_dom (φ m)
      simpa [Function.comp_def] using h1.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (y m))

private def stepPt (N k : ℕ) : ℝ := if k < N + 1 then (k : ℝ) / (N + 1 : ℕ) else 0

private def stepTailLinf (N k : ℕ) : Lp ℝ ∞ μ01 :=
  indicatorConstLp ∞ (s := Icc (stepPt N k) 1) measurableSet_Icc (measure_ne_top _ _) (1 : ℝ)

private def stepCellL1 (N k : ℕ) : Lp ℝ 1 μ01 :=
  indicatorConstLp 1 (s := stepIco (N + 1) k) measurableSet_Ico (measure_ne_top _ _) (1 : ℝ)

private def preadjointApprox (N : ℕ) : Lp ℝ 1 μ01 →L[ℝ] Lp ℝ 1 μ01 :=
  ∑ k ∈ Finset.range (N + 1),
    (Lp.dualEquiv ℝ μ01 ∞ 1 ENNReal.one_ne_top (stepTailLinf N k)).smulRight (stepCellL1 N k)

private theorem norm_volterraPreadjoint_sub_approx_le (N : ℕ) :
    ‖volterraPreadjoint - preadjointApprox N‖ ≤ 1 / ((N : ℝ) + 1) := by
  have hn : 0 < N + 1 := Nat.succ_pos N
  have hnR : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  have hpt : ∀ k, stepPt N k ∈ Icc (0 : ℝ) 1 := fun k ↦ by
    dsimp [stepPt]; split_ifs with hk
    · exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk.le) hnR.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have heval : ∀ k (v : Lp ℝ 1 μ01),
      Lp.dualEquiv ℝ μ01 ∞ 1 ENNReal.one_ne_top (stepTailLinf N k) v =
        volterraPreadjointFun v (stepPt N k) := by
    intro k v; simp only [Lp.dualEquiv_apply, stepTailLinf]
    have hcgr : ∫ x, (indicatorConstLp ∞ (s := Icc (stepPt N k) 1) measurableSet_Icc
        (measure_ne_top μ01 _) (1 : ℝ) : ℝ → ℝ) x * (v : ℝ → ℝ) x ∂μ01 =
        ∫ x, (Icc (stepPt N k) 1).indicator (fun x ↦ (v : ℝ → ℝ) x) x ∂μ01 := by
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (μ := μ01) (p := ∞) (s := Icc (stepPt N k) 1)
        (hs := measurableSet_Icc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x hx
      by_cases hm : x ∈ Icc (stepPt N k) 1 <;> simp [hx, hm]
    rw [hcgr, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left (Icc_subset_Icc_left (hpt k).1), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hpt k).2, ← volterraPreadjointFun_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let d := (volterraPreadjoint - preadjointApprox N) v
  change ‖d‖ ≤ 1 / ((N : ℝ) + 1) * ‖v‖
  rw [L1.norm_eq_integral_norm d, L1.norm_eq_integral_norm v]
  have hae_Ico : ∀ᵐ x ∂μ01, x ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      (ae_iff.mpr (by simp) : ∀ᵐ x ∂μ01, x ≠ 1)] with x hx hne
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  let g : ℝ → ℝ := fun x ↦
    |volterraPreadjointFun v x - volterraPreadjointFun v (stepPt N ⌊x * (N + 1 : ℕ)⌋₊)|
  have hae_d : (fun x ↦ ‖(d : ℝ → ℝ) x‖) =ᵐ[μ01] g := by
    have hH : preadjointApprox N v = ∑ k ∈ Finset.range (N + 1),
        volterraPreadjointFun v (stepPt N k) • stepCellL1 N k := by
      rw [preadjointApprox, sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [ContinuousLinearMap.smulRight_apply, heval]
    filter_upwards [Lp.coeFn_sub (volterraPreadjoint v) (preadjointApprox N v),
      volterraPreadjoint_coeFn_ae v, hH ▸ coeFn_sum_smul_indicator (p := 1) (N + 1)
        (fun k ↦ volterraPreadjointFun v (stepPt N k)) (stepIco (N + 1))
        (fun _ ↦ measurableSet_Ico), hae_Ico] with x hsub hPv hstep hx
    dsimp only [d, g]; rw [Real.norm_eq_abs, sub_apply, hsub, Pi.sub_apply, hPv, hstep]; congr 2
    let k₀ : ℕ := ⌊x * (N + 1 : ℕ)⌋₊
    have hxn : 0 ≤ x * (N + 1 : ℕ) := mul_nonneg hx.1 hnR.le
    have hk₀ : k₀ < N + 1 :=
      (Nat.floor_lt hxn).mpr (by simpa using mul_lt_mul_of_pos_right hx.2 hnR)
    have hxk₀ : x ∈ stepIco (N + 1) k₀ :=
      ⟨(div_le_iff₀ hnR).mpr (Nat.floor_le hxn), (lt_div_iff₀ hnR).mpr (Nat.lt_floor_add_one _)⟩
    rw [Finset.sum_eq_single k₀ (fun k hk hne ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_range.mpr hk₀)))]
    · change volterraPreadjointFun v (stepPt N k₀) *
          (stepIco (N + 1) k₀).indicator (fun _ ↦ (1 : ℝ)) x =
        volterraPreadjointFun v (stepPt N k₀)
      rw [indicator_of_mem hxk₀, mul_one]
    · have hnot : x ∉ stepIco (N + 1) k := Set.disjoint_left.mp
        (pairwiseDisjoint_stepIco hn (Finset.mem_range.mpr hk₀) hk (Ne.symm hne)) hxk₀
      simp [indicator_of_notMem hnot]
  have hg_Icc : IntegrableOn g (Icc (0 : ℝ) 1) volume :=
    (memLp_one_iff_integrable.mp (Lp.memLp d)).norm.congr hae_d
  have hv_norm : IntegrableOn (fun x ↦ ‖(v : ℝ → ℝ) x‖) (Icc (0 : ℝ) 1) volume :=
    (integrableOn_Icc_coeFn_L1 v).norm
  have hg_Ico : IntegrableOn g (Ico (0 : ℝ) 1) volume := hg_Icc.mono_set Ico_subset_Icc_self
  have hsub_cell : ∀ k ∈ Finset.range (N + 1),
      stepIco (N + 1) k ⊆ ⋃ j ∈ Finset.range (N + 1), stepIco (N + 1) j :=
    fun k hk x hx ↦ mem_iUnion₂.mpr ⟨k, hk, hx⟩
  rw [integral_congr_ae hae_d, integral_Icc_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc (f := fun x ↦ ‖(v : ℝ → ℝ) x‖),
    ← integral_Ico_eq_integral_Ioc (f := fun x ↦ ‖(v : ℝ → ℝ) x‖), ← biUnion_stepIco hn,
    integral_biUnion_finset (Finset.range (N + 1)) (s := stepIco (N + 1))
      (fun _ _ ↦ measurableSet_Ico) (pairwiseDisjoint_stepIco hn)
      (fun k hk ↦ (biUnion_stepIco hn ▸ hg_Ico).mono_set (hsub_cell k hk)),
    integral_biUnion_finset (Finset.range (N + 1)) (s := stepIco (N + 1))
      (fun _ _ ↦ measurableSet_Ico) (pairwiseDisjoint_stepIco hn)
      (fun k hk ↦ hv_norm.mono_set (stepIco_subset_Icc01 (Finset.mem_range.mp hk))),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_lt : k < N + 1 := Finset.mem_range.mp hk
  let Ck : ℝ := ∫ ξ in stepIco (N + 1) k, ‖(v : ℝ → ℝ) ξ‖
  have hle_Ck : ∀ x ∈ stepIco (N + 1) k, g x ≤ Ck := fun x hx ↦ by
    have hfl : ⌊x * (N + 1 : ℕ)⌋₊ = k :=
      (Nat.floor_eq_iff (mul_nonneg ((div_nonneg (Nat.cast_nonneg k) hnR.le).trans hx.1)
        hnR.le)).mpr ⟨(div_le_iff₀ hnR).mp hx.1, (lt_div_iff₀ hnR).mp hx.2⟩
    have hpt_k : stepPt N k = (k : ℝ) / (N + 1 : ℕ) := by simp [stepPt, hk_lt]
    dsimp [g]; rw [hfl, hpt_k, abs_sub_comm, volterraPreadjointFun_def, volterraPreadjointFun_def]
    have hx_Icc := stepIco_subset_Icc01 hk_lt hx
    have hk_Icc : (k : ℝ) / (N + 1 : ℕ) ∈ Icc (0 : ℝ) 1 := hpt_k ▸ hpt k
    have hsub_int : (∫ ξ in ((k : ℝ) / (N + 1 : ℕ))..1, (v : ℝ → ℝ) ξ) -
        ∫ ξ in x..1, (v : ℝ → ℝ) ξ = ∫ ξ in ((k : ℝ) / (N + 1 : ℕ))..x, (v : ℝ → ℝ) ξ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_iff.mpr ((integrableOn_Icc_coeFn_L1 v).mono_set
          (uIoc_subset_Icc01 hk_Icc hx_Icc)))
        (intervalIntegrable_iff.mpr ((integrableOn_Icc_coeFn_L1 v).mono_set
          (uIoc_subset_Icc01 hx_Icc ⟨zero_le_one, le_rfl⟩)))]; ring
    rw [hsub_int, intervalIntegral.integral_of_le hx.1, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans <| setIntegral_mono_set
      (hv_norm.mono_set (stepIco_subset_Icc01 hk_lt))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun ξ hξ ↦ ⟨hξ.1.le, hξ.2.trans_lt hx.2⟩)
  calc ∫ x in stepIco (N + 1) k, g x
      ≤ ∫ _x in stepIco (N + 1) k, Ck := setIntegral_mono_on
        (hg_Ico.mono_set (biUnion_stepIco hn ▸ hsub_cell k hk))
        (integrableOn_const (by rw [stepIco, Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ico hle_Ck
    _ = 1 / ((N : ℝ) + 1) * Ck := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, stepIco, Real.volume_Ico]
        have hlen : (((k : ℝ) + 1) / (N + 1 : ℕ)) - ((k : ℝ) / (N + 1 : ℕ)) =
            1 / ((N : ℝ) + 1) := by push_cast; ring
        rw [hlen, ENNReal.toReal_ofReal (by positivity)]

private theorem tendsto_of_norm_sub_le_inv_succ {E : Type*} [NormedAddCommGroup E]
    {T : E} {A : ℕ → E} (hA : ∀ N, ‖T - A N‖ ≤ 1 / ((N : ℝ) + 1)) :
    Tendsto A atTop (𝓝 T) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  refine (hA N).trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 1 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
  have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

/-- Compactness of the pre-adjoint operator `volterraPreadjoint` on `L^1(0, 1)`. -/
theorem isCompactOperator_volterraPreadjoint : IsCompactOperator volterraPreadjoint :=
  isCompactOperator_of_tendsto
    (tendsto_of_norm_sub_le_inv_succ norm_volterraPreadjoint_sub_approx_le)
    (Filter.Eventually.of_forall fun N ↦ isCompactOperator_sum_smulRight (N + 1) _ _)

/-- Compactness of the Volterra operator `volterraLinf` on `L^∞(0, 1)`. -/
theorem isCompactOperator_volterraLinf : IsCompactOperator volterraLinf := by
  let dualEval (N k : ℕ) : Lp ℝ ∞ μ01 →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (stepCellL1 N k)).comp
      (Lp.dualEquiv ℝ μ01 ∞ 1 ENNReal.one_ne_top).toLinearIsometry.toContinuousLinearMap
  let G (N : ℕ) : Lp ℝ ∞ μ01 →L[ℝ] Lp ℝ ∞ μ01 :=
    ∑ k ∈ Finset.range (N + 1), (dualEval N k).smulRight (stepTailLinf N k)
  have htend : Tendsto G atTop (𝓝 volterraLinf) := tendsto_of_norm_sub_le_inv_succ fun N ↦ by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_).trans
      (norm_volterraPreadjoint_sub_approx_le N)
    rw [← (Lp.dualEquiv ℝ μ01 ∞ 1 ENNReal.one_ne_top).norm_map]
    have hdu : Lp.dualEquiv ℝ μ01 ∞ 1 ENNReal.one_ne_top ((volterraLinf - G N) u) =
        (Lp.dualEquiv ℝ μ01 ∞ 1 ENNReal.one_ne_top u).comp
          (volterraPreadjoint - preadjointApprox N) := by
      ext v; simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      rw [volterraLinf_preadjoint]; congr 1
      dsimp only [G, dualEval]
      rw [preadjointApprox, sum_apply, map_sum, sum_apply, sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, map_smul,
        map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        ContinuousLinearMap.apply_apply, mul_comm]
    rw [hdu]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by rw [(Lp.dualEquiv ℝ μ01 ∞ 1 ENNReal.one_ne_top).norm_map, mul_comm])
  exact isCompactOperator_of_tendsto htend (Filter.Eventually.of_forall fun N ↦
    isCompactOperator_sum_smulRight (N + 1) (dualEval N) _)

/-- Weak*-to-norm sequential continuity of `volterraLinf` on `L^∞(0, 1)`. -/
theorem tendsto_volterraLinf_of_weakStarTendsto
    {u : ℕ → Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))}
    {u₀ : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))}
    (hw : ∀ v : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)),
      Tendsto
        (fun n ↦ Lp.dualEquiv ℝ (volume.restrict (Icc (0 : ℝ) 1)) ∞ 1 ENNReal.one_ne_top (u n) v)
        atTop
        (𝓝 (Lp.dualEquiv ℝ (volume.restrict (Icc (0 : ℝ) 1)) ∞ 1 ENNReal.one_ne_top u₀ v))) :
    Tendsto (fun n ↦ volterraLinf (u n)) atTop (𝓝 (volterraLinf u₀)) := by
  let Φ := Lp.dualEquiv ℝ μ01 ∞ 1 ENNReal.one_ne_top
  have hpt : ∀ v : Lp ℝ 1 μ01, ∃ C : ℝ, ∀ n : ℕ, ‖Φ (u n) v‖ ≤ C := fun v ↦ by
    obtain ⟨C, _, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hw v)).exists_pos_norm_le
    exact ⟨C, fun n ↦ hC _ ⟨n, rfl⟩⟩
  obtain ⟨R, hR⟩ := banach_steinhaus (g := fun n ↦ Φ (u n)) hpt
  let r : ℝ := max R 0
  have hu_ball : ∀ n, u n ∈ Metric.closedBall (0 : Lp ℝ ∞ μ01) r := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, ← Φ.norm_map]
    exact (hR n).trans (le_max_left _ _)
  have hK : IsCompact (closure (volterraLinf '' Metric.closedBall 0 r)) :=
    isCompactOperator_volterraLinf.isCompact_closure_image_closedBall r
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop
    (Filter.frequently_atTop.mpr hfreq)
  obtain ⟨y, _, ψ, hψ_mono, hy_lim⟩ := hK.tendsto_subseq
    (fun k ↦ subset_closure ⟨u (φ k), hu_ball (φ k), rfl⟩)
  have hy_eq : y = volterraLinf u₀ := by
    refine Φ.injective (ContinuousLinearMap.ext fun v ↦ ?_)
    have hc : Continuous fun w : Lp ℝ ∞ μ01 ↦ Φ w v :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp Φ.continuous
    have hl2 : Tendsto (fun k ↦ Φ (volterraLinf (u (φ (ψ k)))) v)
        atTop (𝓝 (Φ (volterraLinf u₀) v)) := by
      simp_rw [Φ, volterraLinf_preadjoint]
      exact (hw (volterraPreadjoint v)).comp (hφ_mono.comp hψ_mono).tendsto_atTop
    exact tendsto_nhds_unique ((hc.tendsto y).comp hy_lim) hl2
  rw [hy_eq] at hy_lim
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hy_lim ε hε
  exact (hk k le_rfl).not_ge (hφ_ge (ψ k))

/-! ### 5. Non-density and exact characterization of `closure (range volterraLinf)` -/

/-- Distance lower bound: the constant-`1` element of `L^∞(0, 1)` has distance at least `1` from
every element of `ran(volterraLinf)`. -/
theorem one_le_norm_const_one_sub_volterraLinf
    (w : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))) :
    1 ≤ ‖Lp.const ∞ (volume.restrict (Icc (0 : ℝ) 1)) (1 : ℝ) - volterraLinf w‖ := by
  by_contra hlt; push Not at hlt
  let c1 : Lp ℝ ∞ μ01 := Lp.const ∞ μ01 (1 : ℝ)
  let ε : ℝ := (1 - ‖c1 - volterraLinf w‖) / 2
  have hε : 0 < ε := by dsimp [ε, c1]; linarith
  let δ : ℝ := min (1 / 2) (ε / (‖w‖ + 1))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hsub : Ioo 0 δ ⊆ Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨hx.1.le, hx.2.le.trans ((min_le_left _ _).trans (by norm_num))⟩
  have hae : ∀ᵐ x ∂μ01, |1 - volterraFun w x| ≤ 1 - 2 * ε := by
    filter_upwards [Lp.coeFn_sub c1 (volterraLinf w), Lp.coeFn_const ∞ μ01 (1 : ℝ),
      volterraLinf_coeFn_ae w, Lp.ae_norm_le_norm_top (c1 - volterraLinf w)] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Function.const_apply, h3, Real.norm_eq_abs] at h4
    dsimp [ε, c1]; linarith
  have hbad : Ioo 0 δ ⊆ {x | ¬ |1 - volterraFun w x| ≤ 1 - 2 * ε} := fun x hx ↦ by
    have hwx : |volterraFun w x| ≤ ε := (abs_volterraFun_le_mul w (hsub hx)).trans <|
      (mul_le_mul (by linarith) hx.2.le hx.1.le (by positivity)).trans <|
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
          (mul_div_cancel₀ ε (by positivity))
    exact not_le.mpr (by linarith [abs_le.mp hwx, le_abs_self (1 - volterraFun w x)])
  have hnull : μ01 (Ioo 0 δ) = 0 := measure_mono_null hbad (ae_iff.mp hae)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
    Real.volume_Ioo, sub_zero] at hnull
  exact (ENNReal.ofReal_pos.mpr hδ0).ne' hnull

/-- Non-density of `ran(volterraLinf)`: the constant-`1` function does not belong to
`closure (range volterraLinf)`. -/
theorem const_one_not_mem_closure_range_volterraLinf :
    Lp.const ∞ (volume.restrict (Icc (0 : ℝ) 1)) (1 : ℝ) ∉
      closure (volterraLinf.range : Set (Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)))) := by
  intro hmem
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hmem (1 / 2) (by norm_num)
  rw [dist_eq_norm] at hw
  change ‖Lp.const ∞ μ01 (1 : ℝ) - volterraLinf w‖ < 1 / 2 at hw
  linarith [one_le_norm_const_one_sub_volterraLinf w]

/-- Every element of `L^∞(0, 1)` admitting a continuous representative on `[0, 1]` vanishing at
`0` lies in `closure (range volterraLinf)`. -/
theorem continuous_zero_mem_closure_range_volterraLinf
    {f : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) (hg0 : g 0 = 0)
    (hfg : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), (f : ℝ → ℝ) x = g x) :
    f ∈ closure (volterraLinf.range : Set (Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)))) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg (ε / 3) (by positivity)
  let q : Polynomial ℝ := p - Polynomial.C (p.eval 0)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    q.derivative.continuous.norm.continuousOn
  have hu : MemLp (fun ξ ↦ q.derivative.eval ξ) ∞ μ01 := by
    refine memLp_top_of_bound q.derivative.continuous.aestronglyMeasurable (max M 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    exact (hM ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
  let u : Lp ℝ ∞ μ01 := hu.toLp (fun ξ ↦ q.derivative.eval ξ)
  refine ⟨volterraLinf u, ⟨u, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hle : ‖f - volterraLinf u‖ ≤ 2 * ε / 3 := by
    refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
    filter_upwards [Lp.coeFn_sub f (volterraLinf u), hfg, volterraLinf_coeFn_ae u,
      ae_restrict_mem measurableSet_Icc] with x hsub hfx hGu hx
    rw [hsub, Pi.sub_apply, hfx, hGu, Real.norm_eq_abs]
    have hcgr : ∫ ξ in (0 : ℝ)..x, (u : ℝ → ℝ) ξ = ∫ ξ in (0 : ℝ)..x, q.derivative.eval ξ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.coeFn_toLp] with ξ hξ hm
      exact hξ (uIoc_subset_Icc01 ⟨le_rfl, zero_le_one⟩ hx hm)
    have hval : volterraFun u x = p.eval x - p.eval 0 := by
      rw [volterraFun_def, hcgr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ξ _ ↦ q.hasDerivAt ξ) (q.derivative.continuous.intervalIntegrable 0 x)]
      simp [q]
    have hp0 : |p.eval 0| < ε / 3 := by simpa [hg0] using hp 0 ⟨le_rfl, zero_le_one⟩
    have hgx : g x - (p.eval x - p.eval 0) = (g x - p.eval x) + p.eval 0 := by ring
    rw [hval, hgx]
    calc |(g x - p.eval x) + p.eval 0|
        ≤ |g x - p.eval x| + |p.eval 0| := abs_add_le _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add (by rw [abs_sub_comm]; exact (hp x hx).le) hp0.le
      _ = 2 * ε / 3 := by ring
  linarith

/-- Exact characterization of `closure (range volterraLinf)` on `L^∞(0, 1)` as `C_0[0, 1]`. -/
theorem mem_closure_range_volterraLinf_iff
    (f : Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))) :
    f ∈ closure (volterraLinf.range : Set (Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1)))) ↔
      ∃ g : C(Icc (0 : ℝ) 1, ℝ), g ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 ∧
        (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun x ↦ if hx : x ∈ Icc (0 : ℝ) 1 then g ⟨x, hx⟩ else 0 := by
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg0, hfg⟩ ↦ ?_⟩
  · have hex : ∀ k : ℕ, ∃ w : Lp ℝ ∞ μ01, ‖f - volterraLinf w‖ < (1 / 2 : ℝ) ^ k := fun k ↦ by
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hf ((1 / 2 : ℝ) ^ k) (by positivity)
      exact ⟨w, by simpa [dist_eq_norm] using hw⟩
    choose w hw using hex
    let gk (k : ℕ) : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ volterraFun (w k) x.val,
        continuousOn_iff_continuous_domRestrict.mp (continuousOn_volterraFun (w k))⟩
    have hcauchy : CauchySeq gk := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨K, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      have hle : ‖gk m - gk n‖ ≤ ‖volterraLinf (w m) - volterraLinf (w n)‖ := by
        rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro x
        change |volterraFun (w m) x.val - volterraFun (w n) x.val| ≤ _
        have hsub_v : volterraFun (w m - w n) x.val =
            volterraFun (w m) x.val - volterraFun (w n) x.val := by
          rw [sub_eq_add_neg (w m), (neg_one_smul ℝ (w n)).symm, volterraFun_add _ _ x.property,
            volterraFun_smul _ _ x.property]; ring
        rw [← hsub_v, ← map_sub]
        exact abs_volterraFun_le_norm_volterraLinf (w m - w n) x.property
      have hm_lt : ‖f - volterraLinf (w m)‖ < ε / 2 := (hw m).trans_le <|
        (pow_le_pow_of_le_one (by positivity) (by norm_num) hm).trans hK.le
      have hn_lt : ‖f - volterraLinf (w n)‖ < ε / 2 := (hw n).trans_le <|
        (pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans hK.le
      calc ‖gk m - gk n‖ ≤ ‖(volterraLinf (w m) - f) + (f - volterraLinf (w n))‖ := by
            simpa [sub_add_sub_cancel] using hle
        _ ≤ ‖f - volterraLinf (w m)‖ + ‖f - volterraLinf (w n)‖ := by
            simpa [norm_sub_rev] using
              norm_add_le (volterraLinf (w m) - f) (f - volterraLinf (w n))
        _ < ε / 2 + ε / 2 := add_lt_add hm_lt hn_lt
        _ = ε := add_halves ε
    obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hgk0 : (fun k ↦ gk k ⟨0, ⟨le_rfl, zero_le_one⟩⟩) = fun _ ↦ 0 :=
      funext fun k ↦ volterraFun_zero (w k)
    have hg0 : g ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 := tendsto_nhds_unique
      (((continuous_eval_const ⟨0, ⟨le_rfl, zero_le_one⟩⟩).tendsto g).comp hg_lim)
      (by rw [Function.comp_def, hgk0]; exact tendsto_const_nhds)
    refine ⟨g, hg0, ?_⟩
    have hae_k : ∀ k : ℕ, ∀ᵐ x ∂μ01, ∀ hx : x ∈ Icc (0 : ℝ) 1,
        |(f : ℝ → ℝ) x - g ⟨x, hx⟩| ≤ (1 / 2 : ℝ) ^ k + ‖gk k - g‖ := fun k ↦ by
      filter_upwards [Lp.coeFn_sub f (volterraLinf (w k)), volterraLinf_coeFn_ae (w k),
        Lp.ae_norm_le_norm_top (f - volterraLinf (w k))] with x hsub hGw hnorm hx
      rw [hsub, Pi.sub_apply, hGw, Real.norm_eq_abs] at hnorm
      have hg_diff : |volterraFun (w k) x - g ⟨x, hx⟩| ≤ ‖gk k - g‖ := by
        change |gk k ⟨x, hx⟩ - g ⟨x, hx⟩| ≤ ‖gk k - g‖
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (gk k - g) ⟨x, hx⟩
      exact (abs_sub_le _ (volterraFun (w k) x) _).trans
        (add_le_add (hnorm.trans (hw k).le) hg_diff)
    filter_upwards [ae_all_iff.mpr hae_k, ae_restrict_mem measurableSet_Icc] with x hxk hx
    simp only [hx, ↓reduceDIte]
    have htend0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k + ‖gk k - g‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).add (tendsto_iff_norm_sub_tendsto_zero.mp hg_lim)
    exact sub_eq_zero.mp <| abs_eq_zero.mp <| le_antisymm
      (ge_of_tendsto htend0 (Filter.Eventually.of_forall fun k ↦ hxk k hx)) (abs_nonneg _)
  · let G : ℝ → ℝ := fun x ↦ if hx : x ∈ Icc (0 : ℝ) 1 then g ⟨x, hx⟩ else 0
    have hG_eq : (Icc (0 : ℝ) 1).domRestrict G = g := by
      ext ⟨x, hx⟩; change (if h : x ∈ Icc (0 : ℝ) 1 then g ⟨x, h⟩ else 0) = g ⟨x, hx⟩
      simp only [hx, ↓reduceDIte]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hG0 : G 0 = 0 := by
      change (if h : (0 : ℝ) ∈ Icc (0 : ℝ) 1 then g ⟨0, h⟩ else 0) = 0
      simp only [h0, ↓reduceDIte, hg0]
    exact continuous_zero_mem_closure_range_volterraLinf
      (continuousOn_iff_continuous_domRestrict.mpr (hG_eq ▸ g.continuous)) hG0 hfg

end MeasureTheory
