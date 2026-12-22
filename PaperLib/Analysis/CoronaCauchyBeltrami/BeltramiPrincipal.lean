module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyRegularity
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Principal Beltrami Solution via Riesz–Thorin and Neumann Series

This module constructs the principal solution `f(w) = w + T(h)(w)` of the planar Beltrami
equation `∂_{\bar z} f = μ * ∂_z f` for a compactly supported measurable Beltrami coefficient `μ`
with `‖μ‖_∞ ≤ k < 1`.

1. **Riesz–Thorin interpolation for the Beurling operator**: interpolating the `L²` contraction
   `‖B₂‖ ≤ 1` (`TauCeti.norm_beurlingL2_le`) with the `L⁴` Mihlin–Hörmander bound
   (`TauCeti.exists_eLpNorm_beurlingL2_le`) gives `‖B_p‖ ≤ M₁ ^ (2 - 4 / p)` for `2 < p < 4`,
   yielding `p ∈ (2, 4)` with `k * ‖B_p‖ < 1`.
2. **Neumann fixed point**: multiplication by `μ` has norm `≤ k` on `L^p(ℂ)`, so `g ↦ μ + μ B_p g`
   is a strict contraction on `L^p(ℂ)` with a unique fixed point `h ∈ L^p(ℂ)` supported in
   `support μ`.
3. **Principal Beltrami map**: `principalBeltramiMap` defines `f(w) = w + T(h)(w)` and establishes
   its continuity, cocompact decay, properness, `IsACLOn`, a.e. Fréchet differentiability,
   a.e. Beltrami equation, `L^p` derivative bound, `L²_loc` gradient energy, holomorphy outside
   `tsupport μ`, and uniform sup-norm / Hölder / `L^p`-gradient bounds depending only on
   `(p, k, R)`.
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate Topology ContDiff ENNReal NNReal

/-! ### Step 1: Riesz–Thorin `L^p` norm bound for the Beurling transform -/

/-- Extension of `beurlingL2 ℂ` from `L²` simple functions to all simple functions. -/
private theorem exists_linearMap_beurlingL2 :
    ∃ U : SimpleFunc ℂ ℂ →ₗ[ℂ] (ℂ →ₘ[volume] ℂ),
      ∀ (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume),
        U s = (TauCeti.beurlingL2 ℂ (hs.toLp s) : ℂ →ₘ[volume] ℂ) := by
  let S : Submodule ℂ (SimpleFunc ℂ ℂ) :=
    { carrier := {s | MemLp s 2 volume}
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := MemLp.zero
      smul_mem' := fun c _ hs ↦ hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (ℂ →ₘ[volume] ℂ) :=
    { toFun := fun s ↦ (TauCeti.beurlingL2 ℂ (s.property.toLp s) : ℂ →ₘ[volume] ℂ)
      map_add' := fun a b ↦ by
        have h : TauCeti.beurlingL2 ℂ ((a + b).property.toLp (↑(a + b) : SimpleFunc ℂ ℂ)) =
            TauCeti.beurlingL2 ℂ (a.property.toLp a) +
                TauCeti.beurlingL2 ℂ (b.property.toLp b) := by
          rw [← map_add, ← MemLp.toLp_add]
          exact congrArg (TauCeti.beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℂ →ₘ[volume] ℂ)) h
      map_smul' := fun c a ↦ by
        have h : TauCeti.beurlingL2 ℂ ((c • a).property.toLp (↑(c • a) : SimpleFunc ℂ ℂ)) =
            c • TauCeti.beurlingL2 ℂ (a.property.toLp a) := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg (TauCeti.beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℂ →ₘ[volume] ℂ)) h }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs ↦ LinearMap.congr_fun hU ⟨s, hs⟩⟩

/-- **Riesz–Thorin norm bound for the Beurling operator.** There is a constant `M₁ ≥ 1` such that
`‖beurlingLp p‖ ≤ M₁ ^ (2 - 4 / p)` for every `p ∈ (2, 4)`. -/
theorem exists_const_norm_beurlingLp_le :
    ∃ M₁ : ℝ≥0, 1 ≤ M₁ ∧ ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p), p < 4 →
      ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
        (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ ≤
        (M₁ : ℝ) ^ (2 - 4 / (p : ℝ)) := by
  obtain ⟨M, hM⟩ := TauCeti.exists_eLpNorm_beurlingL2_le (F := ℂ) (p := 4)
    (by norm_num) ENNReal.ofNat_ne_top
  let M₁ : ℝ≥0 := max M 1
  have hM₁_one : 1 ≤ M₁ := le_max_right M 1
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁_one
  have hM₁_bound : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) 4 volume ≤ (M₁ : ℝ≥0∞) * eLpNorm u 4 volume := fun u ↦
    (hM u).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left M 1)) _)
  refine ⟨M₁, hM₁_one, fun p _ hp2 hp4 ↦ ?_⟩
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hp_lt4 : (p : ℝ) < 4 := by exact_mod_cast hp4
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  let θ : ℝ := 2 - 4 / (p : ℝ)
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp [θ]
      have : 4 / (p : ℝ) < 2 := (div_lt_iff₀ hp_pos).mpr (by linarith)
      linarith
    · dsimp [θ]
      have : 1 < 4 / (p : ℝ) := (lt_div_iff₀ hp_pos).mpr (by linarith)
      linarith
  have hp_interp : (p : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (4 : ℝ≥0∞)⁻¹ := by
    have hreal : (p : ℝ)⁻¹ = (1 - θ) * (2 : ℝ)⁻¹ + θ * (4 : ℝ)⁻¹ := by
      dsimp [θ]; field_simp [hp_pos.ne']; ring
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [← ENNReal.ofReal_coe_nnreal, h2, h4,
      ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_mul (by linarith [hθ.2]),
      ← ENNReal.ofReal_mul hθ.1.le,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith [hθ.2]) (by positivity))
        (mul_nonneg hθ.1.le (by positivity)), hreal]
  let Cθ : ℝ≥0 := M₁ ^ θ
  obtain ⟨U, hU⟩ := exists_linearMap_beurlingL2
  have hsimple : ∀ (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume),
      eLpNorm (TauCeti.beurlingL2 ℂ (hs.toLp s)) (p : ℝ≥0∞) volume ≤
        (Cθ : ℝ≥0∞) * eLpNorm s (p : ℝ≥0∞) volume := by
    intro s hs
    have hkey := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top
      (T := U) (μ := volume) (ν := volume)
      (p₀ := 2) (p₁ := 4) (p := (p : ℝ≥0∞)) (q₀ := 2) (q₁ := 4) (q := (p : ℝ≥0∞))
      (by norm_num) (by norm_num) hθ hp_interp hp_interp ENNReal.coe_ne_top
      (M₀ := 1) (M₁ := M₁)
      (fun g ↦ by
        by_cases hg : MemLp g 2 volume
        · rw [hU g hg]
          exact (ContinuousLinearMap.eLpNorm_apply_le_of_norm_le
            (TauCeti.beurlingL2 ℂ) TauCeti.norm_beurlingL2_le (hg.toLp g)).trans_eq
            (by rw [eLpNorm_congr_ae hg.coeFn_toLp])
        · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp two_ne_zero ENNReal.ofNat_ne_top hg,
            ENNReal.coe_one, one_mul]
          exact le_top)
      (fun g ↦ by
        by_cases hg : MemLp g 2 volume
        · rw [hU g hg]
          exact (hM₁_bound (hg.toLp g)).trans_eq (by rw [eLpNorm_congr_ae hg.coeFn_toLp])
        · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp (by norm_num : (4 : ℝ≥0∞) ≠ 0)
              ENNReal.ofNat_ne_top hg, ENNReal.mul_top (by exact_mod_cast hM₁_pos.ne')]
          exact le_top)
      s
    rw [hU s hs, NNReal.one_rpow, one_mul] at hkey
    exact hkey
  have hall : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) (p : ℝ≥0∞) volume ≤
        (Cθ : ℝ≥0∞) * eLpNorm u (p : ℝ≥0∞) volume :=
    (TauCeti.beurlingL2 ℂ).continuous.eLpNorm_apply_le_of_forall_simpleFunc
      ENNReal.ofNat_ne_top hsimple
  have hnorm := TauCeti.norm_beurlingLp_le (F := ℂ) (p := (p : ℝ≥0∞))
    (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top hall
  simpa [Cθ, θ] using hnorm

/-- For any Beltrami bound `0 ≤ k < 1`, there exists an exponent `p ∈ (2, 4)` such that
`k * ‖beurlingLp p‖ < 1`. -/
theorem exists_beurlingLp_mul_lt_one {k : ℝ} (hk : IsBeltramiCoeff k) :
    ∃ (p : ℝ≥0) (hp2 : 2 < p), p < 4 ∧
      k * ‖@TauCeti.beurlingLp ℂ _ _ _ (p : ℝ≥0∞) ⟨one_le_coe_of_two_lt hp2⟩
        (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1 := by
  obtain ⟨M₁, hM₁_one, hbound⟩ := exists_const_norm_beurlingLp_le
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM₁_one)
  have hlim : Tendsto (fun x : ℝ ↦ k * (M₁ : ℝ) ^ (2 - 4 / x)) (𝓝[>] 2) (𝓝 k) := by
    have h1 : Tendsto (fun x : ℝ ↦ 2 - 4 / x) (𝓝[>] 2) (𝓝 0) := by
      have hdiv : Tendsto (fun x : ℝ ↦ (4 : ℝ) / x) (𝓝[>] 2) (𝓝 (4 / 2)) :=
        (tendsto_const_nhds.div tendsto_id (by norm_num)).mono_left nhdsWithin_le_nhds
      convert (tendsto_const_nhds (x := (2 : ℝ))).sub hdiv
      norm_num
    have h2 : Tendsto (fun x : ℝ ↦ (M₁ : ℝ) ^ (2 - 4 / x)) (𝓝[>] 2) (𝓝 ((M₁ : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hM₁_pos.ne').tendsto.comp h1
    simpa [Real.rpow_zero] using h2.const_mul k
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 2, k * (M₁ : ℝ) ^ (2 - 4 / x) < 1 :=
    hlim.eventually (Iio_mem_nhds hk.lt_one)
  have hIoo : Set.Ioo (2 : ℝ) 4 ∈ 𝓝[>] (2 : ℝ) :=
    Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 4)
  obtain ⟨x, hx_lt, hx2, hx4⟩ := (hev.and hIoo).exists
  let p : ℝ≥0 := ⟨x, by linarith⟩
  have hp2 : (2 : ℝ≥0) < p := by exact_mod_cast hx2
  have hp4 : p < (4 : ℝ≥0) := by exact_mod_cast hx4
  refine ⟨p, hp2, hp4, ?_⟩
  have hb_p := @hbound p ⟨one_le_coe_of_two_lt hp2⟩ hp2 hp4
  exact (mul_le_mul_of_nonneg_left hb_p hk.nonneg).trans_lt hx_lt

/-! ### Step 2: Multiplication operator and Neumann series fixed point -/

/-- Auxiliary `L^p` membership for pointwise multiplication by an a.e. bounded function. -/
theorem memLp_mulBeltrami {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0∞}
    (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) (g : Lp ℂ p volume) :
    MemLp (fun z ↦ μ z * g z) p volume := by
  refine ((Lp.memLp g).norm.const_smul k).of_le (hμm.mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [hμk] with z hzk
  rw [norm_mul, Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hk (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right hzk (norm_nonneg _)

/-- Bounded multiplication operator `g ↦ μ * g` on `Lp ℂ p volume` for a.e. bounded `μ`. -/
noncomputable def mulBeltramiCLM {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) :
    Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mulBeltrami hk hμm hμk g).toLp (fun z ↦ μ z * g z)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mulBeltrami hk hμm hμk (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mulBeltrami hk hμm hμk g₁).toLp _)
            ((memLp_mulBeltrami hk hμm hμk g₂).toLp _),
          (memLp_mulBeltrami hk hμm hμk g₁).coeFn_toLp,
          (memLp_mulBeltrami hk hμm hμk g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂] with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mulBeltrami hk hμm hμk (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulBeltrami hk hμm hμk g).toLp _),
          (memLp_mulBeltrami hk hμm hμk g).coeFn_toLp, Lp.coeFn_smul c g] with z h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    k fun g ↦ by
      have hle : eLpNorm (fun z ↦ μ z * g z) p volume ≤
          ENNReal.ofReal k * eLpNorm g p volume := by
        calc eLpNorm (fun z ↦ μ z * g z) p volume
            ≤ eLpNorm (k • (fun z ↦ ‖g z‖)) p volume := by
              refine eLpNorm_mono_ae (memLp_mulBeltrami hk hμm hμk g).aestronglyMeasurable ?_
              filter_upwards [hμk] with z hzk
              rw [norm_mul, Pi.smul_apply, smul_eq_mul,
                Real.norm_of_nonneg (mul_nonneg hk (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_right hzk (norm_nonneg _)
          _ = ENNReal.ofReal k * eLpNorm g p volume := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hk,
                eLpNorm_norm (f := g) (Lp.aestronglyMeasurable g)]
      change ‖(memLp_mulBeltrami hk hμm hμk g).toLp (fun z ↦ μ z * g z)‖ ≤ k * ‖g‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_mulBeltrami hk hμm hμk g).coeFn_toLp]
      have hfin : ENNReal.ofReal k * eLpNorm g p volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_ne_top
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk] using
        ENNReal.toReal_mono hfin hle

theorem coeFn_mulBeltramiCLM {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) (g : Lp ℂ p volume) :
    (mulBeltramiCLM (p := p) hk hμm hμk g : ℂ → ℂ) =ᵐ[volume] fun z ↦ μ z * g z :=
  (memLp_mulBeltrami hk hμm hμk g).coeFn_toLp

theorem norm_mulBeltramiCLM_le {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) :
    ‖mulBeltramiCLM (p := p) hk hμm hμk‖ ≤ k :=
  LinearMap.mkContinuous_norm_le _ hk _

/-- Compactly supported a.e. bounded measurable functions lie in `L^p(ℂ)`. -/
theorem memLp_of_hasCompactSupport_ae_bound {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0∞}
    (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) :
    MemLp μ p volume := by
  have htop : MemLp μ ⊤ volume := memLp_top_of_bound hμm k hμk
  rcases eq_or_ne p ⊤ with rfl | hptop
  · exact htop
  obtain ⟨R, hR⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R := (subset_tsupport μ).trans hR
  have hind : (closedBall (0 : ℂ) R).indicator μ = μ := indicator_eq_self.mpr hsupp
  rw [← hind, memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  exact (htop.restrict _).mono_exponent le_top

/-- Uniform `L^p` bound for an a.e. `k`-bounded function supported in `closedBall 0 R`. -/
theorem eLpNorm_le_of_support_subset_closedBall {p : ℝ≥0} {k R : ℝ} {μ : ℂ → ℂ}
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) :
    eLpNorm μ (p : ℝ≥0∞) volume ≤
      ENNReal.ofReal k * (volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ≥0) < p := lt_trans (by norm_num) hp2
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hind : (closedBall (0 : ℂ) R).indicator μ = μ := indicator_eq_self.mpr hsupp
  rw [← hind, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet]
  calc eLpNorm μ (p : ℝ≥0∞) (volume.restrict (closedBall (0 : ℂ) R))
      ≤ eLpNorm (fun _ : ℂ ↦ (k : ℝ)) (p : ℝ≥0∞) (volume.restrict (closedBall (0 : ℂ) R)) := by
        refine eLpNorm_mono_ae hμm.restrict ?_
        rw [ae_restrict_iff' measurableSet_closedBall]
        filter_upwards [hμk] with z hzk _
        simpa [Real.norm_of_nonneg hk] using hzk
    _ = ENNReal.ofReal k * (volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ)) := by
        rw [eLpNorm_const' k hp0 ENNReal.coe_ne_top, Real.eNorm_eq_ofReal hk,
          Measure.restrict_apply_univ, ENNReal.coe_toReal]

/-- **Invertibility / stability estimate** for `I - M_μ B_p` on `L^p(ℂ)` when `k * ‖B_p‖ < 1`. -/
theorem norm_le_of_sub_mulBeltrami_beurling {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k)
    (hμm : AEStronglyMeasurable μ volume) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1)
    (u : Lp ℂ (p : ℝ≥0∞) volume) :
    ‖u‖ ≤ (1 - k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖)⁻¹ *
      ‖u - mulBeltramiCLM hk hμm hμk
        (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2)
          ENNReal.coe_ne_top u)‖ := by
  set B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
  set M := mulBeltramiCLM (p := (p : ℝ≥0∞)) hk hμm hμk
  have hMle : ‖M‖ ≤ k := norm_mulBeltramiCLM_le hk hμm hμk
  have h1 : ‖u‖ ≤ ‖u - M (B u)‖ + k * ‖B‖ * ‖u‖ := by
    have hMB : ‖M (B u)‖ ≤ k * ‖B‖ * ‖u‖ := by
      calc ‖M (B u)‖ ≤ ‖M‖ * ‖B u‖ := M.le_opNorm (B u)
        _ ≤ k * (‖B‖ * ‖u‖) :=
            mul_le_mul hMle (B.le_opNorm u) (norm_nonneg _) hk
        _ = k * ‖B‖ * ‖u‖ := by ring
    calc ‖u‖ = ‖(u - M (B u)) + M (B u)‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - M (B u)‖ + ‖M (B u)‖ := norm_add_le _ _
      _ ≤ ‖u - M (B u)‖ + k * ‖B‖ * ‖u‖ := by linarith
  have hpos : 0 < 1 - k * ‖B‖ := by linarith
  rw [inv_mul_eq_div, le_div_iff₀' hpos]
  linarith

/-- The contraction map `g ↦ μ + M_μ (B_p g)` on `Lp ℂ p volume`. -/
noncomputable def beltramiStep {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) :
    Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) → Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
  fun g ↦ (memLp_of_hasCompactSupport_ae_bound hμm hμc hμk).toLp μ +
    mulBeltramiCLM hk hμm hμk
      (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top g)

/-- When `k * ‖B_p‖ < 1`, `beltramiStep` is a strict contraction on `Lp ℂ p volume`. -/
theorem contractingWith_beltramiStep {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ContractingWith
      ⟨k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
        (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖,
        mul_nonneg hk (norm_nonneg _)⟩
      (beltramiStep hp2 hk hμm hμc hμk) := by
  refine ⟨by exact_mod_cast hcontr, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  simp only [beltramiStep, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
  let B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
  let M := mulBeltramiCLM (p := (p : ℝ≥0∞)) hk hμm hμk
  calc ‖M (B (g₁ - g₂))‖
      ≤ ‖M‖ * ‖B (g₁ - g₂)‖ := M.le_opNorm _
    _ ≤ k * (‖B‖ * ‖g₁ - g₂‖) :=
        mul_le_mul (norm_mulBeltramiCLM_le hk hμm hμk) (B.le_opNorm _) (norm_nonneg _) hk
    _ = (k * ‖B‖) * ‖g₁ - g₂‖ := by ring

/-- Unique `L^p` solution of the Beltrami integral equation `h = μ + μ B_p h`. -/
noncomputable def beltramiSourceLp {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
  (contractingWith_beltramiStep hp2 hk hμm hμc hμk hcontr).fixedPoint _

theorem beltramiSourceLp_eq {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    beltramiSourceLp hp2 hk hμm hμc hμk hcontr =
      (memLp_of_hasCompactSupport_ae_bound hμm hμc hμk).toLp μ +
        mulBeltramiCLM hk hμm hμk
          (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
            (beltramiSourceLp hp2 hk hμm hμc hμk hcontr)) :=
  ((contractingWith_beltramiStep hp2 hk hμm hμc hμk hcontr).fixedPoint_isFixedPt).symm

theorem norm_beltramiSourceLp_le {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ‖beltramiSourceLp hp2 hk hμm hμc hμk hcontr‖ ≤
      (1 - k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
        (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖)⁻¹ *
        ‖(memLp_of_hasCompactSupport_ae_bound (p := (p : ℝ≥0∞)) hμm hμc hμk).toLp μ‖ := by
  have h := norm_le_of_sub_mulBeltrami_beurling hp2 hk hμm hμk hcontr
    (beltramiSourceLp hp2 hk hμm hμc hμk hcontr)
  have heq : beltramiSourceLp hp2 hk hμm hμc hμk hcontr -
      mulBeltramiCLM hk hμm hμk
        (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
          (beltramiSourceLp hp2 hk hμm hμc hμk hcontr)) =
      (memLp_of_hasCompactSupport_ae_bound (p := (p : ℝ≥0∞)) hμm hμc hμk).toLp μ := by
    rw [sub_eq_iff_eq_add]
    exact beltramiSourceLp_eq hp2 hk hμm hμc hμk hcontr
  simpa only [heq] using h

/-- Canonical pointwise representative `h(z) = μ(z) * (1 + (B_p h_Lp)(z))` of `beltramiSourceLp`,
inheriting `support h ⊆ support μ` and `tsupport h ⊆ tsupport μ` automatically. -/
noncomputable def beltramiSource {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) (z : ℂ) : ℂ :=
  μ z * (1 + (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2)
    ENNReal.coe_ne_top (beltramiSourceLp hp2 hk hμm hμc hμk hcontr) : ℂ → ℂ) z)

theorem support_beltramiSource_subset {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    Function.support (beltramiSource hp2 hk hμm hμc hμk hcontr) ⊆ Function.support μ := by
  intro z hz
  simp only [Function.mem_support, beltramiSource, ne_eq, mul_eq_zero, not_or] at hz ⊢
  exact hz.1

theorem tsupport_beltramiSource_subset {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    tsupport (beltramiSource hp2 hk hμm hμc hμk hcontr) ⊆ tsupport μ :=
  closure_mono (support_beltramiSource_subset hp2 hk hμm hμc hμk hcontr)

theorem hasCompactSupport_beltramiSource {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    HasCompactSupport (beltramiSource hp2 hk hμm hμc hμk hcontr) :=
  hμc.mono' ((support_beltramiSource_subset hp2 hk hμm hμc hμk hcontr).trans (subset_tsupport μ))

theorem beltramiSource_ae_eq_lp {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    beltramiSource hp2 hk hμm hμc hμk hcontr =ᵐ[volume]
      (beltramiSourceLp hp2 hk hμm hμc hμk hcontr : ℂ → ℂ) := by
  let hLp := beltramiSourceLp hp2 hk hμm hμc hμk hcontr
  let B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
  let M := mulBeltramiCLM (p := (p : ℝ≥0∞)) hk hμm hμk
  have hμ_mem : MemLp μ (p : ℝ≥0∞) volume :=
    memLp_of_hasCompactSupport_ae_bound hμm hμc hμk
  let μLp := hμ_mem.toLp μ
  have heq : hLp = μLp + M (B hLp) := beltramiSourceLp_eq hp2 hk hμm hμc hμk hcontr
  have hcoe : (hLp : ℂ → ℂ) =ᵐ[volume] (μLp : ℂ → ℂ) + (M (B hLp) : ℂ → ℂ) := by
    conv_lhs => rw [heq]
    exact Lp.coeFn_add μLp (M (B hLp))
  filter_upwards [hcoe, hμ_mem.coeFn_toLp, coeFn_mulBeltramiCLM hk hμm hμk (B hLp)] with z h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, beltramiSource, mul_add, mul_one]

theorem memLp_beltramiSource {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    MemLp (beltramiSource hp2 hk hμm hμc hμk hcontr) (p : ℝ≥0∞) volume :=
  (Lp.memLp _).ae_eq (beltramiSource_ae_eq_lp hp2 hk hμm hμc hμk hcontr).symm

theorem toLp_beltramiSource {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr).toLp
        (beltramiSource hp2 hk hμm hμc hμk hcontr) =
      beltramiSourceLp hp2 hk hμm hμc hμk hcontr := by
  apply Lp.ext
  exact (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr).coeFn_toLp.trans
    (beltramiSource_ae_eq_lp hp2 hk hμm hμc hμk hcontr)

/-- Uniform `L^p` bound on `beltramiSource` depending only on `(p, k, R)`. -/
theorem eLpNorm_beltramiSource_le_of_support_subset {k R : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hsupp : Function.support μ ⊆ closedBall (0 : ℂ) R)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    eLpNorm (beltramiSource hp2 hk hμm hμc hμk hcontr) (p : ℝ≥0∞) volume ≤
      ENNReal.ofReal ((1 - k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
        (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖)⁻¹ * k) *
        (volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ)) := by
  let B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
  let hLp := beltramiSourceLp hp2 hk hμm hμc hμk hcontr
  have hμ_mem : MemLp μ (p : ℝ≥0∞) volume :=
    memLp_of_hasCompactSupport_ae_bound hμm hμc hμk
  let μLp := hμ_mem.toLp μ
  have h1 : eLpNorm (beltramiSource hp2 hk hμm hμc hμk hcontr) (p : ℝ≥0∞) volume =
      ENNReal.ofReal ‖hLp‖ := by
    rw [eLpNorm_congr_ae (beltramiSource_ae_eq_lp hp2 hk hμm hμc hμk hcontr),
      ← Lp.eNorm_def, ofReal_norm]
  have h2 : ENNReal.ofReal ‖μLp‖ = eLpNorm μ (p : ℝ≥0∞) volume := by
    rw [ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hμ_mem.coeFn_toLp]
  have hpos : 0 ≤ (1 - k * ‖B‖)⁻¹ := inv_nonneg.mpr (by linarith)
  calc eLpNorm (beltramiSource hp2 hk hμm hμc hμk hcontr) (p : ℝ≥0∞) volume
      = ENNReal.ofReal ‖hLp‖ := h1
    _ ≤ ENNReal.ofReal ((1 - k * ‖B‖)⁻¹ * ‖μLp‖) :=
        ENNReal.ofReal_le_ofReal (norm_beltramiSourceLp_le hp2 hk hμm hμc hμk hcontr)
    _ = ENNReal.ofReal (1 - k * ‖B‖)⁻¹ * eLpNorm μ (p : ℝ≥0∞) volume := by
        rw [ENNReal.ofReal_mul hpos, h2]
    _ ≤ ENNReal.ofReal (1 - k * ‖B‖)⁻¹ *
          (ENNReal.ofReal k * (volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ))) :=
        mul_le_mul_right (eLpNorm_le_of_support_subset_closedBall hp2 hk hμm hsupp hμk) _
    _ = ENNReal.ofReal ((1 - k * ‖B‖)⁻¹ * k) *
          (volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hpos]

/-! ### Step 3: Principal Beltrami map and its regularity properties -/

/-- Additivity of `IsACLOn`. -/
theorem IsACLOn.add {Ω : Set ℂ} {f g : ℂ → ℂ} (hf : IsACLOn Ω f) (hg : IsACLOn Ω g) :
    IsACLOn Ω (fun z ↦ f z + g z) := by
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  obtain ⟨hfx, hfy⟩ := hf a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  obtain ⟨hgx, hgy⟩ := hg a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  exact ⟨by filter_upwards [hfx, hgx] with y h1 h2 using h1.add h2,
    by filter_upwards [hfy, hgy] with x h1 h2 using h1.add h2⟩

/-- The principal Beltrami map `f(w) = w + T(h)(w)` associated to a compactly supported measurable
Beltrami coefficient `μ` with `‖μ‖_∞ ≤ k` and `k * ‖B_p‖ < 1`. -/
noncomputable def principalBeltramiMap {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) (w : ℂ) : ℂ :=
  w + TauCeti.cauchyTransform (beltramiSource hp2 hk hμm hμc hμk hcontr) w

@[simp]
lemma principalBeltramiMap_sub_id {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) (w : ℂ) :
    principalBeltramiMap hp2 hk hμm hμc hμk hcontr w - w =
      TauCeti.cauchyTransform (beltramiSource hp2 hk hμm hμc hμk hcontr) w := by
  simp [principalBeltramiMap]

theorem continuous_principalBeltramiMap {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    Continuous (principalBeltramiMap hp2 hk hμm hμc hμk hcontr) := by
  obtain ⟨R, hR⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hsupp : Function.support (beltramiSource hp2 hk hμm hμc hμk hcontr) ⊆ closedBall 0 R :=
    (support_beltramiSource_subset hp2 hk hμm hμc hμk hcontr).trans
      ((subset_tsupport μ).trans hR)
  exact continuous_id.add
    (continuous_cauchyTransform_of_memLp hp2
      (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr) hsupp)

theorem tendsto_principalBeltramiMap_sub_id_cocompact {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    Tendsto (fun w ↦ principalBeltramiMap hp2 hk hμm hμc hμk hcontr w - w)
      (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hsupp : Function.support (beltramiSource hp2 hk hμm hμc hμk hcontr) ⊆ closedBall 0 R :=
    (support_beltramiSource_subset hp2 hk hμm hμc hμk hcontr).trans
      ((subset_tsupport μ).trans hR)
  have hint := integrable_of_memLp_support_closedBall hp2
    (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr) hsupp
  have hcb := (hasCompactSupport_beltramiSource hp2 hk hμm hμc hμk hcontr)
    |>.tendsto_cauchyTransform_cobounded hint
  rw [Metric.cobounded_eq_cocompact] at hcb
  simpa only [principalBeltramiMap_sub_id] using hcb

theorem isProperMap_principalBeltramiMap {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    IsProperMap (principalBeltramiMap hp2 hk hμm hμc hμk hcontr) := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨continuous_principalBeltramiMap hp2 hk hμm hμc hμk hcontr, ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have hdec := tendsto_principalBeltramiMap_sub_id_cocompact hp2 hk hμm hμc hμk hcontr
  rw [← Metric.cobounded_eq_cocompact] at hdec
  have hbdd : ∀ᶠ w : ℂ in Bornology.cobounded ℂ,
      ‖principalBeltramiMap hp2 hk hμm hμc hμk hcontr w - w‖ < 1 :=
    hdec.norm.eventually (Iio_mem_nhds (by simpa only [norm_zero] using one_pos))
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [hbdd,
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (M + 1))] with w hw1 hw2
  have htri := norm_sub_norm_le w (principalBeltramiMap hp2 hk hμm hμc hμk hcontr w)
  rw [norm_sub_rev] at htri
  linarith

theorem isACLOn_principalBeltramiMap {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    IsACLOn Set.univ (principalBeltramiMap hp2 hk hμm hμc hμk hcontr) := by
  obtain ⟨R, hR⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hsupp : Function.support (beltramiSource hp2 hk hμm hμc hμk hcontr) ⊆ closedBall 0 R :=
    (support_beltramiSource_subset hp2 hk hμm hμc hμk hcontr).trans
      ((subset_tsupport μ).trans hR)
  have hid : IsACLOn Set.univ (fun w : ℂ ↦ w) :=
    isACLOn_of_contDiffOn (contDiff_id (𝕜 := ℝ)).contDiffOn
  exact hid.add (isACLOn_cauchyTransform_of_memLp hp2
    (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr) hsupp)

theorem ae_hasFDerivAt_principalBeltramiMap {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∀ᵐ z : ℂ ∂volume, HasFDerivAt (principalBeltramiMap hp2 hk hμm hμc hμk hcontr)
      (ContinuousLinearMap.id ℝ ℂ +
        cauchyDeriv hp2 (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr) z) z := by
  obtain ⟨R, hR⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hsupp : Function.support (beltramiSource hp2 hk hμm hμc hμk hcontr) ⊆ closedBall 0 R :=
    (support_beltramiSource_subset hp2 hk hμm hμc hμk hcontr).trans
      ((subset_tsupport μ).trans hR)
  filter_upwards [ae_hasFDerivAt_cauchyTransform_of_memLp hp2
    (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr) hsupp] with z hz
  exact (hasFDerivAt_id z).add hz

theorem ae_differentiableAt_principalBeltramiMap {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (principalBeltramiMap hp2 hk hμm hμc hμk hcontr) z := by
  filter_upwards [ae_hasFDerivAt_principalBeltramiMap hp2 hk hμm hμc hμk hcontr] with z hz
  exact hz.differentiableAt

theorem ae_planarWirtingerDeriv_principalBeltramiMap {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∀ᵐ z : ℂ ∂volume, planarWirtingerDeriv (principalBeltramiMap hp2 hk hμm hμc hμk hcontr) z =
      1 + (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
        (beltramiSourceLp hp2 hk hμm hμc hμk hcontr) : ℂ → ℂ) z := by
  have hB : (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
        ((memLp_beltramiSource hp2 hk hμm hμc hμk hcontr).toLp
          (beltramiSource hp2 hk hμm hμc hμk hcontr)) : ℂ → ℂ) =
      (TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
        (beltramiSourceLp hp2 hk hμm hμc hμk hcontr) : ℂ → ℂ) := by
    rw [toLp_beltramiSource]
  filter_upwards [ae_hasFDerivAt_principalBeltramiMap hp2 hk hμm hμc hμk hcontr] with z hz
  rw [planarWirtingerDeriv_eq_fderiv, hz.fderiv]
  simp only [add_apply, ContinuousLinearMap.id_apply, cauchyDeriv_apply,
    hB, map_one, mul_one, Complex.conj_I]
  ring_nf
  simp only [I_sq]
  ring

theorem ae_planarWirtingerDerivBar_principalBeltramiMap {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∀ᵐ z : ℂ ∂volume,
      planarWirtingerDerivBar (principalBeltramiMap hp2 hk hμm hμc hμk hcontr) z =
        beltramiSource hp2 hk hμm hμc hμk hcontr z := by
  filter_upwards [ae_hasFDerivAt_principalBeltramiMap hp2 hk hμm hμc hμk hcontr] with z hz
  rw [planarWirtingerDerivBar_eq_fderiv, hz.fderiv]
  simp only [add_apply, ContinuousLinearMap.id_apply, cauchyDeriv_apply,
    map_one, mul_one, Complex.conj_I]
  ring_nf
  simp only [I_sq]
  ring

theorem ae_beltrami_principalBeltramiMap {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∀ᵐ z : ℂ ∂volume,
      planarWirtingerDerivBar (principalBeltramiMap hp2 hk hμm hμc hμk hcontr) z =
        μ z * planarWirtingerDeriv (principalBeltramiMap hp2 hk hμm hμc hμk hcontr) z := by
  filter_upwards [ae_planarWirtingerDeriv_principalBeltramiMap hp2 hk hμm hμc hμk hcontr,
    ae_planarWirtingerDerivBar_principalBeltramiMap hp2 hk hμm hμc hμk hcontr] with z hz hzb
  rw [hzb, hz, beltramiSource]

theorem memLp_fderiv_principalBeltramiMap_sub_id {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    MemLp (fderiv ℝ (fun z ↦ principalBeltramiMap hp2 hk hμm hμc hμk hcontr z - z))
      (p : ℝ≥0∞) volume := by
  obtain ⟨R, hR⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hsupp : Function.support (beltramiSource hp2 hk hμm hμc hμk hcontr) ⊆ closedBall 0 R :=
    (support_beltramiSource_subset hp2 hk hμm hμc hμk hcontr).trans
      ((subset_tsupport μ).trans hR)
  have hae : fderiv ℝ (fun z ↦ principalBeltramiMap hp2 hk hμm hμc hμk hcontr z - z) =ᵐ[volume]
      cauchyDeriv hp2 (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr) := by
    have hfun : (fun z ↦ principalBeltramiMap hp2 hk hμm hμc hμk hcontr z - z) =
        TauCeti.cauchyTransform (beltramiSource hp2 hk hμm hμc hμk hcontr) := by
      ext z; exact principalBeltramiMap_sub_id hp2 hk hμm hμc hμk hcontr z
    rw [hfun]
    filter_upwards [ae_hasFDerivAt_cauchyTransform_of_memLp hp2
      (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr) hsupp] with z hz
    exact hz.fderiv
  exact (memLp_cauchyDeriv hp2 (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr)).ae_eq hae.symm

theorem eLpNorm_fderiv_principalBeltramiMap_sub_id_eq {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    eLpNorm (fderiv ℝ (fun z ↦ principalBeltramiMap hp2 hk hμm hμc hμk hcontr z - z))
        (p : ℝ≥0∞) volume =
      eLpNorm (cauchyDeriv hp2 (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr))
        (p : ℝ≥0∞) volume := by
  obtain ⟨R, hR⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hsupp : Function.support (beltramiSource hp2 hk hμm hμc hμk hcontr) ⊆ closedBall 0 R :=
    (support_beltramiSource_subset hp2 hk hμm hμc hμk hcontr).trans
      ((subset_tsupport μ).trans hR)
  have hfun : (fun z ↦ principalBeltramiMap hp2 hk hμm hμc hμk hcontr z - z) =
      TauCeti.cauchyTransform (beltramiSource hp2 hk hμm hμc hμk hcontr) := by
    ext z; exact principalBeltramiMap_sub_id hp2 hk hμm hμc hμk hcontr z
  rw [hfun]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_hasFDerivAt_cauchyTransform_of_memLp hp2
    (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr) hsupp] with z hz
  exact hz.fderiv

theorem locallyIntegrableOn_norm_fderiv_sq_principalBeltramiMap {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    LocallyIntegrableOn
      (fun z ↦ ‖fderiv ℝ (principalBeltramiMap hp2 hk hμm hμc hμk hcontr) z‖ ^ 2)
      Set.univ volume := by
  rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hmem_p : MemLp (cauchyDeriv hp2 (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr))
      (p : ℝ≥0∞) (volume.restrict K) :=
    (memLp_cauchyDeriv hp2 (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr)).restrict K
  have hmem2 : MemLp (fun z ↦ ContinuousLinearMap.id ℝ ℂ +
      cauchyDeriv hp2 (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr) z)
      2 (volume.restrict K) :=
    (memLp_const _).add (hmem_p.mono_exponent (by exact_mod_cast hp2.le))
  have hae : fderiv ℝ (principalBeltramiMap hp2 hk hμm hμc hμk hcontr) =ᵐ[volume.restrict K]
      fun z ↦ ContinuousLinearMap.id ℝ ℂ +
        cauchyDeriv hp2 (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr) z := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_hasFDerivAt_principalBeltramiMap hp2 hk hμm hμc hμk hcontr] with z hz
    exact hz.fderiv
  exact (hmem2.ae_eq hae.symm).norm.integrable_sq

theorem differentiableOn_principalBeltramiMap_compl_tsupport {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    DifferentiableOn ℂ (principalBeltramiMap hp2 hk hμm hμc hμk hcontr) (tsupport μ)ᶜ := by
  obtain ⟨R, hR⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hsupp : Function.support (beltramiSource hp2 hk hμm hμc hμk hcontr) ⊆ closedBall 0 R :=
    (support_beltramiSource_subset hp2 hk hμm hμc hμk hcontr).trans
      ((subset_tsupport μ).trans hR)
  have hhol := (differentiableOn_cauchyTransform_compl_tsupport hp2
    (memLp_beltramiSource hp2 hk hμm hμc hμk hcontr) hsupp).mono
    (compl_subset_compl.mpr (tsupport_beltramiSource_subset hp2 hk hμm hμc hμk hcontr))
  exact differentiableOn_id.add hhol

/-- **Uniform a priori bounds for principal Beltrami solutions** with `support μ ⊆ closedBall 0 R`
and `‖μ‖_∞ ≤ k` (`k * ‖B_p‖ < 1`): sup-norm displacement, global `(1 - 2/p)`-Hölder modulus, and
global `L^p` gradient norm are controlled by constants depending ONLY on `(p, k, R)`. -/
theorem exists_uniform_bounds_principalBeltramiMap (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) (k R : ℝ) (hk : 0 ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ (C₀ C_H C_D : ℝ), 0 ≤ C₀ ∧ 0 ≤ C_H ∧ 0 ≤ C_D ∧
      ∀ {μ : ℂ → ℂ} (hμm : AEStronglyMeasurable μ volume) (hμc : HasCompactSupport μ),
        Function.support μ ⊆ closedBall (0 : ℂ) R →
        ∀ (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k),
        let f := principalBeltramiMap hp2 hk hμm hμc hμk hcontr
        (∀ w : ℂ, ‖f w - w‖ ≤ C₀) ∧
        (∀ x y : ℂ, ‖f x - f y‖ ≤ ‖x - y‖ + C_H * ‖x - y‖ ^ (1 - 2 / (p : ℝ))) ∧
        (eLpNorm (fderiv ℝ (fun z ↦ f z - z)) (p : ℝ≥0∞) volume).toReal ≤ C_D := by
  let B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
  obtain ⟨C_T, hC_T_nonneg, hC_T⟩ := exists_global_cauchyTransform_bound p hp2 R
  have h1mk : 0 ≤ (1 - k * ‖B‖)⁻¹ := inv_nonneg.mpr (by linarith)
  have hM_fin : (volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
  let M_h : ℝ := ((1 - k * ‖B‖)⁻¹ * k) *
    ((volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ))).toReal
  have hM_h_nonneg : 0 ≤ M_h := by positivity
  let C₀ : ℝ := C_T * M_h
  let C_D : ℝ := (‖B‖ + 1) * M_h
  have hfinrank : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  let volBall1 : ℝ := volume.real (ball (0 : ℂ) 1)
  have hvol_pos : 0 < volBall1 :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  let C_mor : ℝ := 2 ^ (2 + 1) / (2 * volBall1) *
    (2 * volBall1 * ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ (1 - 1 / (p : ℝ)) *
    (2 : ℝ) ^ (1 - 2 / (p : ℝ))
  have hC_mor_nonneg : 0 ≤ C_mor := by
    have hsub1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hsub2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    dsimp [C_mor]
    positivity
  let C_H : ℝ := C_mor * C_D
  refine ⟨C₀, C_H, C_D, by positivity, by positivity, by positivity,
    fun {μ} hμm hμc hsupp hμk ↦ ?_⟩
  let h := beltramiSource hp2 hk hμm hμc hμk hcontr
  have hh := memLp_beltramiSource hp2 hk hμm hμc hμk hcontr
  have hh_supp : Function.support h ⊆ closedBall (0 : ℂ) R :=
    (support_beltramiSource_subset hp2 hk hμm hμc hμk hcontr).trans hsupp
  have heLp_h_le : eLpNorm h (p : ℝ≥0∞) volume ≤
      ENNReal.ofReal ((1 - k * ‖B‖)⁻¹ * k) * (volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ)) :=
    eLpNorm_beltramiSource_le_of_support_subset hp2 hk hμm hμc hsupp hμk hcontr
  have hh_real : (eLpNorm h (p : ℝ≥0∞) volume).toReal ≤ M_h := by
    have hfin : ENNReal.ofReal ((1 - k * ‖B‖)⁻¹ * k) *
        (volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_fin
    have hle := ENNReal.toReal_mono hfin heLp_h_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
  have hD_eLp : eLpNorm (cauchyDeriv hp2 hh) (p : ℝ≥0∞) volume ≤ ENNReal.ofReal C_D := by
    calc eLpNorm (cauchyDeriv hp2 hh) (p : ℝ≥0∞) volume
        ≤ (ENNReal.ofReal ‖B‖ + 1) * eLpNorm h (p : ℝ≥0∞) volume := eLpNorm_cauchyDeriv_le hp2 hh
      _ ≤ (ENNReal.ofReal ‖B‖ + 1) *
            (ENNReal.ofReal ((1 - k * ‖B‖)⁻¹ * k) *
              (volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ))) :=
          mul_le_mul_right heLp_h_le _
      _ = ENNReal.ofReal C_D := by
          have h1 : ENNReal.ofReal ‖B‖ + 1 = ENNReal.ofReal (‖B‖ + 1) := by
            rw [ENNReal.ofReal_add (norm_nonneg _) zero_le_one, ENNReal.ofReal_one]
          have h2 : (volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ)) =
              ENNReal.ofReal (((volume (closedBall (0 : ℂ) R)) ^ (1 / (p : ℝ))).toReal) :=
            (ENNReal.ofReal_toReal hM_fin).symm
          rw [h1, h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hD_real : (eLpNorm (cauchyDeriv hp2 hh) (p : ℝ≥0∞) volume).toReal ≤ C_D := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ C_D)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hD_eLp
  refine ⟨?_, ?_, ?_⟩
  · intro w
    rw [principalBeltramiMap_sub_id]
    exact (hC_T h hh hh_supp w).trans (mul_le_mul_of_nonneg_left hh_real hC_T_nonneg)
  · intro x y
    have hdiff : principalBeltramiMap hp2 hk hμm hμc hμk hcontr x -
        principalBeltramiMap hp2 hk hμm hμc hμk hcontr y =
        (x - y) + (TauCeti.cauchyTransform h x - TauCeti.cauchyTransform h y) := by
      simp only [principalBeltramiMap]; ring
    rw [hdiff]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    have hm := enorm_sub_cauchyTransform_le hp2 hh hh_supp x y
    simp only [hfinrank, Nat.cast_ofNat] at hm
    have hm_le : ‖TauCeti.cauchyTransform h x - TauCeti.cauchyTransform h y‖ₑ ≤
        ENNReal.ofReal (C_H * ‖x - y‖ ^ (1 - 2 / (p : ℝ))) := by
      have hpow_mul : (2 * ‖x - y‖) ^ (1 - 2 / (p : ℝ)) =
          (2 : ℝ) ^ (1 - 2 / (p : ℝ)) * ‖x - y‖ ^ (1 - 2 / (p : ℝ)) :=
        Real.mul_rpow zero_le_two (norm_nonneg _)
      calc ‖TauCeti.cauchyTransform h x - TauCeti.cauchyTransform h y‖ₑ
          ≤ ENNReal.ofReal (C_mor * ‖x - y‖ ^ (1 - 2 / (p : ℝ))) *
              ENNReal.ofReal C_D := by
            have heq_fac : 2 ^ (2 + 1) / (2 * volBall1) *
                (2 * volBall1 * ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ (1 - 1 / (p : ℝ)) *
                (2 * ‖x - y‖) ^ (1 - 2 / (p : ℝ)) =
                C_mor * ‖x - y‖ ^ (1 - 2 / (p : ℝ)) := by
              rw [hpow_mul]; dsimp [C_mor]; ring
            simpa only [volBall1, heq_fac] using hm.trans (mul_le_mul_right hD_eLp _)
        _ = ENNReal.ofReal (C_H * ‖x - y‖ ^ (1 - 2 / (p : ℝ))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [C_H]; ring
    rw [← ofReal_norm] at hm_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm_le
  · rw [eLpNorm_fderiv_principalBeltramiMap_sub_id_eq]
    exact hD_real

end Complex
