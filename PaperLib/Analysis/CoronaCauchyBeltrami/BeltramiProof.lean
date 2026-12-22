/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiUniqueness
import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyRegularity
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPrincipal
import PaperLib.Analysis.CoronaCauchyBeltrami.SmoothRegularity
import PaperLib.Analysis.CoronaCauchyBeltrami.SmoothBeltrami
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.RieszThorin
import TauCeti.Topology.Instances.ENNReal

/-!
# Proof of the Compactly Supported Ahlfors–Bers–Bojarski Measurable Riemann Mapping Theorem

This file completes the pure-proof under standard Lean axioms of the Ahlfors–Bers–Bojarski
measurable Riemann mapping
theorem for compactly supported measurable Beltrami coefficients `μ : ℂ → ℂ` with `‖μ‖_∞ ≤ k < 1`:

1. **Riesz–Thorin `L^p` contractivity near `p = 2`**: interpolating between `‖B₂‖ ≤ 1` on `L²(ℂ)`
   and the Mihlin–Hörmander bound `‖B₄‖ ≤ C₄` on `L⁴(ℂ)` produces `p > 2` with `k * ‖B_p‖ < 1`.
2. **Smooth compactly supported mollification**: convolving the pointwise-truncated coefficient `μ'`
   with shrinking normalized smooth bumps yields smooth compactly supported coefficients `μ_n`
   satisfying `‖μ_n z‖ ≤ k` everywhere, `μ_n → μ` in `L^p(ℂ)`, and `μ_n → μ` almost everywhere.
3. **Uniform homeomorphic passage to the limit**: solving the Neumann equations gives
   `h_n → h` in `L^p(ℂ)`, hence `f_n → f` uniformly on `ℂ`; combined with the uniform inverse
   Hölder bounds from `SmoothBeltrami`, the smooth inverses `g_n = e_n.symm` form a uniformly
   Cauchy sequence on `ℂ`, yielding a global homeomorphism `ρ : ℂ ≃ₜ ℂ` with `(ρ : ℂ → ℂ) = f`.
4. **Lusin `(N)` property for the inverse `g = ρ.symm`**: Besicovitch covering, Morrey's
   oscillation estimate on balls, Fatou's lemma (`liminf` superadditivity on finite sums), and
   Hölder's inequality yield `volume (g '' S) = 0` whenever `volume S = 0`.
5. **Almost-everywhere positive Jacobian**: Sard's theorem (`det (fderiv ℝ f z) = 0` has image of
   measure zero) combined with Lusin `(N)` for `g` gives `0 < complexJacobian f z` almost
   everywhere, completing existence; uniqueness follows from `eq_zero_of_compactBeltrami_vanishing`.

## Main results

- `Complex.existsUnique_compactBeltramiSolution_data`: proved under standard Lean axioms,
  existence and uniqueness of the
  hydrodynamically normalized global quasiconformal Beltrami homeomorphism `ρ : ℂ ≃ₜ ℂ`.
-/

namespace Complex

open Metric Filter MeasureTheory Set
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff Convolution

/-! ### Section 1: Riesz–Thorin `L^p` contractivity of the Beurling transform near `p = 2` -/

/-- Extending the `L²` Beurling operator from `L²` simple functions to a `ℂ`-linear map on all
simple functions `SimpleFunc ℂ ℂ →ₗ[ℂ] (ℂ →ₘ[volume] ℂ)`, for Riesz–Thorin interpolation. -/
private theorem exists_linearMap_beurlingL2_eq_toLp :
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
        exact congrArg (fun u : Lp ℂ 2 (volume : Measure ℂ) ↦ (u : ℂ →ₘ[volume] ℂ)) h
      map_smul' := fun c a ↦ by
        have h : TauCeti.beurlingL2 ℂ ((c • a).property.toLp (↑(c • a) : SimpleFunc ℂ ℂ)) =
            c • TauCeti.beurlingL2 ℂ (a.property.toLp a) := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg (TauCeti.beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 (volume : Measure ℂ) ↦ (u : ℂ →ₘ[volume] ℂ)) h }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs ↦ LinearMap.congr_fun hU ⟨s, hs⟩⟩

/-- Riesz–Thorin `L^p` norm bound for the Beurling operator on `2 < p < 4`, interpolating between
`‖B₂‖ ≤ 1` on `L²` and `‖B₄‖ ≤ M₁` on `L⁴`. -/
private theorem norm_beurlingLp_le_rpow_of_lt_four {M₁ : ℝ≥0} (hM₁_one : 1 ≤ M₁)
    (hM₁ : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) 4 volume ≤ M₁ * eLpNorm u 4 volume)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hp4 : p < 4) :
    ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ ≤
      (M₁ : ℝ) ^ (2 - 4 / (p : ℝ)) := by
  have hp2_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hp4_real : (p : ℝ) < 4 := by exact_mod_cast hp4
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hM₁_ne : M₁ ≠ 0 := (zero_lt_one.trans_le hM₁_one).ne'
  set θ : ℝ := 2 - 4 / (p : ℝ)
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp only [θ]
      have : 4 / (p : ℝ) < 2 := (div_lt_iff₀ hp_pos).mpr (by linarith)
      linarith
    · dsimp only [θ]
      have : 1 < 4 / (p : ℝ) := (lt_div_iff₀ hp_pos).mpr (by linarith)
      linarith
  have hinv_real : (p : ℝ)⁻¹ = (1 - θ) * (2 : ℝ)⁻¹ + θ * (4 : ℝ)⁻¹ := by
    dsimp only [θ]
    field_simp [hp_pos.ne']
    ring
  have hinv_enn : ((p : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (4 : ℝ≥0∞)⁻¹ := by
    have hp_eq : ((p : ℝ≥0∞))⁻¹ = ENNReal.ofReal (p : ℝ)⁻¹ := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_inv_of_pos hp_pos]
    have h2_eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
    have h4_eq : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (4 : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num
    rw [hp_eq, h2_eq, h4_eq, ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ.2.le),
      ← ENNReal.ofReal_mul hθ.1.le,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ.2.le) (by norm_num))
        (mul_nonneg hθ.1.le (by norm_num)),
      ← hinv_real]
  obtain ⟨U, hU⟩ := exists_linearMap_beurlingL2_eq_toLp
  have hU_L2 : ∀ g : SimpleFunc ℂ ℂ,
      eLpNorm (U g) 2 volume ≤ (1 : ℝ≥0) * eLpNorm g 2 volume := by
    intro g
    by_cases hg : MemLp g 2 volume
    · rw [hU g hg, ENNReal.coe_one, one_mul]
      set u : Lp ℂ 2 (volume : Measure ℂ) := hg.toLp g
      have hnorm : ‖TauCeti.beurlingL2 ℂ u‖ ≤ ‖u‖ :=
        ((TauCeti.beurlingL2 ℂ).le_opNorm u).trans
          (mul_le_of_le_one_left (norm_nonneg u) TauCeti.norm_beurlingL2_le)
      have he1 : eLpNorm (TauCeti.beurlingL2 ℂ u) 2 volume =
          ENNReal.ofReal ‖TauCeti.beurlingL2 ℂ u‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
      have he2 : eLpNorm u 2 volume = ENNReal.ofReal ‖u‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
      rw [he1, ← eLpNorm_congr_ae hg.coeFn_toLp, he2]
      exact ENNReal.ofReal_le_ofReal hnorm
    · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp two_ne_zero ENNReal.ofNat_ne_top hg,
        ENNReal.coe_one, one_mul]
      exact le_top
  have hU_L4 : ∀ g : SimpleFunc ℂ ℂ,
      eLpNorm (U g) 4 volume ≤ M₁ * eLpNorm g 4 volume := by
    intro g
    by_cases hg : MemLp g 2 volume
    · rw [hU g hg]
      exact (hM₁ (hg.toLp g)).trans_eq (by rw [eLpNorm_congr_ae hg.coeFn_toLp])
    · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp (by norm_num) ENNReal.ofNat_ne_top hg,
        ENNReal.mul_top (by exact_mod_cast hM₁_ne)]
      exact le_top
  set C_θ : ℝ≥0 := M₁ ^ θ
  have hC_θ_eq : (1 : ℝ≥0) ^ (1 - θ) * M₁ ^ θ = C_θ := by
    rw [NNReal.one_rpow, one_mul]
  have hsimple : ∀ (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume),
      eLpNorm (TauCeti.beurlingL2 ℂ (hs.toLp s)) (p : ℝ≥0∞) volume ≤
        (C_θ : ℝ≥0∞) * eLpNorm s (p : ℝ≥0∞) volume := by
    intro s hs
    have hkey := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := U)
      (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))
      one_le_two (by norm_num : (1 : ℝ≥0∞) ≤ 4) hθ hinv_enn hinv_enn ENNReal.coe_ne_top
      hU_L2 hU_L4 s
    rw [hU s hs, hC_θ_eq] at hkey
    exact hkey
  have hL2_all : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) (p : ℝ≥0∞) volume ≤
        (C_θ : ℝ≥0∞) * eLpNorm u (p : ℝ≥0∞) volume :=
    (TauCeti.beurlingL2 ℂ).continuous.eLpNorm_apply_le_of_forall_simpleFunc
      ENNReal.ofNat_ne_top hsimple
  have hnorm := TauCeti.norm_beurlingLp_le (F := ℂ) (p := (p : ℝ≥0∞))
    (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top hL2_all
  simpa only [C_θ, NNReal.coe_rpow] using hnorm

/-- **Riesz–Thorin `L^p` contractivity**: for any `0 ≤ k < 1`, there exists `p > 2` (with
`1 ≤ (p : ℝ≥0∞)`) such that `k * ‖TauCeti.beurlingLp p‖ < 1`. -/
private theorem exists_two_lt_mul_norm_beurlingLp_lt_one {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) :
    ∃ (p : ℝ≥0) (hp2 : 2 < p), ∀ [Fact (1 ≤ (p : ℝ≥0∞))],
      k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
        (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1 := by
  obtain ⟨C₄, hC₄⟩ :=
    TauCeti.exists_eLpNorm_beurlingL2_le (F := ℂ) (p := (4 : ℝ≥0∞)) (by norm_num) (by simp)
  set M₁ : ℝ≥0 := max C₄ 1
  have hM₁_one : 1 ≤ M₁ := le_max_right C₄ 1
  have hM₁ : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) 4 volume ≤ M₁ * eLpNorm u 4 volume := fun u ↦
    (hC₄ u).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left C₄ 1)) _)
  let pn : ℕ → ℝ≥0 := fun n ↦ 2 + ((n : ℝ≥0) + 2)⁻¹
  have hpn_gt2 : ∀ n, 2 < pn n := fun n ↦ by
    dsimp only [pn]
    have hpos : (0 : ℝ≥0) < ((n : ℝ≥0) + 2)⁻¹ := inv_pos.mpr (by positivity)
    exact lt_add_of_pos_right 2 hpos
  have hpn_lt4 : ∀ n, pn n < 4 := fun n ↦ by
    dsimp only [pn]
    have hinv_le : ((n : ℝ≥0) + 2)⁻¹ ≤ (2 : ℝ≥0)⁻¹ :=
      inv_anti₀ (by norm_num : (0 : ℝ≥0) < 2) (by exact le_add_self)
    have hhalf : (2 : ℝ≥0)⁻¹ < 2 := by norm_num
    calc (2 : ℝ≥0) + ((n : ℝ≥0) + 2)⁻¹ ≤ 2 + (2 : ℝ≥0)⁻¹ := add_le_add_right hinv_le 2
      _ < 2 + 2 := add_lt_add_right hhalf 2
      _ = 4 := by norm_num
  have hpn_lim : Tendsto (fun n ↦ (pn n : ℝ)) atTop (𝓝 2) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [pn, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_inv, NNReal.coe_natCast,
      add_zero] using tendsto_const_nhds.add hinv
  have hθ_lim : Tendsto (fun n ↦ 2 - 4 / (pn n : ℝ)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n ↦ 4 / (pn n : ℝ)) atTop (𝓝 (4 / 2)) :=
      tendsto_const_nhds.div hpn_lim two_ne_zero
    have hsub := tendsto_const_nhds (x := (2 : ℝ)).sub hdiv
    norm_num at hsub
    exact hsub
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM₁_one)
  have hpow_lim : Tendsto (fun n ↦ k * (M₁ : ℝ) ^ (2 - 4 / (pn n : ℝ))) atTop (𝓝 k) := by
    have hrpow : Tendsto (fun n ↦ (M₁ : ℝ) ^ (2 - 4 / (pn n : ℝ))) atTop (𝓝 ((M₁ : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hM₁_pos.ne').tendsto.comp hθ_lim
    rw [Real.rpow_zero] at hrpow
    simpa only [mul_one] using hrpow.const_mul k
  obtain ⟨n, hn⟩ := (hpow_lim.eventually (gt_mem_nhds hk1)).exists
  refine ⟨pn n, hpn_gt2 n, ?_⟩
  intro _
  have hbd := norm_beurlingLp_le_rpow_of_lt_four hM₁_one hM₁ (hpn_gt2 n) (hpn_lt4 n)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbd hk) hn

/-! ### Section 2: Smooth compactly supported mollification of `μ` -/

/-- Smooth compactly supported approximation of a compactly supported `k`-Beltrami coefficient:
mollifying the pointwise-truncated representative with shrinking normalized smooth bumps produces
smooth compactly supported coefficients `μs n` supported inside a fixed `closedBall 0 R`, bounded
pointwise everywhere by `k`, and converging to `μ` both in `L^p(ℂ)` and almost everywhere. -/
private theorem exists_smooth_approx_beltrami {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k)
    (hμm : AEStronglyMeasurable μ volume) (hμc : HasCompactSupport μ)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) :
    ∃ (R : ℝ) (μs : ℕ → ℂ → ℂ),
      tsupport μ ⊆ closedBall (0 : ℂ) R ∧
      (∀ n, ContDiff ℝ ∞ (μs n)) ∧
      (∀ n, HasCompactSupport (μs n)) ∧
      (∀ n, Function.support (μs n) ⊆ closedBall (0 : ℂ) R) ∧
      (∀ n z, ‖μs n z‖ ≤ k) ∧
      Tendsto (fun n ↦ eLpNorm (μs n - μ) (p : ℝ≥0∞) volume) atTop (𝓝 0) ∧
      ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ μs n z) atTop (𝓝 (μ z)) := by
  obtain ⟨R₀, hR₀⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 0 + 1
  have hR₀_le : R₀ ≤ R := by
    dsimp only [R]; linarith [le_max_left R₀ 0]
  have hμ_sub_R : tsupport μ ⊆ closedBall (0 : ℂ) R :=
    hR₀.trans (closedBall_subset_closedBall hR₀_le)
  let μ' : ℂ → ℂ := fun z ↦ if ‖μ z‖ ≤ k then μ z else 0
  have hμ'_ae : μ' =ᵐ[volume] μ := by
    filter_upwards [hμk] with z hz
    simp only [μ', hz, ↓reduceIte]
  have hμ'_k : ∀ z, ‖μ' z‖ ≤ k := fun z ↦ by
    dsimp only [μ']
    split_ifs with h
    · exact h
    · simpa only [norm_zero] using hk
  have hμ'_m : AEStronglyMeasurable μ' volume := hμm.congr hμ'_ae.symm
  have hμ'_supp : Function.support μ' ⊆ closedBall (0 : ℂ) R₀ := fun z hz ↦ by
    have hne : μ z ≠ 0 := by
      intro h0
      apply hz
      simp only [μ', h0, norm_zero, hk, ↓reduceIte]
    exact hR₀ (subset_tsupport μ hne)
  have hμ'_tsupp : tsupport μ' ⊆ closedBall (0 : ℂ) R₀ :=
    closure_minimal hμ'_supp isClosed_closedBall
  have hμ'_cpt : HasCompactSupport μ' :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 R₀) (isClosed_tsupport _) hμ'_tsupp
  have hμ'_memLp : MemLp μ' (p : ℝ≥0∞) volume :=
    memLp_of_hasCompactSupport_ae_bound hμ'_m hμ'_cpt (ae_of_all _ hμ'_k)
  have hμ'_locInt : LocallyIntegrable μ' volume :=
    hμ'_memLp.locallyIntegrable (one_le_coe_of_two_lt hp2)
  let φ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking one_pos
  let ν : ℕ → ℂ → ℂ := fun n ↦
    ((φ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] μ'
  have hν_cd : ∀ n, ContDiff ℝ ∞ (ν n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed hμ'_locInt
  have hν_k : ∀ n z, ‖ν n z‖ ≤ k := fun n z ↦
    ContDiffBump.norm_normed_convolution_le (φ n) (ae_of_all _ hμ'_k) z
  have hν_tsupp : ∀ n, tsupport (ν n) ⊆ closedBall (0 : ℂ) R := fun n z hz ↦ by
    have hsub := ContDiffBump.tsupport_normed_convolution_subset (μ := volume) (g := μ') (φ n) hz
    rcases Set.mem_add.mp hsub with ⟨a, ha, b, hb, rfl⟩
    rw [mem_closedBall_zero_iff] at ha ⊢
    have hb' : ‖b‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hμ'_tsupp hb)
    have ha' : ‖a‖ ≤ 1 := by
      have hr : (φ n).rOut = 1 / ((n : ℝ) + 1) := ContDiffBump.rOut_shrinking one_pos n
      rw [hr] at ha
      exact ha.trans (div_le_one_of_le₀ (by linarith) (by positivity))
    calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ ≤ 1 + R₀ := add_le_add ha' hb'
      _ ≤ R := by dsimp only [R]; linarith [le_max_left R₀ 0]
  have hν_cpt : ∀ n, HasCompactSupport (ν n) := fun n ↦
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) (isClosed_tsupport _) (hν_tsupp n)
  have hν_supp : ∀ n, Function.support (ν n) ⊆ closedBall (0 : ℂ) R := fun n ↦
    (subset_tsupport (ν n)).trans (hν_tsupp n)
  have hν_Lp' : Tendsto (fun n ↦ eLpNorm (ν n - μ') (p : ℝ≥0∞) volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.coe_ne_top
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hμ'_memLp
  have hν_Lp : Tendsto (fun n ↦ eLpNorm (ν n - μ) (p : ℝ≥0∞) volume) atTop (𝓝 0) := by
    refine hν_Lp'.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hμ'_ae] with z hz
    simp only [Pi.sub_apply, hz]
  have hp_ne_zero : (p : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_two.trans hp2).ne'
  have hν_meas : TendstoInMeasure volume ν atTop μ :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top hp_ne_zero ENNReal.coe_ne_top hν_Lp
  obtain ⟨ns, hns_mono, hns_ae⟩ := hν_meas.exists_seq_tendsto_ae
  refine ⟨R, fun j ↦ ν (ns j), hμ_sub_R, fun j ↦ hν_cd (ns j), fun j ↦ hν_cpt (ns j),
    fun j ↦ hν_supp (ns j), fun j ↦ hν_k (ns j),
    hν_Lp.comp hns_mono.tendsto_atTop, hns_ae⟩

/-! ### Section 3: Convergence of principal Beltrami maps and existence of the homeomorphism -/

/-- Dominated convergence in `L^p`: if `μs n → μ` almost everywhere with uniform bound `‖μs n‖ ≤ k`,
`‖μ‖ ≤ k` a.e., and `v ∈ L^p`, then `(μs n - μ) * v → 0` in `eLpNorm`. -/
private theorem tendsto_eLpNorm_sub_mul_zero {k : ℝ} {μ : ℂ → ℂ} {μs : ℕ → ℂ → ℂ}
    {v : ℂ → ℂ} {p : ℝ≥0} (hp2 : 2 < p)
    (hμm : AEStronglyMeasurable μ volume) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hμs_m : ∀ n, AEStronglyMeasurable (μs n) volume) (hμs_k : ∀ n z, ‖μs n z‖ ≤ k)
    (hμs_ae : ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ μs n z) atTop (𝓝 (μ z)))
    (hv : MemLp v (p : ℝ≥0∞) volume) :
    Tendsto (fun n ↦ eLpNorm (fun z ↦ (μs n z - μ z) * v z) (p : ℝ≥0∞) volume)
      atTop (𝓝 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (zero_lt_two.trans hp2)
  have hp_ne_zero : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_two.trans hp2).ne'
  have hmeas_n : ∀ n, AEStronglyMeasurable (fun z ↦ (μs n z - μ z) * v z) volume := fun n ↦
    ((hμs_m n).sub hμm).mul hv.aestronglyMeasurable
  let F : ℕ → ℂ → ℝ≥0∞ := fun n z ↦ ‖(μs n z - μ z) * v z‖ₑ ^ (p : ℝ)
  let bound : ℂ → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal (2 * k) * ‖v z‖ₑ) ^ (p : ℝ)
  have hF_meas : ∀ n, AEMeasurable (F n) volume := fun n ↦
    (hmeas_n n).eNorm.pow_const (p : ℝ)
  have hF_le : ∀ n, F n ≤ᵐ[volume] bound := fun n ↦ by
    filter_upwards [hμk] with z hz
    dsimp only [F, bound]
    refine ENNReal.rpow_le_rpow ?_ hp_pos.le
    rw [eNorm_mul]
    refine mul_le_mul_left ?_ ‖v z‖ₑ
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖μs n z - μ z‖ ≤ ‖μs n z‖ + ‖μ z‖ := norm_sub_le _ _
      _ ≤ k + k := add_le_add (hμs_k n z) hz
      _ = 2 * k := by ring
  have hbound_fin : ∫⁻ z, bound z ∂volume ≠ ⊤ := by
    have hEq : (fun z ↦ bound z) = fun z ↦
        ENNReal.ofReal (2 * k) ^ (p : ℝ) * ‖v z‖ₑ ^ (p : ℝ) := by
      ext z; exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
    rw [hEq, lintegral_const_mul'' _ (hv.aestronglyMeasurable.eNorm.pow_const (p : ℝ))]
    have hv_fin : ∫⁻ z, ‖v z‖ₑ ^ (p : ℝ) ∂volume ≠ ⊤ := by
      have heLp := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero ENNReal.coe_ne_top
        hv.aestronglyMeasurable
      have hne := hv.eLpNorm_ne_top
      rw [heLp, ENNReal.coe_toReal] at hne
      intro htop
      apply hne
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top) hv_fin
  have hF_lim : ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ F n z) atTop (𝓝 0) := by
    filter_upwards [hμs_ae] with z hz
    have hsub : Tendsto (fun n ↦ (μs n z - μ z) * v z) atTop (𝓝 0) := by
      simpa only [sub_self, zero_mul] using
        (hz.sub (tendsto_const_nhds (x := μ z))).mul_const (v z)
    have hen : Tendsto (fun n ↦ ‖(μs n z - μ z) * v z‖ₑ) atTop (𝓝 0) := by
      simpa only [eNorm_zero] using hsub.eNorm
    have hpow := (ENNReal.continuous_rpow_const (y := (p : ℝ))).continuousAt.tendsto.comp hen
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using hpow
  have hint_lim : Tendsto (fun n ↦ ∫⁻ z, F n z ∂volume) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' bound hF_meas hF_le hbound_fin hF_lim
  have hrpow_lim : Tendsto (fun n ↦ (∫⁻ z, F n z ∂volume) ^ (1 / (p : ℝ))) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := 1 / (p : ℝ))).continuousAt.tendsto.comp hint_lim
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)] using h
  refine hrpow_lim.congr fun n ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero ENNReal.coe_ne_top (hmeas_n n),
    ENNReal.coe_toReal]

/-- Uniform convergence of smooth principal Beltrami maps and construction of the global limit
homeomorphism `ρ : ℂ ≃ₜ ℂ` together with its approximating sequence of `C¹` inverses `gs n`. -/
private theorem exists_homeomorph_and_inv_approx {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hk1 : k < 1)
    (hμm : AEStronglyMeasurable μ volume) (hμc : HasCompactSupport μ)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ (ρ : ℂ ≃ₜ ℂ) (C_D : ℝ) (gs : ℕ → ℂ → ℂ),
      (ρ : ℂ → ℂ) = principalBeltramiMap hp2 hk hμm hμc hμk hcontr ∧
      0 ≤ C_D ∧
      (∀ n, ContDiff ℝ 1 (gs n)) ∧
      (∀ n, eLpNorm (fderiv ℝ (fun z ↦ gs n z - z)) (p : ℝ≥0∞) volume ≤ ENNReal.ofReal C_D) ∧
      (∀ w, Tendsto (fun n ↦ gs n w) atTop (𝓝 (ρ.symm w))) := by
  set B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
  obtain ⟨R, μs, hμ_sub_R, hμs_cd, hμs_cpt, hμs_supp, hμs_k, hμs_Lp, hμs_ae⟩ :=
    exists_smooth_approx_beltrami hp2 hk hμm hμc hμk
  have hμs_m : ∀ n, AEStronglyMeasurable (μs n) volume := fun n ↦
    (hμs_cd n).continuous.aestronglyMeasurable
  set f : ℂ → ℂ := principalBeltramiMap hp2 hk hμm hμc hμk hcontr
  set h : ℂ → ℂ := beltramiSource hp2 hk hμm hμc hμk hcontr
  set hLp : Lp ℂ (p : ℝ≥0∞) volume := beltramiSourceLp hp2 hk hμm hμc hμk hcontr
  let fn : ℕ → ℂ → ℂ := fun n ↦
    principalBeltramiMap hp2 hk (hμs_m n) (hμs_cpt n) (ae_of_all _ (hμs_k n)) hcontr
  let hn : ℕ → ℂ → ℂ := fun n ↦
    beltramiSource hp2 hk (hμs_m n) (hμs_cpt n) (ae_of_all _ (hμs_k n)) hcontr
  let hLpn : ℕ → Lp ℂ (p : ℝ≥0∞) volume := fun n ↦
    beltramiSourceLp hp2 hk (hμs_m n) (hμs_cpt n) (ae_of_all _ (hμs_k n)) hcontr
  -- Step 3.1: `hLpn n → hLp` in `L^p`, hence `eLpNorm (hn n - h) p volume → 0`.
  have h1mk_pos : 0 < 1 - k * ‖B‖ := sub_pos.mpr hcontr
  have hh_diff_lim : Tendsto (fun n ↦ eLpNorm (hn n - h) (p : ℝ≥0∞) volume) atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun n ↦ ‖hLpn n - hLp‖) atTop (𝓝 0) := by
      have hterm1 : Tendsto (fun n ↦ (eLpNorm (μs n - μ) (p : ℝ≥0∞) volume).toReal)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hμs_Lp
      have hterm2_enn := tendsto_eLpNorm_sub_mul_zero hp2 hμm hμk hμs_m hμs_k hμs_ae
        (Lp.memLp (B hLp))
      have hterm2 : Tendsto
          (fun n ↦ (eLpNorm (fun z ↦ (μs n z - μ z) * (B hLp) z) (p : ℝ≥0∞) volume).toReal)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hterm2_enn
      have hrhs : Tendsto (fun n ↦ (1 - k * ‖B‖)⁻¹ *
          ((eLpNorm (μs n - μ) (p : ℝ≥0∞) volume).toReal +
            (eLpNorm (fun z ↦ (μs n z - μ z) * (B hLp) z) (p : ℝ≥0∞) volume).toReal))
          atTop (𝓝 0) := by
        simpa only [add_zero, mul_zero] using (hterm1.add hterm2).const_mul (1 - k * ‖B‖)⁻¹
      refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hrhs
      have heq_n := beltramiSourceLp_eq hp2 hk (hμs_m n) (hμs_cpt n) (ae_of_all _ (hμs_k n)) hcontr
      have heq := beltramiSourceLp_eq hp2 hk hμm hμc hμk hcontr
      set M_n := mulBeltramiCLM (p := (p : ℝ≥0∞)) hk (hμs_m n) (ae_of_all _ (hμs_k n))
      set M := mulBeltramiCLM (p := (p : ℝ≥0∞)) hk hμm hμk
      have hμ_memLp : MemLp μ (p : ℝ≥0∞) volume :=
        memLp_of_hasCompactSupport_ae_bound hμm hμc hμk
      have hμn_memLp : MemLp (μs n) (p : ℝ≥0∞) volume :=
        memLp_of_hasCompactSupport_ae_bound (hμs_m n) (hμs_cpt n) (ae_of_all _ (hμs_k n))
      set μLp := hμ_memLp.toLp μ
      set μnLp := hμn_memLp.toLp (μs n)
      have hsub_eq : (hLpn n - hLp) - M_n (B (hLpn n - hLp)) =
          (μnLp - μLp) + (M_n (B hLp) - M (B hLp)) := by
        rw [map_sub, map_sub]
        have h1 : hLpn n - M_n (B (hLpn n)) = μnLp := sub_eq_of_eq_add heq_n
        have h2 : hLp - M (B hLp) = μLp := sub_eq_of_eq_add heq
        abel_nf
        rw [← h1, ← h2]
        abel
      have hle_op := norm_le_of_sub_mulBeltrami_beurling hp2 hk (hμs_m n)
        (ae_of_all _ (hμs_k n)) hcontr (hLpn n - hLp)
      rw [hsub_eq] at hle_op
      refine hle_op.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1mk_pos.le))
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Lp.norm_def]
        refine le_of_eq (congrArg ENNReal.toReal (eLpNorm_congr_ae ?_))
        filter_upwards [Lp.coeFn_sub μnLp μLp, hμn_memLp.coeFn_toLp, hμ_memLp.coeFn_toLp]
          with z hsub h1 h2
        rw [hsub, Pi.sub_apply, Pi.sub_apply]
        exact congrArg₂ (· - ·) h1 h2
      · rw [Lp.norm_def]
        refine le_of_eq (congrArg ENNReal.toReal (eLpNorm_congr_ae ?_))
        filter_upwards [Lp.coeFn_sub (M_n (B hLp)) (M (B hLp)),
          coeFn_mulBeltramiCLM hk (hμs_m n) (ae_of_all _ (hμs_k n)) (B hLp),
          coeFn_mulBeltramiCLM hk hμm hμk (B hLp)] with z hsub h1 h2
        rw [hsub, Pi.sub_apply]
        have h1' : (M_n (B hLp) : ℂ → ℂ) z = μs n z * (B hLp) z := h1
        have h2' : (M (B hLp) : ℂ → ℂ) z = μ z * (B hLp) z := h2
        rw [h1', h2']
        ring
    have heLp_eq : ∀ n, eLpNorm (hn n - h) (p : ℝ≥0∞) volume =
        ENNReal.ofReal ‖hLpn n - hLp‖ := fun n ↦ by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
      refine eLpNorm_congr_ae ?_
      have hhn_mem := memLp_beltramiSource hp2 hk (hμs_m n) (hμs_cpt n)
        (ae_of_all _ (hμs_k n)) hcontr
      have hh_mem := memLp_beltramiSource hp2 hk hμm hμc hμk hcontr
      filter_upwards [Lp.coeFn_sub (hLpn n) hLp, hhn_mem.coeFn_toLp, hh_mem.coeFn_toLp]
        with z hsub h1 h2
      have h1' : (hLpn n : ℂ → ℂ) z = hn n z := by
        rw [toLp_beltramiSource hp2 hk (hμs_m n) (hμs_cpt n) (ae_of_all _ (hμs_k n)) hcontr] at h1
        exact h1
      have h2' : (hLp : ℂ → ℂ) z = h z := by
        rw [toLp_beltramiSource hp2 hk hμm hμc hμk hcontr] at h2
        exact h2
      rw [hsub, Pi.sub_apply, Pi.sub_apply, h1', h2']
    simpa only [Function.comp_def, heLp_eq, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hnorm_lim
  -- Step 3.2: Uniform convergence `‖fn n w - f w‖ ≤ ε n → 0` via global Cauchy transform bound.
  obtain ⟨C_T, hCT_nn, hCT⟩ := exists_global_cauchyTransform_bound p hp2 R
  let ε : ℕ → ℝ := fun n ↦ C_T * (eLpNorm (hn n - h) (p : ℝ≥0∞) volume).toReal
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have htoReal : Tendsto (fun n ↦ (eLpNorm (hn n - h) (p : ℝ≥0∞) volume).toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hh_diff_lim
    simpa only [ε, mul_zero] using htoReal.const_mul C_T
  have hε_nn : ∀ n, 0 ≤ ε n := fun n ↦ mul_nonneg hCT_nn ENNReal.toReal_nonneg
  have hfn_unif : ∀ n w, ‖fn n w - f w‖ ≤ ε n := by
    intro n w
    have hh_mem := memLp_beltramiSource hp2 hk hμm hμc hμk hcontr
    have hhn_mem := memLp_beltramiSource hp2 hk (hμs_m n) (hμs_cpt n)
      (ae_of_all _ (hμs_k n)) hcontr
    have hsub_mem : MemLp (hn n - h) (p : ℝ≥0∞) volume := hhn_mem.sub hh_mem
    have hhn_supp : Function.support (hn n) ⊆ closedBall (0 : ℂ) R :=
      (support_beltramiSource_subset hp2 hk (hμs_m n) (hμs_cpt n)
        (ae_of_all _ (hμs_k n)) hcontr).trans (hμs_supp n)
    have hh_supp : Function.support h ⊆ closedBall (0 : ℂ) R :=
      (support_beltramiSource_subset hp2 hk hμm hμc hμk hcontr).trans
        ((subset_tsupport μ).trans hμ_sub_R)
    have hsub_supp : Function.support (hn n - h) ⊆ closedBall (0 : ℂ) R := fun z hz ↦ by
      by_contra hnot
      have h1 : hn n z = 0 := Function.notMem_support.mp fun hmem ↦ hnot (hhn_supp hmem)
      have h2 : h z = 0 := Function.notMem_support.mp fun hmem ↦ hnot (hh_supp hmem)
      exact hz (by simp [Pi.sub_apply, h1, h2])
    have hdiff : fn n w - f w = TauCeti.cauchyTransform (hn n - h) w := by
      have hsub_ct : TauCeti.cauchyTransform (hn n - h) w =
          TauCeti.cauchyTransform (hn n) w - TauCeti.cauchyTransform h w :=
        cauchyTransform_sub_of_memLp hp2 hhn_mem hh_mem hhn_supp hh_supp w
      have hfn_eq : fn n w = w + TauCeti.cauchyTransform (hn n) w := rfl
      have hf_eq : f w = w + TauCeti.cauchyTransform h w := rfl
      rw [hfn_eq, hf_eq, hsub_ct]
      ring
    rw [hdiff]
    exact hCT (hn n - h) hsub_mem hsub_supp w
  -- Step 3.3: Extract smooth inverse diffeomorphisms `e_n` with uniform Hölder and `L^p` bounds.
  obtain ⟨C₀, C_H, C_D, _, hCH_nn, hCD_nn, hinv⟩ :=
    exists_uniform_inverse_bounds_of_smooth p hp2 k R hk hk1 hcontr
  have hex : ∀ n, ∃ e : ℂ ≃ₜ ℂ,
      (e : ℂ → ℂ) = fn n ∧
      ContDiff ℝ 1 (e.symm : ℂ → ℂ) ∧
      (∀ w : ℂ, ‖e.symm w - w‖ ≤ C₀) ∧
      (∀ x y : ℂ, ‖e.symm x - e.symm y‖ ≤ ‖x - y‖ + C_H * ‖x - y‖ ^ (1 - 2 / (p : ℝ))) ∧
      eLpNorm (fderiv ℝ (fun z ↦ e.symm z - z)) (p : ℝ≥0∞) volume ≤ ENNReal.ofReal C_D :=
    fun n ↦ hinv (hμs_cd n) (hμs_cpt n) (hμs_supp n) (hμs_k n)
  choose en hen_coe hen_cd hen_bd hen_hol hen_grad using hex
  let gs : ℕ → ℂ → ℂ := fun n w ↦ (en n).symm w
  have hgf : ∀ n z, gs n (fn n z) = z := fun n z ↦ by
    change (en n).symm (fn n z) = z
    rw [← hen_coe n]
    exact (en n).symm_apply_apply z
  have hfg : ∀ n w, fn n (gs n w) = w := fun n w ↦ by
    change fn n ((en n).symm w) = w
    rw [← hen_coe n]
    exact (en n).apply_symm_apply w
  -- Step 3.4: Uniform Cauchy estimate for `gs n` on `ℂ`.
  have hα_pos : 0 < 1 - 2 / (p : ℝ) := by
    have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have : 2 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp_gt2
    linarith
  have hgs_cauchy_bd : ∀ n m w,
      ‖gs n w - gs m w‖ ≤ (ε m + ε n) + C_H * (ε m + ε n) ^ (1 - 2 / (p : ℝ)) := by
    intro n m w
    have hdiff_f : ‖fn n (gs n w) - fn n (gs m w)‖ ≤ ε m + ε n := by
      have h1 : fn n (gs n w) = fn m (gs m w) := (hfg n w).trans (hfg m w).symm
      rw [h1]
      calc ‖fn m (gs m w) - fn n (gs m w)‖
          = ‖(fn m (gs m w) - f (gs m w)) - (fn n (gs m w) - f (gs m w))‖ := by
              congr 1; ring
        _ ≤ ‖fn m (gs m w) - f (gs m w)‖ + ‖fn n (gs m w) - f (gs m w)‖ := norm_sub_le _ _
        _ ≤ ε m + ε n := add_le_add (hfn_unif m _) (hfn_unif n _)
    have hrew : gs n w - gs m w = gs n (fn n (gs n w)) - gs n (fn n (gs m w)) := by
      rw [hgf n (gs n w), hgf n (gs m w)]
    rw [hrew]
    refine (hen_hol n (fn n (gs n w)) (fn n (gs m w))).trans ?_
    exact add_le_add hdiff_f
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hdiff_f hα_pos.le) hCH_nn)
  have hmod_lim : Tendsto (fun t : ℝ ↦ t + C_H * t ^ (1 - 2 / (p : ℝ))) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (1 - 2 / (p : ℝ))) (𝓝 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hα_pos.ne'] using
        (Real.continuous_rpow_const hα_pos.le).continuousAt.tendsto (x := (0 : ℝ))
    simpa only [id_eq, mul_zero, add_zero] using
      (tendsto_id (x := 𝓝 (0 : ℝ))).add (h1.const_mul C_H)
  have hgs_unif_cauchy : ∀ η > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ w, ‖gs n w - gs m w‖ < η := by
    intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hmod_lim η hη
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_lim (δ / 2) (half_pos hδ_pos))
    refine ⟨N, fun n hn m hm w ↦ (hgs_cauchy_bd n m w).trans_lt ?_⟩
    have hsum_nn : 0 ≤ ε m + ε n := add_nonneg (hε_nn m) (hε_nn n)
    have hsum_lt : ε m + ε n < δ := by
      have hm' : ε m < δ / 2 := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn m)] using hN m hm
      have hn' : ε n < δ / 2 := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn n)] using hN n hn
      linarith
    have hval_nn : 0 ≤ (ε m + ε n) + C_H * (ε m + ε n) ^ (1 - 2 / (p : ℝ)) := by
      positivity
    have hdist : dist (ε m + ε n) 0 < δ := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
    have hlt := hδ hdist
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn] using hlt
  -- Pointwise and uniform limit `g : ℂ → ℂ`.
  have hex_g : ∀ w : ℂ, ∃ y : ℂ, Tendsto (fun n ↦ gs n w) atTop (𝓝 y) := fun w ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun η hη ↦ ?_)
    obtain ⟨N, hN⟩ := hgs_unif_cauchy η hη
    exact ⟨N, fun n hn m hm ↦ by simpa only [dist_eq_norm] using hN n hn m hm w⟩
  choose g hg_lim using hex_g
  have hg_unif : TendstoUniformly gs g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    obtain ⟨N, hN⟩ := hgs_unif_cauchy (η / 2) (half_pos hη)
    refine eventually_atTop.mpr ⟨N, fun n hn w ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hle : ‖gs n w - g w‖ ≤ η / 2 := by
      refine le_of_tendsto ((tendsto_const_nhds.sub (hg_lim w)).norm) ?_
      refine eventually_atTop.mpr ⟨N, fun m hm ↦ (hN n hn m hm w).le⟩
    linarith
  have hg_cont : Continuous g :=
    hg_unif.continuous (Eventually.of_forall fun n ↦ (hen_cd n).continuous).frequently
  have hgf_lim : ∀ z : ℂ, g (f z) = z := by
    intro z
    have hzero : Tendsto (fun n ↦ ‖g (f z) - gs n (fn n z)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ‖g (f z) - gs n (f z)‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero] using
          ((tendsto_const_nhds (x := g (f z))).sub (hg_lim (f z))).norm
      have h2 : Tendsto (fun n ↦ ε n + C_H * (ε n) ^ (1 - 2 / (p : ℝ))) atTop (𝓝 0) :=
        hmod_lim.comp hε_lim
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [add_zero] using h1.add h2)
      calc ‖g (f z) - gs n (fn n z)‖
          = ‖(g (f z) - gs n (f z)) + (gs n (f z) - gs n (fn n z))‖ := by congr 1; ring
        _ ≤ ‖g (f z) - gs n (f z)‖ + ‖gs n (f z) - gs n (fn n z)‖ := norm_add_le _ _
        _ ≤ ‖g (f z) - gs n (f z)‖ + (ε n + C_H * (ε n) ^ (1 - 2 / (p : ℝ))) := by
            refine add_le_add_right ((hen_hol n (f z) (fn n z)).trans ?_) _
            have hfnz : ‖f z - fn n z‖ ≤ ε n := by
              rw [norm_sub_rev]; exact hfn_unif n z
            exact add_le_add hfnz
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (norm_nonneg _) hfnz hα_pos.le) hCH_nn)
    have hconst : Tendsto (fun _ : ℕ ↦ ‖g (f z) - z‖) atTop (𝓝 0) := by
      refine hzero.congr fun n ↦ ?_
      rw [hgf n z]
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst))
  have hfg_lim : ∀ w : ℂ, f (g w) = w := by
    intro w
    have hf_cont : Continuous f :=
      continuous_principalBeltramiMap hp2 hk hμm hμc hμk hcontr
    have hzero : Tendsto (fun n ↦ ‖f (g w) - fn n (gs n w)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ‖f (g w) - f (gs n w)‖) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self, norm_zero] using
          ((tendsto_const_nhds (x := f (g w))).sub
            ((hf_cont.tendsto (g w)).comp (hg_lim w))).norm
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [add_zero] using h1.add hε_lim)
      calc ‖f (g w) - fn n (gs n w)‖
          = ‖(f (g w) - f (gs n w)) + (f (gs n w) - fn n (gs n w))‖ := by congr 1; ring
        _ ≤ ‖f (g w) - f (gs n w)‖ + ‖f (gs n w) - fn n (gs n w)‖ := norm_add_le _ _
        _ ≤ ‖f (g w) - f (gs n w)‖ + ε n := by
            refine add_le_add_right ?_ _
            rw [norm_sub_rev]; exact hfn_unif n (gs n w)
    have hconst : Tendsto (fun _ : ℕ ↦ ‖f (g w) - w‖) atTop (𝓝 0) := by
      refine hzero.congr fun n ↦ ?_
      rw [hfg n w]
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst))
  let ρ : ℂ ≃ₜ ℂ :=
    { toFun := f
      invFun := g
      left_inv := hgf_lim
      right_inv := hfg_lim
      continuous_toFun := continuous_principalBeltramiMap hp2 hk hμm hμc hμk hcontr
      continuous_invFun := hg_cont }
  exact ⟨ρ, C_D, gs, rfl, hCD_nn, hen_cd, hen_grad, hg_lim⟩

/-! ### Section 4: Lusin `(N)` property for uniform `W^{1,p}` limits (`p > 2`) -/

/-- **Lusin `(N)` property** for a pointwise limit `g` of `C¹` maps `gs n : ℂ → ℂ` with uniformly
bounded `L^p`-gradient (`p > 2`) of `gs n z - z`: every Lebesgue null set is mapped to a Lebesgue
null set. -/
private theorem measure_image_eq_zero_of_unif_W1p {p : ℝ≥0} (hp2 : 2 < p)
    {g : ℂ → ℂ} {gs : ℕ → ℂ → ℂ} {C_D : ℝ}
    (hgs_cd : ∀ n, ContDiff ℝ 1 (gs n))
    (hgs_grad : ∀ n,
      eLpNorm (fderiv ℝ (fun z ↦ gs n z - z)) (p : ℝ≥0∞) volume ≤ ENNReal.ofReal C_D)
    (hgs_lim : ∀ z, Tendsto (fun n ↦ gs n z) atTop (𝓝 (g z)))
    {S : Set ℂ} (hS : volume S = 0) :
    volume (g '' S) = 0 := by
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ne_zero : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_two.trans hp2).ne'
  have hα_pos : 0 < 1 - 2 / (p : ℝ) := by
    have : 2 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hp_gt2
    linarith
  have hfinrank : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  set volBall1 : ℝ := volume.real (ball (0 : ℂ) 1)
  have hvol_pos : 0 < volBall1 :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let C_M : ℝ := 2 ^ (2 + 1) / (2 * volBall1) *
    (2 * volBall1 * ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ (1 - 1 / (p : ℝ)) *
    (2 : ℝ) ^ (1 - 2 / (p : ℝ))
  have hCM_pos : 0 < C_M := by
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    dsimp only [C_M]
    positivity
  let u : ℕ → ℂ → ℂ := fun n z ↦ gs n z - z
  have hu_cd : ∀ n, ContDiff ℝ 1 (u n) := fun n ↦ (hgs_cd n).sub contDiff_id
  let En : ℕ → Set ℂ → ℝ≥0∞ := fun n B ↦ ∫⁻ z in B, ‖fderiv ℝ (u n) z‖ₑ ^ (p : ℝ) ∂volume
  let Einf : Set ℂ → ℝ≥0∞ := fun B ↦ liminf (fun n ↦ En n B) atTop
  -- Uniform global energy bound `En n B ≤ (ENNReal.ofReal C_D) ^ p`.
  have hEn_le_global : ∀ n B, En n B ≤ (ENNReal.ofReal C_D) ^ (p : ℝ) := by
    intro n B
    have hmeas : AEStronglyMeasurable (fderiv ℝ (u n)) volume :=
      ((hu_cd n).continuous_fderiv one_ne_zero).aestronglyMeasurable
    have h1 : En n B ≤ ∫⁻ z, ‖fderiv ℝ (u n) z‖ₑ ^ (p : ℝ) ∂volume :=
      setLIntegral_le_lintegral B _
    have h2 : ∫⁻ z, ‖fderiv ℝ (u n) z‖ₑ ^ (p : ℝ) ∂volume =
        (eLpNorm (fderiv ℝ (u n)) (p : ℝ≥0∞) volume) ^ (p : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero ENNReal.coe_ne_top hmeas,
        ENNReal.coe_toReal, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    exact h1.trans (h2 ▸ ENNReal.rpow_le_rpow (hgs_grad n) hp_pos.le)
  have hEinf_le_global : ∀ B, Einf B ≤ (ENNReal.ofReal C_D) ^ (p : ℝ) := fun B ↦
    liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hEn_le_global n B)
  -- Per-ball measure bound for `g '' ball c r` (`r > 0`).
  set πe : ℝ≥0∞ := (NNReal.pi : ℝ≥0∞)
  have hπ_pos : (0 : ℝ≥0∞) < πe := ENNReal.coe_pos.mpr Real.pi_pos
  have hπ_ne_top : πe ≠ ⊤ := ENNReal.coe_ne_top
  let K_M : ℝ≥0∞ := 2 * (ENNReal.ofReal C_M) ^ 2 * πe ^ (2 / (p : ℝ))
  have hKM_ne_top : K_M ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hπ_ne_top)
  have hball_meas : ∀ (c : ℂ) {r : ℝ} (_ : 0 < r),
      volume (g '' ball c r) ≤
        2 * volume (ball c r) +
          K_M * (volume (ball c r)) ^ (1 - 2 / (p : ℝ)) * (Einf (ball c r)) ^ (2 / (p : ℝ)) := by
    intro c r hr
    set B : Set ℂ := ball c r
    set a : ℝ≥0∞ := ENNReal.ofReal r
    set b : ℝ≥0∞ := ENNReal.ofReal (C_M * r ^ (1 - 2 / (p : ℝ)))
    set ρ_c : ℝ≥0∞ := a + b * (Einf B) ^ (1 / (p : ℝ))
    have hEinf_ne_top : Einf B ≠ ⊤ :=
      ne_top_of_le_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)
        (hEinf_le_global B)
    have hρ_ne_top : ρ_c ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hEinf_ne_top)⟩
    -- Morrey estimate at level `n`, then pass to `Einf B = liminf (En n B)`.
    have hdist_le : ∀ x ∈ B, ‖g x - g c‖ₑ ≤ ρ_c := by
      intro x hx
      have hlevel : ∀ n, ‖gs n x - gs n c‖ₑ ≤ a + b * (En n B) ^ (1 / (p : ℝ)) := by
        intro n
        have htri : ‖gs n x - gs n c‖ₑ ≤ ‖x - c‖ₑ + ‖u n x - u n c‖ₑ := by
          have heq : gs n x - gs n c = (x - c) + (u n x - u n c) := by
            dsimp only [u]; ring
          rw [heq]
          exact eNorm_add_le _ _
        have hxc : ‖x - c‖ₑ ≤ a := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (mem_ball_iff_norm.mp hx).le
        have hmor := TauCeti.enorm_sub_le_of_mem_ball_of_finrank_lt (μ := (volume : Measure ℂ))
          (hu_cd n).contDiffOn hx (mem_ball_self hr) (by rwa [hfinrank])
        simp only [hfinrank, Nat.cast_ofNat] at hmor
        have hfac : 2 ^ (2 + 1) / (2 * volBall1) *
            (2 * volBall1 * ((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ (1 - 1 / (p : ℝ)) *
            (2 * r) ^ (1 - 2 / (p : ℝ)) = C_M * r ^ (1 - 2 / (p : ℝ)) := by
          rw [Real.mul_rpow zero_le_two hr.le]; dsimp only [C_M]; ring
        have hmeas_n : AEStronglyMeasurable (fderiv ℝ (u n)) (volume.restrict B) :=
          ((hu_cd n).continuous_fderiv one_ne_zero).aestronglyMeasurable.restrict
        have heLp_eq : eLpNorm (fderiv ℝ (u n)) (p : ℝ≥0∞) (volume.restrict B) =
            (En n B) ^ (1 / (p : ℝ)) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero ENNReal.coe_ne_top hmeas_n,
            ENNReal.coe_toReal]
        rw [hfac, heLp_eq] at hmor
        exact htri.trans (add_le_add hxc hmor)
      -- For every `t > Einf B`, frequently `En n B < t`, giving `‖g x - g c‖ₑ ≤ a + b * t^(1/p)`.
      have hgt : ∀ t : ℝ≥0∞, Einf B < t → ‖g x - g c‖ₑ ≤ a + b * t ^ (1 / (p : ℝ)) := by
        intro t ht
        have hfreq : ∃ᶠ n in atTop, En n B < t :=
          frequently_lt_of_liminf_lt (by isBoundedDefault) ht
        have hfreq_le : ∃ᶠ n in atTop, ‖gs n x - gs n c‖ₑ ≤ a + b * t ^ (1 / (p : ℝ)) :=
          hfreq.mono fun n hn ↦ (hlevel n).trans
            (add_le_add_right (mul_le_mul_right (ENNReal.rpow_le_rpow hn.le (by positivity)) b) a)
        have htend : Tendsto (fun n ↦ ‖gs n x - gs n c‖ₑ) atTop (𝓝 ‖g x - g c‖ₑ) :=
          ((hgs_lim x).sub (hgs_lim c)).eNorm
        exact isClosed_Iic.mem_of_frequently_of_tendsto hfreq_le htend
      -- Pass `t ↓ Einf B` via `ENNReal.Tendsto.const_mul` and `ENNReal.continuous_rpow_const`.
      have ht_seq : Tendsto (fun m : ℕ ↦ Einf B + ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (Einf B)) := by
        have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
          have hreal : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
          rw [ENNReal.ofReal_zero] at h
          refine h.congr fun m ↦ ?_
          dsimp only [Function.comp_def]
          rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1),
            ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]
        simpa only [add_zero] using tendsto_const_nhds.add hinv
      have hpow_seq : Tendsto
          (fun m : ℕ ↦ (Einf B + ((m : ℝ≥0∞) + 1)⁻¹) ^ (1 / (p : ℝ)))
          atTop (𝓝 ((Einf B) ^ (1 / (p : ℝ)))) :=
        (ENNReal.continuous_rpow_const (y := 1 / (p : ℝ))).continuousAt.tendsto.comp ht_seq
      have hlim_rhs : Tendsto
          (fun m : ℕ ↦ a + b * (Einf B + ((m : ℝ≥0∞) + 1)⁻¹) ^ (1 / (p : ℝ)))
          atTop (𝓝 ρ_c) :=
        tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hpow_seq (Or.inr ENNReal.ofReal_ne_top))
      refine ge_of_tendsto hlim_rhs (Eventually.of_forall fun m ↦ ?_)
      refine hgt _ (ENNReal.lt_add_right hEinf_ne_top ?_)
      exact ENNReal.inv_ne_zero.mpr
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top m, ENNReal.one_ne_top⟩)
    -- Therefore `g '' B ⊆ closedBall (g c) ρ_c.toReal`.
    have hsub : g '' B ⊆ closedBall (g c) ρ_c.toReal := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall, dist_eq_norm]
      have hle := hdist_le x hx
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hρ_ne_top] at hle
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    have hvol_le : volume (g '' B) ≤ ρ_c ^ 2 * πe := by
      calc volume (g '' B) ≤ volume (closedBall (g c) ρ_c.toReal) := measure_mono hsub
        _ = (ENNReal.ofReal ρ_c.toReal) ^ 2 * πe := Complex.volume_closedBall (g c) ρ_c.toReal
        _ = ρ_c ^ 2 * πe := by rw [ENNReal.ofReal_toReal hρ_ne_top]
    have hsq_le : ρ_c ^ 2 ≤ 2 * a ^ 2 + 2 * (b * (Einf B) ^ (1 / (p : ℝ))) ^ 2 := by
      -- Prove `(x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2` directly via `ENNReal.toReal` since finite.
      set cE : ℝ≥0∞ := b * (Einf B) ^ (1 / (p : ℝ))
      have hbE_ne_top : cE ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hEinf_ne_top)
      have ha_ne_top : a ≠ ⊤ := ENNReal.ofReal_ne_top
      have h_lhs_eq : ρ_c ^ 2 = ENNReal.ofReal ((a.toReal + cE.toReal) ^ 2) := by
        rw [ENNReal.ofReal_pow (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
          ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal ha_ne_top, ENNReal.ofReal_toReal hbE_ne_top]
      have h_rhs_eq : 2 * a ^ 2 + 2 * cE ^ 2 =
          ENNReal.ofReal (2 * a.toReal ^ 2 + 2 * cE.toReal ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal ha_ne_top, ENNReal.ofReal_toReal hbE_ne_top]
        norm_num
      rw [h_lhs_eq, h_rhs_eq]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a.toReal - cE.toReal)])
    have hvol_B : volume B = a ^ 2 * πe := Complex.volume_ball c r
    have hterm1 : 2 * a ^ 2 * πe = 2 * volume B := by rw [hvol_B]; ring
    have hterm2 : 2 * (b * (Einf B) ^ (1 / (p : ℝ))) ^ 2 * πe =
        K_M * (volume B) ^ (1 - 2 / (p : ℝ)) * (Einf B) ^ (2 / (p : ℝ)) := by
      have hb_eq : b = ENNReal.ofReal C_M * a ^ (1 - 2 / (p : ℝ)) := by
        dsimp only [b, a]
        rw [ENNReal.ofReal_mul hCM_pos.le, ENNReal.ofReal_rpow_of_pos hr]
      have hpow2_a : (a ^ (1 - 2 / (p : ℝ))) ^ 2 = (a ^ 2) ^ (1 - 2 / (p : ℝ)) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 1; ring
      have hpow2_E : ((Einf B) ^ (1 / (p : ℝ))) ^ 2 = (Einf B) ^ (2 / (p : ℝ)) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1; push_cast; ring
      have hπ_split : πe ^ (2 / (p : ℝ)) * πe ^ (1 - 2 / (p : ℝ)) = πe := by
        rw [← ENNReal.rpow_add _ _ hπ_pos.ne' hπ_ne_top]
        have : 2 / (p : ℝ) + (1 - 2 / (p : ℝ)) = 1 := by ring
        rw [this, ENNReal.rpow_one]
      have hvol_rpow : (volume B) ^ (1 - 2 / (p : ℝ)) =
          (a ^ 2) ^ (1 - 2 / (p : ℝ)) * πe ^ (1 - 2 / (p : ℝ)) := by
        rw [hvol_B, ENNReal.mul_rpow_of_nonneg _ _ hα_pos.le]
      rw [hb_eq, mul_pow, mul_pow, hpow2_a, hpow2_E, hvol_rpow]
      dsimp only [K_M]
      calc 2 * ((ENNReal.ofReal C_M) ^ 2 * (a ^ 2) ^ (1 - 2 / (p : ℝ)) *
              (Einf B) ^ (2 / (p : ℝ))) * πe
          = 2 * (ENNReal.ofReal C_M) ^ 2 * πe *
              (a ^ 2) ^ (1 - 2 / (p : ℝ)) * (Einf B) ^ (2 / (p : ℝ)) := by ring
        _ = 2 * (ENNReal.ofReal C_M) ^ 2 * (πe ^ (2 / (p : ℝ)) * πe ^ (1 - 2 / (p : ℝ))) *
              (a ^ 2) ^ (1 - 2 / (p : ℝ)) * (Einf B) ^ (2 / (p : ℝ)) := by rw [hπ_split]
        _ = 2 * (ENNReal.ofReal C_M) ^ 2 * πe ^ (2 / (p : ℝ)) *
              ((a ^ 2) ^ (1 - 2 / (p : ℝ)) * πe ^ (1 - 2 / (p : ℝ))) *
              (Einf B) ^ (2 / (p : ℝ)) := by ring
    calc volume (g '' B) ≤ ρ_c ^ 2 * πe := hvol_le
      _ ≤ (2 * a ^ 2 + 2 * (b * (Einf B) ^ (1 / (p : ℝ))) ^ 2) * πe := mul_le_mul_left hsq_le πe
      _ = 2 * a ^ 2 * πe + 2 * (b * (Einf B) ^ (1 / (p : ℝ))) ^ 2 * πe := add_mul _ _ _
      _ = 2 * volume B + K_M * (volume B) ^ (1 - 2 / (p : ℝ)) * (Einf B) ^ (2 / (p : ℝ)) := by
          rw [hterm1, hterm2]
  -- Besicovitch covering argument for any `δ > 0`.
  obtain ⟨N, τ, hτ, hN_empty⟩ := HasBesicovitchCovering.no_satelliteConfig (α := ℂ)
  have hle_delta : ∀ δ : ℝ≥0∞, 0 < δ →
      volume (g '' S) ≤
        (N : ℝ≥0∞) * (2 * δ + K_M * δ ^ (1 - 2 / (p : ℝ)) * (ENNReal.ofReal C_D) ^ (2 : ℝ)) := by
    intro δ hδ
    obtain ⟨U, hSU, hU_open, hU_lt⟩ := S.exists_isOpen_lt_of_lt δ (by rwa [hS])
    have hex_r : ∀ x : S, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ closedBall x.val r ⊆ U := fun x ↦ by
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open x.val (hSU x.property)
      refine ⟨min (r₀ / 2) 1, lt_min (half_pos hr₀_pos) zero_lt_one, min_le_right _ _, ?_⟩
      exact (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos))).trans
        hr₀_sub
    choose rad hrad_pos hrad_le hrad_sub using hex_r
    let q : Besicovitch.BallPackage S ℂ :=
      { c := fun x ↦ x.val
        r := rad
        rpos := hrad_pos
        r_bound := 1
        r_le := hrad_le }
    obtain ⟨s, hs_disj, hs_cov⟩ := Besicovitch.exist_disjoint_covering_families hτ hN_empty q
    have hS_cov : S ⊆ ⋃ i : Fin N, ⋃ x ∈ s i, ball x.val (rad x) := by
      have hrange : Set.range q.c = S := Subtype.range_coe
      simpa only [hrange, q] using hs_cov
    have hcolor_le : ∀ i : Fin N,
        volume (g '' ⋃ x ∈ s i, ball x.val (rad x)) ≤
          2 * δ + K_M * δ ^ (1 - 2 / (p : ℝ)) * (ENNReal.ofReal C_D) ^ (2 : ℝ) := by
      intro i
      have hdisj_open : (s i).PairwiseDisjoint (fun x : S ↦ ball x.val (rad x)) :=
        (hs_disj i).mono fun x ↦ ball_subset_closedBall
      have hcount : (s i).Countable :=
        hdisj_open.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
          (fun x _ ↦ ⟨x.val, mem_ball_self (hrad_pos x)⟩)
      have hsub_union :
          volume (g '' ⋃ x ∈ s i, ball x.val (rad x)) ≤
            ∑' x : s i, volume (g '' ball x.val.val (rad x.val)) := by
        have h1 : (⋃ x ∈ s i, ball x.val (rad x)) = ⋃ x : s i, ball x.val.val (rad x.val) := by
          ext z; simp
        rw [h1, Set.image_iUnion]
        have := hcount.to_subtype
        exact measure_iUnion_le _
      refine hsub_union.trans ?_
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      let B : s i → Set ℂ := fun x ↦ ball x.val.val (rad x.val)
      have hF_disj : (F : Set (s i)).PairwiseDisjoint B := fun x _ y _ hxy ↦
        hdisj_open x.property y.property (Subtype.coe_ne_coe.mpr hxy)
      have hF_meas : ∀ x ∈ F, MeasurableSet (B x) := fun _ _ ↦ isOpen_ball.measurableSet
      have hF_sub_U : (⋃ x ∈ F, B x) ⊆ U :=
        iUnion₂_subset fun x _ ↦ ball_subset_closedBall.trans (hrad_sub x.val)
      have hsum_vol : ∑ x ∈ F, volume (B x) ≤ δ := by
        rw [← measure_biUnion_finset hF_disj hF_meas]
        exact (measure_mono hF_sub_U).trans hU_lt.le
      have hsum_E : ∑ x ∈ F, Einf (B x) ≤ (ENNReal.ofReal C_D) ^ (p : ℝ) := by
        refine (ENNReal.sum_liminf_le_liminf_sum F (fun x n ↦ En n (B x))).trans ?_
        refine liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ ?_
        obtain ⟨n, hn⟩ := hb.exists
        refine hn.trans ?_
        have hsum_En : ∑ x ∈ F, En n (B x) = En n (⋃ x ∈ F, B x) := by
          dsimp only [En]
          exact (lintegral_biUnion_finset hF_disj (fun x hx ↦ hF_meas x hx) _).symm
        rw [hsum_En]
        exact hEn_le_global n _
      -- Apply Hölder's inequality on `F` with conjugate exponents `p / (p - 2)` and `p / 2`.
      have hpq : Real.HolderConjugate ((p : ℝ) / ((p : ℝ) - 2)) ((p : ℝ) / 2) :=
        { inv_add_inv_eq_inv := by
            have hp2_ne : (p : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr hp_gt2.ne'
            field_simp [hp_pos.ne', hp2_ne]
            ring
          left_pos := div_pos hp_pos (sub_pos.mpr hp_gt2)
          right_pos := div_pos hp_pos zero_lt_two }
      have hholder := ENNReal.inner_le_Lp_mul_Lq F
        (fun x ↦ (volume (B x)) ^ (1 - 2 / (p : ℝ)))
        (fun x ↦ (Einf (B x)) ^ (2 / (p : ℝ))) hpq
      have hleft_exp : (1 - 2 / (p : ℝ)) * ((p : ℝ) / ((p : ℝ) - 2)) = 1 := by
        have hp2_ne : (p : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr hp_gt2.ne'
        field_simp [hp_pos.ne', hp2_ne]
      have hright_exp : (2 / (p : ℝ)) * ((p : ℝ) / 2) = 1 := by
        field_simp [hp_pos.ne']
      have h1div_left : 1 / ((p : ℝ) / ((p : ℝ) - 2)) = 1 - 2 / (p : ℝ) := by
        have hp2_ne : (p : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr hp_gt2.ne'
        field_simp [hp_pos.ne', hp2_ne]
      have h1div_right : 1 / ((p : ℝ) / 2) = 2 / (p : ℝ) := by
        field_simp [hp_pos.ne']
      have hholder' : ∑ x ∈ F, (volume (B x)) ^ (1 - 2 / (p : ℝ)) * (Einf (B x)) ^ (2 / (p : ℝ)) ≤
          (∑ x ∈ F, volume (B x)) ^ (1 - 2 / (p : ℝ)) * (∑ x ∈ F, Einf (B x)) ^ (2 / (p : ℝ)) := by
        refine hholder.trans_eq ?_
        rw [h1div_left, h1div_right]
        congr 2
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← ENNReal.rpow_mul, hleft_exp, ENNReal.rpow_one]
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← ENNReal.rpow_mul, hright_exp, ENNReal.rpow_one]
      have hCD_pow : ((ENNReal.ofReal C_D) ^ (p : ℝ)) ^ (2 / (p : ℝ)) =
          (ENNReal.ofReal C_D) ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_mul]
        congr 1; field_simp [hp_pos.ne']
      calc ∑ x ∈ F, volume (g '' B x)
          ≤ ∑ x ∈ F, (2 * volume (B x) +
              K_M * (volume (B x)) ^ (1 - 2 / (p : ℝ)) * (Einf (B x)) ^ (2 / (p : ℝ))) :=
            Finset.sum_le_sum fun x _ ↦ hball_meas x.val.val (hrad_pos x.val)
        _ = 2 * (∑ x ∈ F, volume (B x)) +
              K_M * ∑ x ∈ F, (volume (B x)) ^ (1 - 2 / (p : ℝ)) * (Einf (B x)) ^ (2 / (p : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            simp_rw [mul_assoc, ← Finset.mul_sum]
        _ ≤ 2 * δ + K_M *
              (δ ^ (1 - 2 / (p : ℝ)) * ((ENNReal.ofReal C_D) ^ (p : ℝ)) ^ (2 / (p : ℝ))) := by
            refine add_le_add (mul_le_mul_right hsum_vol 2) (mul_le_mul_right ?_ K_M)
            exact hholder'.trans (mul_le_mul'
              (ENNReal.rpow_le_rpow hsum_vol hα_pos.le)
              (ENNReal.rpow_le_rpow hsum_E (by positivity)))
        _ = 2 * δ + K_M * δ ^ (1 - 2 / (p : ℝ)) * (ENNReal.ofReal C_D) ^ (2 : ℝ) := by
            rw [hCD_pow]; ring
    calc volume (g '' S)
        ≤ volume (g '' ⋃ i : Fin N, ⋃ x ∈ s i, ball x.val (rad x)) :=
          measure_mono (Set.image_mono hS_cov)
      _ = volume (⋃ i : Fin N, g '' ⋃ x ∈ s i, ball x.val (rad x)) := by rw [Set.image_iUnion]
      _ ≤ ∑ i : Fin N, volume (g '' ⋃ x ∈ s i, ball x.val (rad x)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin N, (2 * δ + K_M * δ ^ (1 - 2 / (p : ℝ)) * (ENNReal.ofReal C_D) ^ (2 : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hcolor_le i
      _ = (N : ℝ≥0∞) * (2 * δ + K_M * δ ^ (1 - 2 / (p : ℝ)) * (ENNReal.ofReal C_D) ^ (2 : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Let `δ_m = (m + 1)⁻¹ → 0` to conclude `volume (g '' S) = 0`.
  have hδ_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have hreal : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1),
      ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  have hrhs_lim : Tendsto (fun m : ℕ ↦ (N : ℝ≥0∞) *
      (2 * ((m : ℝ≥0∞) + 1)⁻¹ +
        K_M * (((m : ℝ≥0∞) + 1)⁻¹) ^ (1 - 2 / (p : ℝ)) * (ENNReal.ofReal C_D) ^ (2 : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 2 * ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hδ_lim (Or.inr (by simp))
    have h2_pow : Tendsto (fun m : ℕ ↦ (((m : ℝ≥0∞) + 1)⁻¹) ^ (1 - 2 / (p : ℝ))) atTop (𝓝 0) := by
      have h :=
        (ENNReal.continuous_rpow_const (y := 1 - 2 / (p : ℝ))).continuousAt.tendsto.comp hδ_lim
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hα_pos] using h
    have h2_mul : Tendsto (fun m : ℕ ↦ K_M * (((m : ℝ≥0∞) + 1)⁻¹) ^ (1 - 2 / (p : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h2_pow (Or.inr hKM_ne_top)
    have h2 : Tendsto (fun m : ℕ ↦ K_M * (((m : ℝ≥0∞) + 1)⁻¹) ^ (1 - 2 / (p : ℝ)) *
        (ENNReal.ofReal C_D) ^ (2 : ℝ)) atTop (𝓝 0) := by
      have hCD2_ne_top : (ENNReal.ofReal C_D) ^ (2 : ℝ) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const h2_mul (Or.inr hCD2_ne_top)
    have hsum : Tendsto (fun m : ℕ ↦ 2 * ((m : ℝ≥0∞) + 1)⁻¹ +
        K_M * (((m : ℝ≥0∞) + 1)⁻¹) ^ (1 - 2 / (p : ℝ)) * (ENNReal.ofReal C_D) ^ (2 : ℝ))
        atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hsum (Or.inr (ENNReal.natCast_ne_top N))
  have hle_zero : volume (g '' S) ≤ 0 := by
    refine ge_of_tendsto hrhs_lim (Eventually.of_forall fun m ↦ ?_)
    refine hle_delta ((m : ℝ≥0∞) + 1)⁻¹ (ENNReal.inv_pos.mpr ?_)
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top m, ENNReal.one_ne_top⟩
  exact nonpos_iff_eq_zero.mp hle_zero

/-! ### Section 5: Almost-everywhere positive Jacobian via Sard + Lusin `(N)` -/

/-- For a principal Beltrami homeomorphism `ρ` whose inverse satisfies Lusin `(N)`, the complex
Jacobian `complexJacobian ρ z` is strictly positive almost everywhere on `ℂ`. -/
private theorem ae_complexJacobian_pos_of_lusin {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hk1 : k < 1) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hdiff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (ρ : ℂ → ℂ) z)
    (hbel : ∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar ρ z = μ z * planarWirtingerDeriv ρ z)
    (hlusin : ∀ {S : Set ℂ}, volume S = 0 → volume (ρ.symm '' S) = 0) :
    ∀ᵐ z : ℂ ∂volume, 0 < complexJacobian ρ z := by
  let Z : Set ℂ := {z : ℂ | DifferentiableAt ℝ (ρ : ℂ → ℂ) z ∧ (fderiv ℝ (ρ : ℂ → ℂ) z).det = 0}
  have hvol_img : volume ((ρ : ℂ → ℂ) '' Z) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z hz ↦ hz.1.hasFDerivAt.hasFDerivWithinAt) (fun z hz ↦ hz.2)
  have hZ_sub : Z ⊆ ρ.symm '' ((ρ : ℂ → ℂ) '' Z) := fun z hz ↦
    ⟨ρ z, ⟨z, hz, rfl⟩, ρ.symm_apply_apply z⟩
  have hvol_Z : volume Z = 0 := measure_mono_null hZ_sub (hlusin hvol_img)
  have hnot_Z : ∀ᵐ z : ℂ ∂volume, z ∉ Z := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hvol_Z
  filter_upwards [hdiff, hbel, hμk, hnot_Z] with z hdz hbz hkz hnz
  have hdet_ne : (fderiv ℝ (ρ : ℂ → ℂ) z).det ≠ 0 := fun h0 ↦ hnz ⟨hdz, h0⟩
  have hjac_ne : complexJacobian ρ z ≠ 0 := by
    rwa [← det_fderiv_eq_complexJacobian_smooth (ρ : ℂ → ℂ) z]
  have hjac_nn : 0 ≤ complexJacobian ρ z := by
    rw [complexJacobian_apply, hbz, norm_mul, mul_pow]
    have hμsq : ‖μ z‖ ^ 2 ≤ 1 := by
      have hlt : ‖μ z‖ < 1 := hkz.trans_lt hk1
      nlinarith [norm_nonneg (μ z)]
    nlinarith [sq_nonneg ‖planarWirtingerDeriv ρ z‖]
  exact lt_of_le_of_ne hjac_nn hjac_ne.symm

/-! ### Section 6: Assembly of existence and uniqueness -/

/-- Existence and uniqueness for a fixed Riesz–Thorin exponent `p > 2` with `k * ‖B_p‖ < 1`. -/
private theorem ahlforsBers_of_exponent {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p)
    (hk : IsBeltramiCoeff k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃! ρ : ℂ ≃ₜ ℂ,
      IsQuasiconformalHomeomorphOn (maximalDilatation k) ρ Set.univ Set.univ ∧
      (∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar ρ z = μ z * planarWirtingerDeriv ρ z) ∧
      DifferentiableOn ℂ ρ (tsupport μ)ᶜ ∧
      Tendsto (fun z : ℂ ↦ ρ z - z) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨ρ, C_D, gs, hρ_coe, _, hgs_cd, hgs_grad, hgs_lim⟩ :=
    exists_homeomorph_and_inv_approx hp2 hk.1 hk.2 hμm hμc hμk hcontr
  have hρ_acl : IsACLOn Set.univ (ρ : ℂ → ℂ) := by
    rw [hρ_coe]; exact isACLOn_principalBeltramiMap hp2 hk.1 hμm hμc hμk hcontr
  have hρ_l2loc :
      LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2) Set.univ volume := by
    rw [hρ_coe]
    exact locallyIntegrableOn_norm_fderiv_sq_principalBeltramiMap hp2 hk.1 hμm hμc hμk hcontr
  have hρ_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (ρ : ℂ → ℂ) z := by
    rw [hρ_coe]; exact ae_differentiableAt_principalBeltramiMap hp2 hk.1 hμm hμc hμk hcontr
  have hρ_bel : ∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar ρ z = μ z * planarWirtingerDeriv ρ z := by
    rw [hρ_coe]; exact ae_beltrami_principalBeltramiMap hp2 hk.1 hμm hμc hμk hcontr
  have hρ_hol : DifferentiableOn ℂ (ρ : ℂ → ℂ) (tsupport μ)ᶜ := by
    rw [hρ_coe]
    exact differentiableOn_principalBeltramiMap_compl_tsupport hp2 hk.1 hμm hμc hμk hcontr
  have hρ_lim : Tendsto (fun z : ℂ ↦ ρ z - z) (cocompact ℂ) (𝓝 0) := by
    rw [hρ_coe]; exact tendsto_principalBeltramiMap_sub_id_cocompact hp2 hk.1 hμm hμc hμk hcontr
  have hρ_jac : ∀ᵐ z : ℂ ∂volume, 0 < complexJacobian ρ z :=
    ae_complexJacobian_pos_of_lusin hk.2 hμk hρ_diff hρ_bel fun {S} hS ↦
      measure_image_eq_zero_of_unif_W1p hp2 hgs_cd hgs_grad hgs_lim hS
  have hρ_dist : ∀ᵐ z : ℂ ∂volume,
      ‖planarWirtingerDerivBar ρ z‖ ≤
        beltramiEccentricity (maximalDilatation k) * ‖planarWirtingerDeriv ρ z‖ := by
    rw [beltramiEccentricity_maximalDilatation hk.2]
    filter_upwards [hρ_bel, hμk] with z hbz hkz
    rw [hbz, norm_mul]
    exact mul_le_mul_of_nonneg_right hkz (norm_nonneg _)
  have hρ_qc : IsQuasiconformalHomeomorphOn (maximalDilatation k) ρ Set.univ Set.univ := by
    rw [isQuasiconformalHomeomorphOn_iff, Measure.restrict_univ]
    refine ⟨one_le_maximalDilatation hk, ?_, hρ_acl, hρ_l2loc, hρ_diff, hρ_jac, hρ_dist⟩
    exact ⟨(Homeomorph.Set.univ ℂ).trans (ρ.trans (Homeomorph.Set.univ ℂ).symm), fun _ ↦ rfl⟩
  refine ⟨ρ, ⟨hρ_qc, hρ_bel, hρ_hol, hρ_lim⟩, ?_⟩
  rintro ρ' ⟨hqc', hbel', hhol', hlim'⟩
  -- Uniqueness via `eq_zero_of_compactBeltrami_vanishing` on `u = ρ' - ρ`.
  let u : ℂ → ℂ := fun z ↦ ρ' z - ρ z
  have hu_cont : Continuous u := ρ'.continuous.sub ρ.continuous
  have hρ_neg_acl : IsACLOn Set.univ (fun z ↦ -(ρ z)) :=
    isACLOn_comp_left_contDiffOn hρ_acl ρ.continuous.continuousOn (mapsTo_univ _ _)
      contDiff_neg.contDiffOn isOpen_univ
  have hu_acl : IsACLOn Set.univ u :=
    (hqc'.isACLOn.add hρ_neg_acl).congr fun z _ ↦ (sub_eq_add_neg (ρ' z) (ρ z)).symm
  have hρ'_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (ρ' : ℂ → ℂ) z := by
    simpa only [Measure.restrict_univ] using hqc'.ae_differentiableAt
  have hu_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ u z := by
    filter_upwards [hρ'_diff, hρ_diff] with z h1 h2
    exact h1.sub h2
  have hu_l2loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) Set.univ volume := by
    rw [locallyIntegrableOn_univ]
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    have hK1 : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ' : ℂ → ℂ) z‖ ^ 2) K volume :=
      hqc'.locallyIntegrableOn.integrableOn_compact_subset (subset_univ K) hK
    have hK2 : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2) K volume :=
      hρ_l2loc.integrableOn_compact_subset (subset_univ K) hK
    have hdom : IntegrableOn
        (fun z : ℂ ↦ 2 * ‖fderiv ℝ (ρ' : ℂ → ℂ) z‖ ^ 2 + 2 * ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2)
        K volume := (hK1.const_mul 2).add (hK2.const_mul 2)
    have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) (volume.restrict K) :=
      ((measurable_fderiv ℝ u).norm.pow_const 2).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_of_ae hρ'_diff, ae_restrict_of_ae hρ_diff] with z h1 h2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hfd : fderiv ℝ u z = fderiv ℝ (ρ' : ℂ → ℂ) z - fderiv ℝ (ρ : ℂ → ℂ) z :=
      (h1.hasFDerivAt.sub h2.hasFDerivAt).fderiv
    rw [hfd]
    have htri : ‖fderiv ℝ (ρ' : ℂ → ℂ) z - fderiv ℝ (ρ : ℂ → ℂ) z‖ ≤
        ‖fderiv ℝ (ρ' : ℂ → ℂ) z‖ + ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ := norm_sub_le _ _
    have hsq : ‖fderiv ℝ (ρ' : ℂ → ℂ) z - fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2 ≤
        (‖fderiv ℝ (ρ' : ℂ → ℂ) z‖ + ‖fderiv ℝ (ρ : ℂ → ℂ) z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖fderiv ℝ (ρ' : ℂ → ℂ) z‖ - ‖fderiv ℝ (ρ : ℂ → ℂ) z‖)]
  have hu_bel : ∀ᵐ z : ℂ ∂volume,
      planarWirtingerDerivBar u z = μ z * planarWirtingerDeriv u z := by
    filter_upwards [hρ'_diff, hρ_diff, hbel', hρ_bel] with z h1 h2 hb1 hb2
    have hfd : fderiv ℝ u z = fderiv ℝ (ρ' : ℂ → ℂ) z - fderiv ℝ (ρ : ℂ → ℂ) z :=
      (h1.hasFDerivAt.sub h2.hasFDerivAt).fderiv
    have hd : planarWirtingerDeriv u z =
        planarWirtingerDeriv ρ' z - planarWirtingerDeriv ρ z := by
      simp only [planarWirtingerDeriv_eq_fderiv, hfd, sub_apply]; ring
    have hdb : planarWirtingerDerivBar u z =
        planarWirtingerDerivBar ρ' z - planarWirtingerDerivBar ρ z := by
      simp only [planarWirtingerDerivBar_eq_fderiv, hfd, sub_apply]; ring
    rw [hd, hdb, hb1, hb2]
    ring
  have hu_hol : DifferentiableOn ℂ u (tsupport μ)ᶜ := hhol'.sub hρ_hol
  have hu_lim : Tendsto u (cocompact ℂ) (𝓝 0) := by
    have hsub := hlim'.sub hρ_lim
    rw [sub_self] at hsub
    refine hsub.congr fun z ↦ ?_
    change (ρ' z - z) - (ρ z - z) = ρ' z - ρ z
    ring
  have hu_zero : ∀ z : ℂ, u z = 0 :=
    eq_zero_of_compactBeltrami_vanishing hk hμc hμk
      hu_cont hu_acl hu_diff hu_l2loc hu_bel hu_hol hu_lim
  exact Homeomorph.ext fun z ↦ sub_eq_zero.mp (hu_zero z)

/-- **Ahlfors–Bers–Bojarski measurable Riemann mapping theorem** (data form): for every compactly
supported measurable Beltrami coefficient `μ : ℂ → ℂ` with `‖μ z‖ ≤ k < 1` a.e., there exists a
unique global homeomorphism `ρ : ℂ ≃ₜ ℂ` that is `maximalDilatation k`-quasiconformal on `ℂ`,
solves `∂_{\bar z} ρ = μ * ∂_z ρ` a.e., is holomorphic off `tsupport μ`, and satisfies
`lim_{z → ∞} (ρ z - z) = 0`. -/
public theorem existsUnique_compactBeltramiSolution_data {k : ℝ} {μ : ℂ → ℂ}
    (hk : IsBeltramiCoeff k) (hμm : AEStronglyMeasurable μ volume)
    (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) :
    ∃! ρ : ℂ ≃ₜ ℂ,
      IsQuasiconformalHomeomorphOn (maximalDilatation k) ρ Set.univ Set.univ ∧
      (∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar ρ z = μ z * planarWirtingerDeriv ρ z) ∧
      DifferentiableOn ℂ ρ (tsupport μ)ᶜ ∧
      Tendsto (fun z : ℂ ↦ ρ z - z) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨p, hp2, hcontr⟩ := exists_two_lt_mul_norm_beurlingLp_lt_one hk.1 hk.2
  exact @ahlforsBers_of_exponent k μ p ⟨one_le_coe_of_two_lt hp2⟩ hp2 hk hμm hμc hμk
    (@hcontr ⟨one_le_coe_of_two_lt hp2⟩)

end Complex
