/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Analysis.Variational.MoscoConvergence

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Finite-Dimensional `Γ`-Convergence of Moreau Envelopes and Quadratic Infimal Convolutions

In finite-dimensional real normed spaces, `Γ`-convergence (`TauCeti.TendstoGamma`) of proper,
lower semicontinuous, convex functionals automatically furnishes a uniform affine radial lower
bound `-c₀ - c₁ ‖y‖ ≤ F n y`, upgrading `Γ`-convergence to Mosco convergence
(`TauCeti.TendstoMosco`) and yielding Attouch-type stability of Moreau–Yosida envelopes, proximal
maps, and infimal convolutions with `‖·‖² / 2`. Conversely, on the infinite-dimensional Hilbert
space `ℓ²(ℕ)`, `Γ`-convergence does not imply `Γ`-convergence of infimal convolutions with
`‖·‖² / 2`.

## Main declarations

* `TauCeti.TendstoGamma.exists_radial_minorant_of_finiteDimensional`: uniform radial affine minorant
  for a `Γ`-convergent sequence of proper, lower semicontinuous, convex functionals in finite
  dimension.
* `TauCeti.TendstoGamma.tendsto_moreauEnvelope_of_finiteDimensional`,
  `TauCeti.TendstoGamma.tendsto_moreauYosida_of_finiteDimensional`,
  `TauCeti.TendstoGamma.tendsto_proximalMap_of_finiteDimensional`: pointwise convergence of Moreau
  envelopes and proximal maps under finite-dimensional `Γ`-convergence.
* `TauCeti.TendstoGamma.moreauYosida_of_finiteDimensional`: `Γ`-convergence of Moreau–Yosida
  regularizations `moreauYosida (F n) τ →^Γ moreauYosida f τ` for `0 < τ`.
* `TauCeti.TendstoGamma.infimalConv_half_norm_sq_of_finiteDimensional`: `Γ`-convergence of
  `F n □ (‖·‖² / 2)` to `f □ (‖·‖² / 2)` in finite-dimensional inner product spaces.
* `VariationalAnalysis.exists_nontrivial_gamma_infimalConv_half_norm_sq_witness` and
  `VariationalAnalysis.tendstoGamma_and_not_tendstoGamma_infimalConv_lp_two`: positive
  finite-dimensional witness and `ℓ²(ℕ)` infinite-dimensional sharpness counterexample.

## References

* Alberto De Marchi, Dominique Orban, *Envelopt: Constrained Convex Composite Optimization*,
  arXiv:2609.29521 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.TendstoGamma

/-! ### Uniform radial minorant from finite-dimensional `Γ`-convergence -/

section RadialMinorant

private def subseqFrom (k_of : ℕ → ℕ) : ℕ → ℕ
  | 0 => k_of 0
  | m + 1 => k_of (max (subseqFrom k_of m + 1) (m + 1))

private def subseqArg (k_of : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (subseqFrom k_of m + 1) (m + 1)

private lemma subseqFrom_eq (k_of : ℕ → ℕ) (m : ℕ) :
    subseqFrom k_of m = k_of (subseqArg k_of m) := by
  cases m <;> rfl

private lemma subseqArg_le (k_of : ℕ → ℕ) (m : ℕ) : m ≤ subseqArg k_of m := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m => exact le_max_right _ _

private lemma strictMono_subseqFrom {k_of : ℕ → ℕ} (hk : ∀ m, m ≤ k_of m) :
    StrictMono (subseqFrom k_of) :=
  strictMono_nat_of_lt_succ fun m ↦
    (Nat.lt_of_succ_le (le_max_left (subseqFrom k_of m + 1) (m + 1))).trans_le
      (hk (max (subseqFrom k_of m + 1) (m + 1)))

private lemma convex_epigraph_add_continuous_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → EReal}
    (hF : Convex ℝ {p : E × ℝ | F p.1 ≤ p.2}) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {p : E × ℝ | F p.1 + ((ℓ p.1 + c : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have h1 : F p₁.1 ≤ ((p₁.2 - (ℓ p₁.1 + c) : ℝ) : EReal) := by
    have hs := add_le_add hp₁
      (le_rfl : ((-(ℓ p₁.1 + c) : ℝ) : EReal) ≤ ((-(ℓ p₁.1 + c) : ℝ) : EReal))
    simpa [add_assoc, ← EReal.coe_add, sub_eq_add_neg] using hs
  have h2 : F p₂.1 ≤ ((p₂.2 - (ℓ p₂.1 + c) : ℝ) : EReal) := by
    have hs := add_le_add hp₂
      (le_rfl : ((-(ℓ p₂.1 + c) : ℝ) : EReal) ≤ ((-(ℓ p₂.1 + c) : ℝ) : EReal))
    simpa [add_assoc, ← EReal.coe_add, sub_eq_add_neg] using hs
  have hc := hF (x := (p₁.1, p₁.2 - (ℓ p₁.1 + c))) (y := (p₂.1, p₂.2 - (ℓ p₂.1 + c))) h1 h2 ha hb
    hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  have hlin : a * (p₁.2 - (ℓ p₁.1 + c)) + b * (p₂.2 - (ℓ p₂.1 + c)) =
      (a * p₁.2 + b * p₂.2) - (ℓ (a • p₁.1 + b • p₂.1) + c) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -c * hab
  rw [hlin] at hc
  have hs := add_le_add hc (le_rfl : ((ℓ (a • p₁.1 + b • p₂.1) + c : ℝ) : EReal) ≤
    ((ℓ (a • p₁.1 + b • p₂.1) + c : ℝ) : EReal))
  rw [← EReal.coe_add, sub_add_cancel] at hs
  exact hs

private lemma exists_radial_minorant_tail_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : ℕ → E → EReal} {g : E → EReal}
    (hG : TendstoGamma G g) (hg_prop : IsProper g) (hg_nonneg : ∀ y, (0 : EReal) ≤ g y)
    (hG_conv : ∀ n, Convex ℝ {p : E × ℝ | G n p.1 ≤ p.2}) {x₀ : E} (hx₀ : g x₀ ≠ ⊤) :
    ∃ (N : ℕ) (M : ℕ), ∀ n ≥ N, ∀ y : E,
      ((-1 - (M : ℝ) * ‖y - x₀‖ : ℝ) : EReal) ≤ G n y := by
  by_contra! hnot
  have hstep : ∀ m : ℕ, ∃ k ≥ m, ∃ y : E,
      G k y < ((-1 - (m : ℝ) * ‖y - x₀‖ : ℝ) : EReal) := fun m ↦ hnot m m
  choose! k_of hk_ge y_of hy_lt using hstep
  let φ : ℕ → ℕ := subseqFrom k_of
  have hφ_strict : StrictMono φ := strictMono_subseqFrom hk_ge
  let y : ℕ → E := fun m ↦ y_of (subseqArg k_of m)
  have hy_bound (m : ℕ) : G (φ m) (y m) < ((-1 - (m : ℝ) * ‖y m - x₀‖ : ℝ) : EReal) := by
    refine (subseqFrom_eq k_of m ▸ hy_lt (subseqArg k_of m)).trans_le (EReal.coe_le_coe_iff.2 ?_)
    have hm : (m : ℝ) ≤ (subseqArg k_of m : ℝ) := Nat.cast_le.2 (subseqArg_le k_of m)
    nlinarith [norm_nonneg (y m - x₀)]
  obtain ⟨u, hu_lim, hu_sup⟩ := hG.exists_tendsto_limsup_le x₀
  set R₀ : ℝ := (g x₀).toReal + 1
  have hg_lt : g x₀ < (R₀ : EReal) := by
    rw [← EReal.coe_toReal hx₀ (hg_prop.ne_bot x₀), EReal.coe_lt_coe_iff]
    dsimp only [R₀]; linarith
  have hev_u : ∀ᶠ n in atTop, G n (u n) < (R₀ : EReal) :=
    eventually_lt_of_limsup_lt (hu_sup.trans_lt hg_lt)
  have hev_ball : ∀ᶠ n in atTop, ‖u n - x₀‖ ≤ 1 / 2 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hu_lim).eventually
      (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
      |>.mono fun n hn ↦ by simpa [dist_zero_right] using hn
  have hG_sub := hG.comp hφ_strict.tendsto_atTop
  by_cases hfreq : ∃ᶠ m in atTop, ‖y m - x₀‖ ≤ 1
  · obtain ⟨σ, hσ_mono, hσ_le⟩ := extraction_of_frequently_atTop hfreq
    have hcomp : IsCompact (closedBall x₀ 1) := isCompact_closedBall x₀ 1
    obtain ⟨z, _, τ, hτ_mono, hz_lim⟩ := hcomp.tendsto_subseq fun j ↦
      mem_closedBall.2 (by simpa [dist_eq_norm] using hσ_le j)
    have hliminf := (hG_sub.comp (hσ_mono.comp hτ_mono).tendsto_atTop).le_liminf hz_lim
    have hle_neg1 : liminf (fun j ↦ G (φ (σ (τ j))) (y (σ (τ j)))) atTop ≤ (-1 : EReal) := by
      refine (liminf_le_liminf (Eventually.of_forall fun j ↦ (hy_bound (σ (τ j))).le.trans ?_))
        |>.trans_eq (liminf_const _)
      rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      nlinarith [norm_nonneg (y (σ (τ j)) - x₀)]
    have hcontra := (hg_nonneg z).trans (hliminf.trans hle_neg1)
    exact not_lt_of_ge hcontra (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < 0))
  · rw [not_frequently] at hfreq
    have hbig : ∀ᶠ m in atTop, 1 < ‖y m - x₀‖ := hfreq.mono fun _ hm ↦ lt_of_not_ge hm
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
      ((hφ_strict.tendsto_atTop.eventually (hev_u.and hev_ball)).and hbig)
    let z : ℕ → E := fun j ↦
      let m := M₀ + j
      let t := 1 / ‖y m - x₀‖
      (1 - t) • u (φ m) + t • y m
    have hz_mem (j : ℕ) : z j ∈ closedBall x₀ (3 / 2) := by
      obtain ⟨⟨_, hball⟩, hgt⟩ := hM₀ (M₀ + j) (Nat.le_add_right M₀ j)
      set m := M₀ + j
      set t := 1 / ‖y m - x₀‖
      have ht_pos : 0 < t := one_div_pos.2 (zero_lt_one.trans hgt)
      have ht_le : t ≤ 1 := (div_le_one (zero_lt_one.trans hgt)).2 hgt.le
      have hdiff : z j - x₀ = (1 - t) • (u (φ m) - x₀) + t • (y m - x₀) := by
        dsimp only [z]; module
      rw [mem_closedBall, dist_eq_norm, hdiff]
      calc ‖(1 - t) • (u (φ m) - x₀) + t • (y m - x₀)‖
          ≤ ‖(1 - t) • (u (φ m) - x₀)‖ + ‖t • (y m - x₀)‖ := norm_add_le _ _
        _ = (1 - t) * ‖u (φ m) - x₀‖ + t * ‖y m - x₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht_le),
              Real.norm_of_nonneg ht_pos.le]
        _ ≤ 1 * (1 / 2) + 1 := by
            have hprod : t * ‖y m - x₀‖ = 1 := one_div_mul_cancel (zero_lt_one.trans hgt).ne'
            nlinarith [norm_nonneg (u (φ m) - x₀)]
        _ = 3 / 2 := by norm_num
    obtain ⟨zstar, _, τ, hτ_mono, hz_lim⟩ := (isCompact_closedBall x₀ (3 / 2)).tendsto_subseq hz_mem
    have hshift : Tendsto (fun j ↦ φ (M₀ + τ j)) atTop atTop := by
      have hadd : Tendsto (fun j ↦ M₀ + τ j) atTop atTop := by
        simpa only [Function.comp_def, Nat.add_comm] using
          (tendsto_add_atTop_nat M₀).comp hτ_mono.tendsto_atTop
      exact hφ_strict.tendsto_atTop.comp hadd
    have hliminf := (hG.comp hshift).le_liminf hz_lim
    have hz_val (j : ℕ) :
        G (φ (M₀ + j)) (z j) ≤ ((max R₀ 0 - ((M₀ + j : ℕ) : ℝ) : ℝ) : EReal) := by
      obtain ⟨⟨hu_lt, _⟩, hgt⟩ := hM₀ (M₀ + j) (Nat.le_add_right M₀ j)
      set m := M₀ + j
      set t := 1 / ‖y m - x₀‖
      have ht_pos : 0 < t := one_div_pos.2 (zero_lt_one.trans hgt)
      have ht_le : t ≤ 1 := (div_le_one (zero_lt_one.trans hgt)).2 hgt.le
      have hG_y : G (φ m) (y m) ≤ ((-1 - (m : ℝ) * ‖y m - x₀‖ : ℝ) : EReal) := (hy_bound m).le
      have hconv := hG_conv (φ m) (x := (u (φ m), R₀))
        (y := (y m, -1 - (m : ℝ) * ‖y m - x₀‖)) hu_lt.le hG_y (sub_nonneg.2 ht_le) ht_pos.le
        (sub_add_cancel 1 t)
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv
      refine hconv.trans (EReal.coe_le_coe_iff.2 ?_)
      have hprod : t * ‖y m - x₀‖ = 1 := one_div_mul_cancel (zero_lt_one.trans hgt).ne'
      have hlin : (1 - t) * R₀ + t * (-1 - (m : ℝ) * ‖y m - x₀‖) =
          (1 - t) * R₀ - t - (m : ℝ) := by
        calc (1 - t) * R₀ + t * (-1 - (m : ℝ) * ‖y m - x₀‖)
            = (1 - t) * R₀ - t - (m : ℝ) * (t * ‖y m - x₀‖) := by ring
          _ = (1 - t) * R₀ - t - (m : ℝ) := by rw [hprod, mul_one]
      have hR0 : (1 - t) * R₀ ≤ max R₀ 0 := by
        calc (1 - t) * R₀ ≤ (1 - t) * max R₀ 0 :=
              mul_le_mul_of_nonneg_left (le_max_left R₀ 0) (sub_nonneg.2 ht_le)
          _ ≤ 1 * max R₀ 0 := mul_le_mul_of_nonneg_right (by linarith) (le_max_right R₀ 0)
          _ = max R₀ 0 := one_mul _
      linarith
    have hbot : liminf (fun j ↦ G (φ (M₀ + τ j)) (z (τ j))) atTop ≤ (-1 : EReal) := by
      have hlt_real : ∀ᶠ j in atTop,
          max R₀ 0 - ((M₀ + τ j : ℕ) : ℝ) ≤ -1 := by
        obtain ⟨J, hJ⟩ := exists_nat_gt (max R₀ 0 + 1)
        refine eventually_atTop.2 ⟨J, fun j hj ↦ ?_⟩
        have hτj : J ≤ M₀ + τ j := hj.trans ((hτ_mono.id_le j).trans (Nat.le_add_left (τ j) M₀))
        have hτjR : (J : ℝ) ≤ ((M₀ + τ j : ℕ) : ℝ) := Nat.cast_le.2 hτj
        linarith
      have hlt_ereal : ∀ᶠ j in atTop, G (φ (M₀ + τ j)) (z (τ j)) ≤ (-1 : EReal) :=
        hlt_real.mono fun j hj ↦ (hz_val (τ j)).trans <| by
          rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]; exact hj
      exact (liminf_le_liminf hlt_ereal).trans_eq (liminf_const (-1 : EReal))
    have hcontra := (hg_nonneg zstar).trans (hliminf.trans hbot)
    exact not_lt_of_ge hcontra (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < 0))

/-- **Uniform radial affine minorant in finite dimension.** If `F n` and `f` are proper, lower
semicontinuous, and have convex real epigraphs on a finite-dimensional real normed space `E`, and
`F n →^Γ f`, then there exist constants `c₀, c₁ : ℝ` such that
`((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y` for all `n : ℕ` and `y : E`. -/
theorem exists_radial_minorant_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ → E → EReal} {f : E → EReal} (hG : TendstoGamma F f)
    (hF_prop : ∀ n, IsProper (F n)) (hf_prop : IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) :
    ∃ c₀ c₁ : ℝ, ∀ n y, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y := by
  obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
  have hlt : ((((f x₀).toReal - 1 : ℝ)) : EReal) < f x₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hf_prop.ne_bot x₀))
  obtain ⟨ℓ, c, hle, _⟩ := exists_affine_le_of_lt (hG.convex_epigraph hF_conv)
    hG.lowerSemicontinuous hf_prop.ne_bot hlt
  let G : ℕ → E → EReal := fun n y ↦ F n y + ((-(ℓ y + c) : ℝ) : EReal)
  let g : E → EReal := fun y ↦ f y + ((-(ℓ y + c) : ℝ) : EReal)
  have hcont : Continuous (fun y : E ↦ -(ℓ y + c)) := (ℓ.continuous.add continuous_const).neg
  have hGg : TendstoGamma G g := hG.add_continuous hcont
  have hg_prop : IsProper g :=
    isProper_iff.2 ⟨fun y ↦ EReal.add_ne_bot_iff.2 ⟨hf_prop.ne_bot y, EReal.coe_ne_bot _⟩,
      x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩
  have hg_nonneg : ∀ y, (0 : EReal) ≤ g y := fun y ↦ by
    calc (0 : EReal) = ((ℓ y + c : ℝ) : EReal) + ((-(ℓ y + c) : ℝ) : EReal) := by
          rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
      _ ≤ f y + ((-(ℓ y + c) : ℝ) : EReal) := add_le_add (hle y) le_rfl
  have hG_conv (n : ℕ) : Convex ℝ {p : E × ℝ | G n p.1 ≤ p.2} := by
    have heq : {p : E × ℝ | G n p.1 ≤ p.2} =
        {p : E × ℝ | F n p.1 + (((-ℓ) p.1 + (-c) : ℝ) : EReal) ≤ p.2} := by
      ext p
      simp only [mem_ofPred_eq, G, neg_apply, neg_add]
    exact heq ▸ convex_epigraph_add_continuous_linear (hF_conv n) (-ℓ) (-c)
  have hgx₀ : g x₀ ≠ ⊤ := EReal.add_ne_top hx₀ (EReal.coe_ne_top _)
  obtain ⟨N, M, htail⟩ := exists_radial_minorant_tail_of_nonneg hGg hg_prop hg_nonneg hG_conv hgx₀
  have hhead : ∀ n : ℕ, ∃ c₀ c₁ : ℝ, ∀ y : E, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y := by
    intro n
    obtain ⟨xn, hxn⟩ := (hF_prop n).exists_ne_top
    have hltn : ((((F n xn).toReal - 1 : ℝ)) : EReal) < F n xn :=
      (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq
        (EReal.coe_toReal hxn ((hF_prop n).ne_bot xn))
    obtain ⟨ℓn, cn, hlen, _⟩ :=
      exists_affine_le_of_lt (hF_conv n) (hF_lsc n) (hF_prop n).ne_bot hltn
    refine ⟨|cn|, ‖ℓn‖, fun y ↦ (EReal.coe_le_coe_iff.2 ?_).trans (hlen y)⟩
    have hnorm := ℓn.le_opNorm y
    rw [Real.norm_eq_abs] at hnorm
    linarith [neg_abs_le (ℓn y), neg_abs_le cn]
  have hhead_fin : ∃ c₀ c₁ : ℝ, ∀ n < N, ∀ y : E, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y := by
    clear htail hG_conv
    induction N with
    | zero => exact ⟨0, 0, fun n hn ↦ (Nat.not_lt_zero n hn).elim⟩
    | succ N ih =>
      obtain ⟨c₀', c₁', hih⟩ := ih
      obtain ⟨a₀, a₁, ha⟩ := hhead N
      refine ⟨max c₀' a₀, max c₁' a₁, fun n hn y ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hlt' | rfl
      · refine (EReal.coe_le_coe_iff.2 ?_).trans (hih n hlt' y)
        have h0 : c₀' ≤ max c₀' a₀ := le_max_left _ _
        have h1 : c₁' ≤ max c₁' a₁ := le_max_left _ _
        nlinarith [norm_nonneg y]
      · refine (EReal.coe_le_coe_iff.2 ?_).trans (ha y)
        have h0 : a₀ ≤ max c₀' a₀ := le_max_right _ _
        have h1 : a₁ ≤ max c₁' a₁ := le_max_right _ _
        nlinarith [norm_nonneg y]
  obtain ⟨a₀, a₁, ha⟩ := hhead_fin
  refine ⟨max a₀ (|c| + 1 + (M : ℝ) * ‖x₀‖), max a₁ (‖ℓ‖ + (M : ℝ)), fun n y ↦ ?_⟩
  by_cases hn : n < N
  · refine (EReal.coe_le_coe_iff.2 ?_).trans (ha n hn y)
    have h0 : a₀ ≤ max a₀ (|c| + 1 + (M : ℝ) * ‖x₀‖) := le_max_left _ _
    have h1 : a₁ ≤ max a₁ (‖ℓ‖ + (M : ℝ)) := le_max_left _ _
    nlinarith [norm_nonneg y]
  · have hge : n ≥ N := le_of_not_gt hn
    have ht := htail n hge y
    have hadd := add_le_add ht (le_rfl : ((ℓ y + c : ℝ) : EReal) ≤ ((ℓ y + c : ℝ) : EReal))
    have hF_ge : (((-1 - (M : ℝ) * ‖y - x₀‖ + (ℓ y + c) : ℝ)) : EReal) ≤ F n y := by
      simpa only [G, add_assoc, ← EReal.coe_add, neg_add_cancel, add_zero,
        EReal.coe_zero] using hadd
    refine (EReal.coe_le_coe_iff.2 ?_).trans hF_ge
    have hnorm : ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le y x₀
    have hℓ_op := ℓ.le_opNorm y
    rw [Real.norm_eq_abs] at hℓ_op
    have hℓ_bd : -‖ℓ‖ * ‖y‖ ≤ ℓ y := by linarith [neg_abs_le (ℓ y)]
    have hc_bd : -|c| ≤ c := neg_abs_le c
    have h0 : |c| + 1 + (M : ℝ) * ‖x₀‖ ≤ max a₀ (|c| + 1 + (M : ℝ) * ‖x₀‖) := le_max_right _ _
    have h1 : ‖ℓ‖ + (M : ℝ) ≤ max a₁ (‖ℓ‖ + (M : ℝ)) := le_max_right _ _
    nlinarith [norm_nonneg y, Nat.cast_nonneg (α := ℝ) M]

end RadialMinorant

/-! ### Finite-dimensional stability and `Γ`-convergence of Moreau envelopes -/

section FiniteDimGammaMoreau

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Pointwise convergence of real Moreau envelopes under finite-dimensional `Γ`-convergence.** -/
theorem tendsto_moreauEnvelope_of_finiteDimensional
    {F : ℕ → H → EReal} {f : H → EReal} (hG : TendstoGamma F f)
    (hF_prop : ∀ n, IsProper (F n)) (hf_prop : IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n))
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    Tendsto (fun n ↦ moreauEnvelope (F n) τ x) atTop (𝓝 (moreauEnvelope f τ x)) :=
  (tendstoMosco_iff_tendstoGamma.2 hG).tendsto_moreauEnvelope hF_prop hf_prop hF_conv
    (hG.convex_epigraph hF_conv) hF_lsc hG.lowerSemicontinuous
    (exists_radial_minorant_of_finiteDimensional hG hF_prop hf_prop hF_conv hF_lsc) hτ x

/-- **Pointwise convergence of extended-real Moreau–Yosida approximations under finite-dimensional
`Γ`-convergence.** -/
theorem tendsto_moreauYosida_of_finiteDimensional
    {F : ℕ → H → EReal} {f : H → EReal} (hG : TendstoGamma F f)
    (hF_prop : ∀ n, IsProper (F n)) (hf_prop : IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n))
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    Tendsto (fun n ↦ moreauYosida (F n) τ x) atTop (𝓝 (moreauYosida f τ x)) :=
  (tendstoMosco_iff_tendstoGamma.2 hG).tendsto_moreauYosida hF_prop hf_prop hF_conv
    (hG.convex_epigraph hF_conv) hF_lsc hG.lowerSemicontinuous
    (exists_radial_minorant_of_finiteDimensional hG hF_prop hf_prop hF_conv hF_lsc) hτ x

/-- **Strong norm convergence of proximal maps under finite-dimensional `Γ`-convergence.** -/
theorem tendsto_proximalMap_of_finiteDimensional
    {F : ℕ → H → EReal} {f : H → EReal} (hG : TendstoGamma F f)
    (hF_prop : ∀ n, IsProper (F n)) (hf_prop : IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n))
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    Tendsto (fun n ↦ proximalMap (F n) τ x) atTop (𝓝 (proximalMap f τ x)) :=
  (tendstoMosco_iff_tendstoGamma.2 hG).tendsto_proximalMap hF_prop hf_prop hF_conv
    (hG.convex_epigraph hF_conv) hF_lsc hG.lowerSemicontinuous
    (exists_radial_minorant_of_finiteDimensional hG hF_prop hf_prop hF_conv hF_lsc) hτ x

/-- **`Γ`-convergence of Moreau–Yosida approximations in finite dimension.** If `F n` and `f` are
proper, lower semicontinuous, and have convex real epigraphs on a finite-dimensional real inner
product space `H`, and `F n →^Γ f`, then `moreauYosida (F n) τ →^Γ moreauYosida f τ` for any
`0 < τ`. -/
theorem moreauYosida_of_finiteDimensional
    {F : ℕ → H → EReal} {f : H → EReal} (hG : TendstoGamma F f)
    (hF_prop : ∀ n, IsProper (F n)) (hf_prop : IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n))
    {τ : ℝ≥0} (hτ : 0 < τ) :
    TendstoGamma (fun n ↦ moreauYosida (F n) τ) (moreauYosida f τ) := by
  have hf_conv := hG.convex_epigraph hF_conv
  have hf_lsc := hG.lowerSemicontinuous
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
  · have henv_x :=
      tendsto_moreauEnvelope_of_finiteDimensional hG hF_prop hf_prop hF_conv hF_lsc hτ x
    have hprox_x :=
      tendsto_proximalMap_of_finiteDimensional hG hF_prop hf_prop hF_conv hF_lsc hτ x
    let g : ℕ → H := fun n ↦ (τ : ℝ)⁻¹ • (x - proximalMap (F n) τ x)
    let g₀ : H := (τ : ℝ)⁻¹ • (x - proximalMap f τ x)
    have hg_lim : Tendsto g atTop (𝓝 g₀) :=
      (tendsto_const_nhds.sub hprox_x).const_smul (τ : ℝ)⁻¹
    have hu_diff : Tendsto (fun n ↦ u n - x) atTop (𝓝 0) := by
      simpa only [sub_self] using hu.sub (tendsto_const_nhds (x := x))
    have hpair : Tendsto (fun n ↦ ⟪g n, u n - x⟫) atTop (𝓝 0) := by
      simpa using hg_lim.inner hu_diff
    have hlow_real : Tendsto (fun n ↦ moreauEnvelope (F n) τ x + ⟪g n, u n - x⟫) atTop
        (𝓝 (moreauEnvelope f τ x)) := by
      simpa using henv_x.add hpair
    have hlow_ereal : Tendsto (fun n ↦ ((moreauEnvelope (F n) τ x + ⟪g n, u n - x⟫ : ℝ) : EReal))
        atTop (𝓝 (moreauYosida f τ x)) := by
      rw [← coe_moreauEnvelope_eq_moreauYosida hf_prop hf_conv hf_lsc hτ x]
      exact EReal.tendsto_coe.2 hlow_real
    have hle (n : ℕ) : ((moreauEnvelope (F n) τ x + ⟪g n, u n - x⟫ : ℝ) : EReal) ≤
        moreauYosida (F n) τ (u n) := by
      rw [← coe_moreauEnvelope_eq_moreauYosida (hF_prop n) (hF_conv n) (hF_lsc n) hτ (u n),
        EReal.coe_le_coe_iff]
      have hsand := moreauEnvelope_sub_sandwich (hF_prop n) (hF_conv n) (hF_lsc n) hτ x (u n - x)
      rw [add_sub_cancel] at hsand
      have hnonneg := hsand.1.trans hsand.2.1
      dsimp only [g]
      linarith
    exact hlow_ereal.liminf_eq ▸ liminf_le_liminf (Eventually.of_forall hle)
  · have hlim := tendsto_moreauYosida_of_finiteDimensional hG hF_prop hf_prop hF_conv hF_lsc hτ x
    exact hlim.limsup_eq.le

/-- **`Γ`-convergence of infimal convolutions with `‖·‖² / 2` in finite dimension.** If `F n` and
`f` are proper, lower semicontinuous, and have convex real epigraphs on a finite-dimensional real
inner product space `H`, and `F n →^Γ f`, then `F n □ (‖·‖² / 2) →^Γ f □ (‖·‖² / 2)`. -/
theorem infimalConv_half_norm_sq_of_finiteDimensional
    {F : ℕ → H → EReal} {f : H → EReal} (hG : TendstoGamma F f)
    (hF_prop : ∀ n, IsProper (F n)) (hf_prop : IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) :
    TendstoGamma (fun n ↦ infimalConv (F n) (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)))
      (infimalConv f (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal))) := by
  have hconv : ∀ (φ : H → EReal),
      infimalConv φ (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) = moreauYosida φ 1 := by
    intro φ; ext x
    rw [moreauYosida_eq_infimalConv φ zero_lt_one]
    simp
  simpa only [hconv] using
    moreauYosida_of_finiteDimensional hG hF_prop hf_prop hF_conv hF_lsc zero_lt_one

end FiniteDimGammaMoreau

end TauCeti.TendstoGamma

/-! ### Positive finite-dimensional witness and `ℓ²(ℕ)` infinite-dimensional sharpness -/

namespace VariationalAnalysis

section Witnesses

/-- Positive finite-dimensional witness: on any nontrivial finite-dimensional real inner product
space `H`, there exist `F n ≠ f`, proper, lower semicontinuous, and convex, such that
`TendstoGamma F f` and `TendstoGamma (F n □ ‖·‖² / 2) (f □ ‖·‖² / 2)`. -/
theorem exists_nontrivial_gamma_infimalConv_half_norm_sq_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Nontrivial H] :
    ∃ (F : ℕ → H → EReal) (f : H → EReal),
      (∀ n, F n ≠ f) ∧ (∀ n, IsProper (F n)) ∧ IsProper f ∧
      (∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2}) ∧
      (∀ n, LowerSemicontinuous (F n)) ∧
      TendstoGamma F f ∧
      TendstoGamma (fun n ↦ infimalConv (F n) (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)))
        (infimalConv f (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal))) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let c : ℕ → H := fun n ↦ ((n : ℝ) + 1)⁻¹ • v₀
  let F : ℕ → H → EReal := fun n ↦ erealIndicator {c n}
  let f : H → EReal := erealIndicator {0}
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    simpa only [c, one_div, zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v₀
  have hF_ne (n : ℕ) : F n ≠ f := fun heq ↦ by
    have h0 := congrFun heq 0
    have hcn : c n ≠ 0 := smul_ne_zero (inv_ne_zero (by positivity)) hv₀
    have hmem : (0 : H) ∉ ({c n} : Set H) := by simp [hcn.symm]
    simp [F, f, erealIndicator_of_notMem hmem] at h0
  have hF_prop (n : ℕ) : IsProper (F n) := isProper_erealIndicator_iff.2 (singleton_nonempty _)
  have hf_prop : IsProper f := isProper_erealIndicator_iff.2 (singleton_nonempty _)
  have hF_conv (n : ℕ) : Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2} :=
    convex_epigraph_erealIndicator_iff.2 (convex_singleton _)
  have hF_lsc (n : ℕ) : LowerSemicontinuous (F n) :=
    lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton
  have hG : TendstoGamma F f := by
    refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
    · by_cases hx : x = 0
      · subst hx
        simpa [f] using (liminf_const (0 : EReal)).symm.trans_le
          (liminf_le_liminf (Eventually.of_forall fun n ↦ erealIndicator_nonneg _ _))
      · have hne : ∀ᶠ n in atTop, u n ≠ c n := by
          have hsub : Tendsto (fun n ↦ u n - c n) atTop (𝓝 (x - 0)) := hu.sub hc_lim
          rw [sub_zero] at hsub
          exact (hsub.eventually (isOpen_ne.mem_nhds hx)).mono fun n hn ↦ sub_ne_zero.1 hn
        have hev : ∀ᶠ n in atTop, F n (u n) = ⊤ :=
          hne.mono fun n hn ↦ erealIndicator_of_notMem (by simpa using hn)
        have hlim : liminf (fun n ↦ F n (u n)) atTop = ⊤ :=
          (Filter.liminf_congr hev).trans (liminf_const ⊤)
        rw [hlim]; exact le_top
    · by_cases hx : x = 0
      · subst hx
        refine ⟨c, hc_lim, ?_⟩
        simp [F, f]
      · refine ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩
        have hmem : x ∉ ({0} : Set H) := by simpa using hx
        simp [f, erealIndicator_of_notMem hmem]
  exact ⟨F, f, hF_ne, hF_prop, hf_prop, hF_conv, hF_lsc, hG,
    hG.infimalConv_half_norm_sq_of_finiteDimensional hF_prop hf_prop hF_conv hF_lsc⟩

/-- **Infinite-dimensional sharpness counterexample on `ℓ²(ℕ)`.** On `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`,
the proper, lower semicontinuous, convex sequence `F n y = ‖y‖² / 2 - y n` `Γ`-converges in norm
to `f y = ‖y‖² / 2`, yet `(F n □ ‖·‖² / 2)` does not `Γ`-converge to `f □ ‖·‖² / 2` (since
`(F n □ ‖·‖² / 2)(0) = -1 / 4` for every `n`, while `(f □ ‖·‖² / 2)(0) = 0`). -/
theorem tendstoGamma_and_not_tendstoGamma_infimalConv_lp_two :
    let F : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 → EReal :=
      fun n y ↦ ((‖y‖ ^ 2 / 2 - y n : ℝ) : EReal)
    let f : lp (fun _ : ℕ ↦ ℝ) 2 → EReal :=
      fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
    (∀ n, IsProper (F n)) ∧ IsProper f ∧
      (∀ n, Convex ℝ {p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ | F n p.1 ≤ p.2}) ∧
      (∀ n, LowerSemicontinuous (F n)) ∧
      TendstoGamma F f ∧
      ¬ TendstoGamma (fun n ↦ infimalConv (F n) (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)))
        (infimalConv f (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal))) := by
  intro F f
  have hF_prop (n : ℕ) : IsProper (F n) := isProper_coe _
  have hf_prop : IsProper f := isProper_coe _
  have heval_cont (n : ℕ) : Continuous (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ y n) := by
    refine LipschitzWith.continuous (K := 1) fun x y ↦ ?_
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal <| by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (p := 2) two_ne_zero (x - y) n
  have hF_conv (n : ℕ) : Convex ℝ {p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ | F n p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, F, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply]
      at hp₁ hp₂ ⊢
    have htri : ‖a • p₁.1 + b • p₂.1‖ ≤ a * ‖p₁.1‖ + b * ‖p₂.1‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • p₁.1 + b • p₂.1‖ ^ 2 ≤ a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2 - (a * ‖p₁.1‖ + b * ‖p₂.1‖) ^ 2 =
          a * b * (‖p₁.1‖ - ‖p₂.1‖) ^ 2 := by
        linear_combination (a * ‖p₁.1‖ ^ 2 + b * ‖p₂.1‖ ^ 2) * hab.symm
      nlinarith [sq_nonneg (‖p₁.1‖ - ‖p₂.1‖), mul_nonneg ha hb]
    nlinarith
  have hF_lsc (n : ℕ) : LowerSemicontinuous (F n) := by
    have hcont : Continuous (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖y‖ ^ 2 / 2 - y n) :=
      ((continuous_norm.pow 2).div_const 2).sub (heval_cont n)
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hx_tendsto (x : lp (fun _ : ℕ ↦ ℝ) 2) : Tendsto (fun n ↦ x n) atTop (𝓝 0) := by
    have hsum : Summable (fun n ↦ ‖x n‖ ^ (2 : ℝ)) :=
      (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hsq0 : Tendsto (fun n ↦ ‖x n‖ ^ (2 : ℝ)) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have hnorm0 : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0) := by
      simpa only [Real.rpow_two, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero,
        Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq0
    exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm0
  have hG : TendstoGamma F f := by
    refine ⟨fun x u hu ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
    · have hu_coord : Tendsto (fun n ↦ u n n) atTop (𝓝 0) := by
        have hdiff : Tendsto (fun n ↦ u n n - x n) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hu)
          simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (p := 2) two_ne_zero (u n - x) n
        simpa using hdiff.add (hx_tendsto x)
      have hnorm_lim : Tendsto (fun n ↦ ‖u n‖ ^ 2 / 2 - u n n) atTop (𝓝 (‖x‖ ^ 2 / 2)) := by
        simpa using (((hu.norm.pow 2).div_const 2).sub hu_coord)
      have hF_lim : Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (f x)) :=
        (continuous_coe_real_ereal.tendsto _).comp hnorm_lim
      exact hF_lim.liminf_eq.ge
    · have hnorm_lim : Tendsto (fun n ↦ ‖x‖ ^ 2 / 2 - x n) atTop (𝓝 (‖x‖ ^ 2 / 2)) := by
        simpa using (tendsto_const_nhds.sub (hx_tendsto x))
      have hF_lim : Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)) :=
        (continuous_coe_real_ereal.tendsto _).comp hnorm_lim
      exact hF_lim.limsup_eq.le
  refine ⟨hF_prop, hf_prop, hF_conv, hF_lsc, hG, fun hconv ↦ ?_⟩
  have hliminf := hconv.le_liminf (x := (0 : lp (fun _ : ℕ ↦ ℝ) 2)) tendsto_const_nhds
  have hf0 : infimalConv f (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) 0 = (0 : EReal) := by
    refine le_antisymm ?_ (le_infimalConv_iff.2 fun y ↦ ?_)
    · exact (infimalConv_le f (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) 0 0).trans_eq (by simp [f])
    · simp only [f, zero_sub, norm_neg, ← EReal.coe_add, EReal.coe_nonneg]; positivity
  have hFn0 (n : ℕ) :
      infimalConv (F n) (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) 0 ≤ ((-1 / 4 : ℝ) : EReal) := by
    let e : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • lp.single 2 n (1 : ℝ)
    have he_norm : ‖e‖ = 1 / 2 := by
      rw [norm_smul, lp.norm_single (by norm_num), Real.norm_of_nonneg (by positivity), norm_one,
        mul_one]
    have he_eval : e n = 1 / 2 := by simp [e, lp.single_apply]
    have hle := infimalConv_le (F n) (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) 0 e
    refine hle.trans_eq ?_
    simp only [F, zero_sub, norm_neg, he_norm, he_eval, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    norm_num
  rw [hf0] at hliminf
  have hle_neg : (0 : EReal) ≤ ((-1 / 4 : ℝ) : EReal) :=
    hliminf.trans ((liminf_le_liminf (Eventually.of_forall hFn0)).trans_eq (liminf_const _))
  exact not_lt_of_ge hle_neg (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 / 4 : ℝ) < 0))

end Witnesses

end VariationalAnalysis
