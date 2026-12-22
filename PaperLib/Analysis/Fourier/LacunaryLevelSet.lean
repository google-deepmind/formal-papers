/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HadamardLacunary
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Fourier.LacunaryZeroSet

/-!
# Level Sets of Real Hadamard-Lacunary Trigonometric Series on `[0, 1]`

For any Hadamard lacunary sequence $(n_j)_{j \ge 0}$ and any absolutely convergent real
trigonometric series
\[
  f(\theta) = c_0 + \sum_{j = 0}^{\infty}
    \bigl(a_j \cos(2\pi n_j \theta) + b_j \sin(2\pi n_j \theta)\bigr)
\]
with at least one nonzero coefficient $(a_j, b_j) \ne (0, 0)$, the complex exponential expansion
belongs to $L^2(\mathbb{T})$ with Fourier support contained in the symmetric lacunary spectrum
$\Lambda(n)$ and has a nonzero non-DC Fourier mode. By Zygmund's positive-measure zero-set theorem
(`AddCircle.haarAddCircle_levelSet_eq_zero_of_isHadamardLacunary`), every level set
$\{\theta \in [0, 1] : f(\theta) = y\}$ has one-dimensional Lebesgue measure zero.

This module packages this real-variable level-set theorem and its geometric cosine Weierstrass
specialization under standard Lean axioms:

1. **General real Hadamard-lacunary trigonometric series**:
   `AddCircle.volume_levelSet_eq_zero_of_isHadamardLacunary`.
2. **Geometric cosine Weierstrass series**:
   `AddCircle.volume_levelSet_geometric_cos_eq_zero` for integer bases $\lambda \ge 2$ and
   $0 < |\mu| < 1$.
3. **Non-oscillatory sharpness witness**:
   `AddCircle.volume_levelSet_const_eq_one` showing that when all oscillatory coefficients vanish,
   the level set at the constant value has Lebesgue measure $1$.

## Main declarations

* `AddCircle.volume_levelSet_eq_zero_of_isHadamardLacunary`: Lebesgue measure zero of every level
  set on `[0, 1]` for a nonconstant absolutely convergent real Hadamard-lacunary trigonometric
  series.
* `AddCircle.volume_levelSet_geometric_cos_eq_zero`: Lebesgue measure zero of every level set on
  `[0, 1]` for $\sum_{j = 0}^{\infty} \mu^j \cos(2\pi \lambda^j \theta)$ ($\lambda \ge 2$,
  $0 < |\mu| < 1$).
* `AddCircle.volume_levelSet_const_eq_one`: constant-series sharpness witness on `[0, 1]`.

## References

* A. Zygmund, *Trigonometric Series*, Vol. I, 3rd ed., Cambridge University Press (2002),
  Chapter V, Section 6 and Chapter VI, Section 6.
* Gaétan Leclerc, Mostafa Sabri, Tuomas Sahlsten, *Arbitrarily Fast Quantum Dispersion in
  Long-Range Crystals*, arXiv:2608.27326 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Real Topology

namespace AddCircle

private theorem summable_norm_extend {f : ℕ → ℤ} (hf : Function.Injective f) {d : ℕ → ℂ}
    (hd : Summable fun j ↦ ‖d j‖) :
    Summable fun k : ℤ ↦ ‖Function.extend f d (fun _ ↦ 0) k‖ := by
  refine (hf.summable_iff (f := fun k ↦ ‖Function.extend f d (fun _ ↦ 0) k‖) fun k hk ↦ ?_).mp ?_
  · rw [Function.extend_apply' d (fun _ ↦ 0) k hk, norm_zero]
  · simpa [Function.comp_def, hf.extend_apply] using hd

private theorem hasSum_fourier_smul_extend {f : ℕ → ℤ} (hf : Function.Injective f) {d : ℕ → ℂ}
    (hd : Summable fun j ↦ ‖d j‖) (θ : ℝ) :
    HasSum (fun k : ℤ ↦ fourier (T := 1) k (θ : AddCircle (1 : ℝ)) •
        Function.extend f d (fun _ ↦ 0) k)
      (∑' j : ℕ, d j * fourier (T := 1) (f j) (θ : AddCircle (1 : ℝ))) := by
  have hsm : Summable (fun j : ℕ ↦ d j * fourier (T := 1) (f j) (θ : AddCircle (1 : ℝ))) := by
    refine Summable.of_norm (hd.congr fun j ↦ ?_)
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  refine (hf.hasSum_iff (f := fun k : ℤ ↦ fourier (T := 1) k (θ : AddCircle (1 : ℝ)) •
      Function.extend f d (fun _ ↦ 0) k) ?_).mp ?_
  · intro k hk
    rw [Function.extend_apply' d (fun _ ↦ 0) k hk, smul_zero]
  · simpa [Function.comp_def, hf.extend_apply, smul_eq_mul, mul_comm] using hsm.hasSum

/-- Real trigonometric series level-set theorem on `[0, 1]`: for any Hadamard lacunary
sequence `n` and any nonconstant absolutely convergent real trigonometric series
`c₀ + ∑' j, (a j * cos (2π n j θ) + b j * sin (2π n j θ))`, every level set on `[0, 1]` has
Lebesgue measure zero. -/
theorem volume_levelSet_eq_zero_of_isHadamardLacunary {q : ℝ} {n : ℕ → ℕ}
    (hn : IsHadamardLacunary q n) (c₀ : ℝ) (a b : ℕ → ℝ)
    (ha : Summable (fun j ↦ |a j|)) (hb : Summable (fun j ↦ |b j|))
    (hnc : ∃ j : ℕ, a j ≠ 0 ∨ b j ≠ 0) (y : ℝ) :
    volume (Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ |
      c₀ + ∑' j : ℕ, (a j * Real.cos (2 * Real.pi * (n j : ℝ) * θ) +
        b j * Real.sin (2 * Real.pi * (n j : ℝ) * θ)) = y}) = 0 := by
  let cPos : ℕ → ℂ := fun j ↦ ((a j : ℂ) - (b j : ℂ) * Complex.I) / 2
  let cNeg : ℕ → ℂ := fun j ↦ ((a j : ℂ) + (b j : ℂ) * Complex.I) / 2
  let fPos : ℕ → ℤ := fun j ↦ (n j : ℤ)
  let fNeg : ℕ → ℤ := fun j ↦ -(n j : ℤ)
  have hfPos_inj : Function.Injective fPos := by
    intro i j h
    dsimp only [fPos] at h
    exact hn.strictMono.injective (by exact_mod_cast h)
  have hfNeg_inj : Function.Injective fNeg := by
    intro i j h
    dsimp only [fNeg] at h
    exact hn.strictMono.injective (by exact_mod_cast (neg_inj.mp h))
  let c₀Vec : ℤ → ℂ := Pi.single 0 (c₀ : ℂ)
  let cPosExt : ℤ → ℂ := Function.extend fPos cPos (fun _ ↦ 0)
  let cNegExt : ℤ → ℂ := Function.extend fNeg cNeg (fun _ ↦ 0)
  let c : ℤ → ℂ := c₀Vec + cPosExt + cNegExt
  have hnorm_bound : ∀ j : ℕ, ‖cPos j‖ ≤ (|a j| + |b j|) / 2 ∧
      ‖cNeg j‖ ≤ (|a j| + |b j|) / 2 := by
    intro j
    have h1 : ‖(a j : ℂ) - (b j : ℂ) * Complex.I‖ ≤ |a j| + |b j| :=
      (norm_sub_le _ _).trans (by simp [Complex.norm_real, Complex.norm_I])
    have h2 : ‖(a j : ℂ) + (b j : ℂ) * Complex.I‖ ≤ |a j| + |b j| :=
      (norm_add_le _ _).trans (by simp [Complex.norm_real, Complex.norm_I])
    constructor
    · dsimp only [cPos]; rw [norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    · dsimp only [cNeg]; rw [norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right h2 (by positivity)
  have hsum_maj : Summable (fun j : ℕ ↦ (|a j| + |b j|) / 2) := (ha.add hb).div_const 2
  have hsum_cPos : Summable (fun j : ℕ ↦ ‖cPos j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ (hnorm_bound j).1) hsum_maj
  have hsum_cNeg : Summable (fun j : ℕ ↦ ‖cNeg j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ (hnorm_bound j).2) hsum_maj
  have hsum_norm_c0 : Summable (fun k : ℤ ↦ ‖c₀Vec k‖) :=
    (hasSum_single 0 fun k hk ↦ by simp [c₀Vec, hk]).summable
  have hsum_norm_c : Summable (fun k : ℤ ↦ ‖c k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((hsum_norm_c0.add (summable_norm_extend hfPos_inj hsum_cPos)).add
        (summable_norm_extend hfNeg_inj hsum_cNeg))
    dsimp only [c]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  let G : AddCircle (1 : ℝ) → ℂ := fun x ↦ ∑' k : ℤ, fourier (T := 1) k x • c k
  have hG_cont : Continuous G := by
    refine continuous_tsum (fun k ↦ ((fourier k).continuous.smul continuous_const))
      hsum_norm_c fun k x ↦ ?_
    rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  let G_map : C(AddCircle (1 : ℝ), ℂ) := ⟨G, hG_cont⟩
  let gLp : Lp ℂ 2 (haarAddCircle (T := 1)) :=
    ContinuousMap.toLp 2 (haarAddCircle (T := 1)) ℂ G_map
  have hgLp_coeff : fourierCoeff gLp = c := by
    ext k
    rw [fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp _ _)]
    exact congrArg (fun f : ℤ → ℂ ↦ f k) (fourierCoeff_tsum_fourier_smul (T := 1) hsum_norm_c)
  have hg_spec : ∀ k ∉ lacunarySpectrum n, fourierCoeff gLp k = 0 := by
    intro k hk
    rw [hgLp_coeff]
    have hk0 : k ≠ 0 := fun h0 ↦ hk (h0 ▸ zero_mem_lacunarySpectrum n)
    have hk_pos : ¬∃ j : ℕ, fPos j = k := fun ⟨j, hj⟩ ↦
      hk (mem_lacunarySpectrum_iff.mpr (Or.inr (Or.inl ⟨j, hj⟩)))
    have hk_neg : ¬∃ j : ℕ, fNeg j = k := fun ⟨j, hj⟩ ↦
      hk (mem_lacunarySpectrum_iff.mpr (Or.inr (Or.inr ⟨j, hj⟩)))
    simp [c, c₀Vec, cPosExt, cNegExt, hk0, Function.extend_apply', hk_pos, hk_neg]
  have hg_nontriv : ∃ k ≠ 0, fourierCoeff gLp k ≠ 0 := by
    rcases hnc with ⟨j, hj⟩
    refine ⟨fPos j, Int.natCast_ne_zero.mpr (hn.pos j).ne', ?_⟩
    rw [hgLp_coeff]
    have hj0 : fPos j ≠ 0 := Int.natCast_ne_zero.mpr (hn.pos j).ne'
    have hj_neg : ¬∃ i : ℕ, fNeg i = fPos j := by
      rintro ⟨i, hi⟩
      have hpos : 0 < n j := hn.pos j
      have hpos' : 0 < n i := hn.pos i
      dsimp only [fPos, fNeg] at hi
      omega
    have hval : c (fPos j) = cPos j := by
      simp [c, c₀Vec, cPosExt, cNegExt, hj0, hfPos_inj.extend_apply,
        Function.extend_apply', hj_neg]
    rw [hval]
    intro h0
    have h2 : (a j : ℂ) - (b j : ℂ) * Complex.I = 0 := by
      have := congrArg (· * 2) h0
      simpa [cPos] using this
    have hre : ((a j : ℂ) - (b j : ℂ) * Complex.I).re = 0 := by rw [h2, Complex.zero_re]
    have him : ((a j : ℂ) - (b j : ℂ) * Complex.I).im = 0 := by rw [h2, Complex.zero_im]
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at hre
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at him
    rcases hj with h | h
    · exact h (by linarith)
    · exact h (by linarith)
  have hG_level : haarAddCircle {x : AddCircle (1 : ℝ) | G x = (y : ℂ)} = 0 := by
    have h1 := haarAddCircle_levelSet_eq_zero_of_isHadamardLacunary (T := 1) hn gLp hg_spec
      hg_nontriv (y : ℂ)
    have hcoe : (gLp : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle] G := ContinuousMap.coeFn_toLp _ _
    have hsub : {x : AddCircle (1 : ℝ) | G x = (y : ℂ)} ⊆
        {x : AddCircle (1 : ℝ) | gLp x = (y : ℂ)} ∪ {x : AddCircle (1 : ℝ) | gLp x ≠ G x} := by
      intro x hx
      by_cases heq : gLp x = G x
      · exact Or.inl (heq.trans hx)
      · exact Or.inr heq
    have hnull : haarAddCircle {x : AddCircle (1 : ℝ) | gLp x ≠ G x} = 0 := ae_iff.mp hcoe
    exact le_antisymm ((measure_mono hsub).trans
      ((measure_union_le _ _).trans (by rw [h1, hnull, zero_add]))) bot_le
  have hG_real : ∀ θ : ℝ,
      ((c₀ + ∑' j : ℕ, (a j * Real.cos (2 * Real.pi * (n j : ℝ) * θ) +
        b j * Real.sin (2 * Real.pi * (n j : ℝ) * θ)) : ℝ) : ℂ) =
        G (θ : AddCircle (1 : ℝ)) := by
    intro θ
    have hx_c0 : HasSum (fun k : ℤ ↦ fourier (T := 1) k (θ : AddCircle (1 : ℝ)) • c₀Vec k)
        (c₀ : ℂ) := by
      simpa [c₀Vec, fourier_zero] using
        hasSum_single 0 (f := fun k : ℤ ↦ fourier (T := 1) k (θ : AddCircle (1 : ℝ)) • c₀Vec k)
          fun k hk ↦ by simp [c₀Vec, hk]
    have hx_pos := hasSum_fourier_smul_extend hfPos_inj hsum_cPos θ
    have hx_neg := hasSum_fourier_smul_extend hfNeg_inj hsum_cNeg θ
    have hx_tot : HasSum (fun k : ℤ ↦ fourier (T := 1) k (θ : AddCircle (1 : ℝ)) • c k)
        ((c₀ : ℂ) +
          (∑' j : ℕ, cPos j * fourier (T := 1) (fPos j) (θ : AddCircle (1 : ℝ)) +
            ∑' j : ℕ, cNeg j * fourier (T := 1) (fNeg j) (θ : AddCircle (1 : ℝ)))) := by
      refine (hx_c0.add (hx_pos.add hx_neg)).congr_fun fun k ↦ ?_
      dsimp only [c, Pi.add_apply]
      rw [smul_add, smul_add, add_assoc]
    have hG_val : G (θ : AddCircle (1 : ℝ)) =
        (c₀ : ℂ) +
          (∑' j : ℕ, cPos j * fourier (T := 1) (fPos j) (θ : AddCircle (1 : ℝ)) +
            ∑' j : ℕ, cNeg j * fourier (T := 1) (fNeg j) (θ : AddCircle (1 : ℝ))) :=
      hx_tot.tsum_eq
    have hsm1 : Summable (fun j : ℕ ↦ cPos j * fourier (T := 1) (fPos j) (θ : AddCircle (1 : ℝ))) :=
      (hx_pos.summable.comp_injective hfPos_inj).congr fun j ↦ by
        simp [hfPos_inj.extend_apply, smul_eq_mul, mul_comm]
    have hsm2 : Summable (fun j : ℕ ↦ cNeg j * fourier (T := 1) (fNeg j) (θ : AddCircle (1 : ℝ))) :=
      (hx_neg.summable.comp_injective hfNeg_inj).congr fun j ↦ by
        simp [hfNeg_inj.extend_apply, smul_eq_mul, mul_comm]
    rw [hG_val, ← hsm1.tsum_add hsm2, Complex.ofReal_add, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun j ↦ ?_
    have hfp : fourier (T := 1) (fPos j) (θ : AddCircle (1 : ℝ)) =
        (Real.cos (2 * Real.pi * (n j : ℝ) * θ) : ℂ) +
          (Real.sin (2 * Real.pi * (n j : ℝ) * θ) : ℂ) * Complex.I := by
      dsimp only [fPos]
      rw [fourier_coe_apply]
      have harg : (2 : ℂ) * Real.pi * Complex.I * (n j : ℤ) * θ / ((1 : ℝ) : ℂ) =
          ((2 * Real.pi * (n j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hfn : fourier (T := 1) (fNeg j) (θ : AddCircle (1 : ℝ)) =
        (Real.cos (2 * Real.pi * (n j : ℝ) * θ) : ℂ) -
          (Real.sin (2 * Real.pi * (n j : ℝ) * θ) : ℂ) * Complex.I := by
      dsimp only [fNeg]
      rw [fourier_neg, hfp, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal]
      ring
    rw [hfp, hfn]
    dsimp only [cPos, cNeg]
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    calc (a j : ℂ) * (Real.cos (2 * Real.pi * (n j : ℝ) * θ) : ℂ) +
            (b j : ℂ) * (Real.sin (2 * Real.pi * (n j : ℝ) * θ) : ℂ)
      _ = ((a j : ℂ) - (b j : ℂ) * Complex.I) / 2 *
            ((Real.cos (2 * Real.pi * (n j : ℝ) * θ) : ℂ) +
              (Real.sin (2 * Real.pi * (n j : ℝ) * θ) : ℂ) * Complex.I) +
          ((a j : ℂ) + (b j : ℂ) * Complex.I) / 2 *
            ((Real.cos (2 * Real.pi * (n j : ℝ) * θ) : ℂ) -
              (Real.sin (2 * Real.pi * (n j : ℝ) * θ) : ℂ) * Complex.I) := by
          linear_combination ((b j : ℂ) *
            (Real.sin (2 * Real.pi * (n j : ℝ) * θ) : ℂ)) * Complex.I_sq
  have hIoc_eq : Set.Ioc (0 : ℝ) 1 ∩ {θ : ℝ |
      c₀ + ∑' j : ℕ, (a j * Real.cos (2 * Real.pi * (n j : ℝ) * θ) +
        b j * Real.sin (2 * Real.pi * (n j : ℝ) * θ)) = y} =
      QuotientAddGroup.mk ⁻¹' {x : AddCircle (1 : ℝ) | G x = (y : ℂ)} ∩ Set.Ioc 0 (0 + 1) := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_preimage, zero_add]
    exact ⟨fun ⟨hθ, hval⟩ ↦ ⟨by rw [← hG_real θ, hval], hθ⟩,
      fun ⟨hval, hθ⟩ ↦ ⟨hθ, Complex.ofReal_inj.mp (by rwa [← hG_real θ] at hval)⟩⟩
  have hU_meas : MeasurableSet {x : AddCircle (1 : ℝ) | G x = (y : ℂ)} :=
    (isClosed_singleton.preimage hG_cont).measurableSet
  have hIoc_vol : volume (Set.Ioc (0 : ℝ) 1 ∩ {θ : ℝ |
      c₀ + ∑' j : ℕ, (a j * Real.cos (2 * Real.pi * (n j : ℝ) * θ) +
        b j * Real.sin (2 * Real.pi * (n j : ℝ) * θ)) = y}) = 0 := by
    rw [hIoc_eq, ← AddCircle.add_projection_respects_measure (1 : ℝ) 0 hU_meas,
      AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, hG_level, mul_zero]
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ |
      c₀ + ∑' j : ℕ, (a j * Real.cos (2 * Real.pi * (n j : ℝ) * θ) +
        b j * Real.sin (2 * Real.pi * (n j : ℝ) * θ)) = y} ⊆
      ({(0 : ℝ)} : Set ℝ) ∪ (Set.Ioc (0 : ℝ) 1 ∩ {θ : ℝ |
        c₀ + ∑' j : ℕ, (a j * Real.cos (2 * Real.pi * (n j : ℝ) * θ) +
          b j * Real.sin (2 * Real.pi * (n j : ℝ) * θ)) = y}) := by
    rintro θ ⟨⟨h0, h1⟩, hval⟩
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨h0', h1⟩, hval⟩
  refine le_antisymm ?_ bot_le
  exact (measure_mono hIcc_sub).trans
    ((measure_union_le _ _).trans (by rw [measure_singleton, hIoc_vol, zero_add]))

/-- Geometric cosine Weierstrass level-set theorem: for every integer base `lam ≥ 2` and every
nonzero real `μ` with `|μ| < 1`, every level set of `∑' j, μ ^ j * cos (2π lam^j θ)` on
`[0, 1]` has Lebesgue measure zero. -/
theorem volume_levelSet_geometric_cos_eq_zero (lam : ℕ) (hlam : 2 ≤ lam)
    (μ : ℝ) (hμ0 : μ ≠ 0) (hμ1 : |μ| < 1) (y : ℝ) :
    volume (Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ |
      (∑' j : ℕ, μ ^ j * Real.cos (2 * Real.pi * ((lam ^ j : ℕ) : ℝ) * θ)) = y}) = 0 := by
  have ha : Summable (fun j : ℕ ↦ |μ ^ j|) := by
    simp_rw [abs_pow]
    exact summable_geometric_of_lt_one (abs_nonneg μ) hμ1
  have hb : Summable (fun _ : ℕ ↦ |(0 : ℝ)|) := by
    simp
  have hnc : ∃ j : ℕ, μ ^ j ≠ 0 ∨ (0 : ℝ) ≠ 0 := ⟨1, Or.inl (by simp [hμ0])⟩
  have hres := volume_levelSet_eq_zero_of_isHadamardLacunary (isHadamardLacunary_pow hlam)
    0 (fun j ↦ μ ^ j) (fun _ ↦ 0) ha hb hnc y
  simpa using hres

/-- Non-oscillatory sharpness witness: when all oscillatory coefficients vanish, the level set
at the constant value `c₀` is the entire interval `[0, 1]`, which has Lebesgue measure `1`. -/
theorem volume_levelSet_const_eq_one (c₀ : ℝ) :
    volume (Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ |
      c₀ + ∑' j : ℕ, ((0 : ℝ) * Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * θ) +
        (0 : ℝ) * Real.sin (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * θ)) = c₀}) = 1 := by
  have hset : (Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ |
      c₀ + ∑' j : ℕ, ((0 : ℝ) * Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * θ) +
        (0 : ℝ) * Real.sin (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * θ)) = c₀}) = Set.Icc (0 : ℝ) 1 := by
    ext θ
    simp
  rw [hset, Real.volume_Icc]
  norm_num

end AddCircle
