module

public import PaperLib.Analysis.BanachLocalTheory.SpreadingModel

import PaperLib.Analysis.BanachLocalTheory.BrunelSucheston
import PaperLib.Analysis.BanachLocalTheory.KrivineBlock
import PaperLib.Analysis.BanachLocalTheory.KrivinePower
import PaperLib.Analysis.BanachLocalTheory.KrivineSymmetry
import PaperLib.Analysis.BanachLocalTheory.PhaseUpgrade
import PaperLib.Analysis.BanachLocalTheory.TwoThreeLattice
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Krivine Block Approximation and Interior Cotype Embeddings (Link 6)

This module proves **Link 6** of the interior-cotype branch (`2 < cotypeIndex X < ∞`) of the
Maurey--Pisier theorem:
- `exists_piLp_embedding_of_symmetric_power_norm` (**Link 6a**): from a symmetric,
  `ζ`-unconditional spreading norm `ν` finitely representable in `X` satisfying the exact power
  law `ν (indicatorVec 𝕜 S) = |S|^(1/p)` (`1 ≤ p`), together with finite cotype `q₁` of `X`,
  constructs `(1 ± δ)`-embeddings of `PiLp (ENNReal.ofReal p) (Fin m → 𝕜)` into `X` via the
  `2^a 3^b` lattice block `twoThreeVec`.
- `exists_piLp_embedding_of_interior_cotype` (**Link 6b**): chains Links 1--6a to show that if
  `2 < q₀` and `X` has no cotype `r ∈ [2, q₀)` while having cotype `r` for all `r > q₀`, then
  `PiLp (ENNReal.ofReal q₀) (Fin n → 𝕜)` embeds `(1 ± ε)`-isometrically into `X`.
-/

public section

noncomputable section

open Filter Finset Real
open scoped BigOperators ENNReal NNReal Topology

namespace TauCeti

/-! ### Section 1: Roots of unity in `RCLike` and phase approximation -/

section RootOfUnity

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Complex-style unit exponential `cos θ + sin θ * I` natively in `RCLike 𝕜`. -/
private def rclikeExpI (θ : ℝ) : 𝕜 :=
  ((Real.cos θ : ℝ) : 𝕜) + ((Real.sin θ : ℝ) : 𝕜) * (RCLike.I : 𝕜)

private lemma rclike_I_mul_I (hI : (RCLike.I : 𝕜) ≠ 0) : (RCLike.I : 𝕜) * RCLike.I = -1 :=
  (RCLike.I_mul_I_ax (K := 𝕜)).resolve_left hI

private lemma rclike_im_I (hI : (RCLike.I : 𝕜) ≠ 0) : RCLike.im (RCLike.I : 𝕜) = 1 := by
  have h := RCLike.re_add_im (RCLike.I : 𝕜)
  rw [RCLike.I_re, RCLike.ofReal_zero, zero_add] at h
  have h1 : (((RCLike.im (RCLike.I : 𝕜) : ℝ) : 𝕜) - 1) * RCLike.I = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  have h2 : ((RCLike.im (RCLike.I : 𝕜) : ℝ) : 𝕜) = 1 :=
    sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hI)
  have h3 := congrArg RCLike.re h2
  simpa using h3

private lemma rclikeExpI_re (hI : (RCLike.I : 𝕜) ≠ 0) (θ : ℝ) :
    RCLike.re (rclikeExpI (𝕜 := 𝕜) θ) = Real.cos θ := by
  dsimp only [rclikeExpI]
  rw [map_add, RCLike.ofReal_re, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
    RCLike.I_re, rclike_im_I hI]
  ring

private lemma rclikeExpI_im (hI : (RCLike.I : 𝕜) ≠ 0) (θ : ℝ) :
    RCLike.im (rclikeExpI (𝕜 := 𝕜) θ) = Real.sin θ := by
  dsimp only [rclikeExpI]
  rw [map_add, RCLike.ofReal_im, RCLike.mul_im, RCLike.ofReal_re, RCLike.ofReal_im,
    RCLike.I_re, rclike_im_I hI]
  ring

private lemma rclikeExpI_norm (hI : (RCLike.I : 𝕜) ≠ 0) (θ : ℝ) :
    ‖rclikeExpI (𝕜 := 𝕜) θ‖ = 1 := by
  have hsq : ‖rclikeExpI (𝕜 := 𝕜) θ‖ ^ 2 = 1 := by
    rw [RCLike.norm_sq_eq_def, rclikeExpI_re hI, rclikeExpI_im hI, ← sq, ← sq,
      Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (rclikeExpI (𝕜 := 𝕜) θ)]

private lemma rclikeExpI_mul (hI : (RCLike.I : 𝕜) ≠ 0) (θ₁ θ₂ : ℝ) :
    rclikeExpI (𝕜 := 𝕜) θ₁ * rclikeExpI (𝕜 := 𝕜) θ₂ = rclikeExpI (𝕜 := 𝕜) (θ₁ + θ₂) := by
  have hII := rclike_I_mul_I hI
  dsimp only [rclikeExpI]
  rw [Real.cos_add, Real.sin_add]
  push_cast
  linear_combination (Real.sin θ₁ : 𝕜) * (Real.sin θ₂ : 𝕜) * hII

private lemma rclikeExpI_pow (hI : (RCLike.I : 𝕜) ≠ 0) (θ : ℝ) (n : ℕ) :
    rclikeExpI (𝕜 := 𝕜) θ ^ n = rclikeExpI (𝕜 := 𝕜) ((n : ℝ) * θ) := by
  induction n with
  | zero => simp [rclikeExpI]
  | succ n ih =>
    rw [pow_succ, ih, rclikeExpI_mul hI]
    congr 1; push_cast; ring

private lemma rclikeExpI_sub_norm_le (hI : (RCLike.I : 𝕜) ≠ 0) (θ₁ θ₂ : ℝ) :
    ‖rclikeExpI (𝕜 := 𝕜) θ₁ - rclikeExpI (𝕜 := 𝕜) θ₂‖ ≤ |θ₁ - θ₂| := by
  have hfac : rclikeExpI (𝕜 := 𝕜) θ₁ - rclikeExpI (𝕜 := 𝕜) θ₂ =
      rclikeExpI (𝕜 := 𝕜) θ₂ * (rclikeExpI (𝕜 := 𝕜) (θ₁ - θ₂) - 1) := by
    rw [mul_sub, mul_one, rclikeExpI_mul hI, add_sub_cancel]
  rw [hfac, norm_mul, rclikeExpI_norm hI, one_mul]
  set Δ := θ₁ - θ₂
  have hsq : ‖rclikeExpI (𝕜 := 𝕜) Δ - 1‖ ^ 2 ≤ |Δ| ^ 2 := by
    rw [RCLike.norm_sq_eq_def, map_sub, map_sub, rclikeExpI_re hI, rclikeExpI_im hI,
      RCLike.one_re, RCLike.one_im, sq_abs]
    have hcos : Real.cos Δ = 1 - 2 * Real.sin (Δ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (Δ / 2)
      rw [show 2 * (Δ / 2) = Δ by ring] at h
      have hcs := Real.cos_sq_add_sin_sq (Δ / 2)
      linarith
    have hsin : Real.sin Δ = 2 * Real.sin (Δ / 2) * Real.cos (Δ / 2) := by
      have h := Real.sin_two_mul (Δ / 2)
      rwa [show 2 * (Δ / 2) = Δ by ring] at h
    have hid : (Real.cos Δ - 1) * (Real.cos Δ - 1) + (Real.sin Δ - 0) * (Real.sin Δ - 0) =
        4 * Real.sin (Δ / 2) ^ 2 := by
      rw [hcos, hsin]
      have hcs := Real.cos_sq_add_sin_sq (Δ / 2)
      nlinarith [sq_nonneg (Real.sin (Δ / 2))]
    rw [hid]
    have habs : |Real.sin (Δ / 2)| ≤ |Δ / 2| := Real.abs_sin_le_abs
    have hsq_s : Real.sin (Δ / 2) ^ 2 ≤ (Δ / 2) ^ 2 := by
      have h1 := sq_le_sq.2 (by simpa [abs_abs] using habs)
      simpa using h1
    linarith
  nlinarith [norm_nonneg (rclikeExpI (𝕜 := 𝕜) Δ - 1), abs_nonneg Δ]

/-- For every `ε > 0`, there exist `K ≥ 2` and a `K`-th root of unity `ζ : 𝕜` (`‖ζ‖ = 1`)
approximating every unit phase in `𝕜` within `ε`. -/
private lemma exists_root_of_unity_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (ζ : 𝕜), 2 ≤ K ∧ ζ ^ K = 1 ∧ ‖ζ‖ = 1 ∧
      ∀ z : 𝕜, ∃ s : ℕ, ‖z - ζ ^ s * ((‖z‖ : ℝ) : 𝕜)‖ ≤ ε * ‖z‖ := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · refine ⟨2, (-1 : 𝕜), le_rfl, by norm_num, by simp, fun z ↦ ?_⟩
    have hz : z = ((RCLike.re z : ℝ) : 𝕜) := by
      have h := RCLike.re_add_im z
      rw [hI, mul_zero, add_zero] at h
      exact h.symm
    have hnz : ‖z‖ = |RCLike.re z| := by
      conv_lhs => rw [hz]
      exact RCLike.norm_ofReal _
    by_cases hre : 0 ≤ RCLike.re z
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul, hnz, abs_of_nonneg hre, ← hz, sub_self, norm_zero]
      exact mul_nonneg hε.le hre
    · refine ⟨1, ?_⟩
      push Not at hre
      rw [pow_one, hnz, abs_of_neg hre]
      have heq : (-1 : 𝕜) * ((-RCLike.re z : ℝ) : 𝕜) = z := by
        rw [hz]; push_cast; ring
      rw [heq, sub_self, norm_zero]
      exact mul_nonneg hε.le (by linarith)
  · set K : ℕ := max 2 (Nat.ceil (2 * Real.pi / ε) + 1)
    have hK2 : 2 ≤ K := le_max_left _ _
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
    have hstep_le : 2 * Real.pi / (K : ℝ) ≤ ε := by
      rw [div_le_iff₀ hK_pos]
      have h1 : 2 * Real.pi / ε ≤ (Nat.ceil (2 * Real.pi / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * Real.pi / ε) : ℝ) ≤ (K : ℝ) := by
        have : Nat.ceil (2 * Real.pi / ε) ≤ K := le_trans (Nat.le_succ _) (le_max_right _ _)
        exact_mod_cast this
      have h3 : 2 * Real.pi / ε ≤ (K : ℝ) := h1.trans h2
      rw [div_le_iff₀ hε] at h3
      linarith
    set ζ : 𝕜 := rclikeExpI (𝕜 := 𝕜) (2 * Real.pi / (K : ℝ))
    have hζ_pow : ζ ^ K = 1 := by
      dsimp only [ζ]
      rw [rclikeExpI_pow hI, mul_div_cancel₀ _ hK_pos.ne']
      simp [rclikeExpI]
    have hζ_norm : ‖ζ‖ = 1 := rclikeExpI_norm hI _
    refine ⟨K, ζ, hK2, hζ_pow, hζ_norm, fun z ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; exact ⟨0, by simp⟩
    · have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
      set u : 𝕜 := ((‖z‖⁻¹ : ℝ) : 𝕜) * z
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hnz), inv_mul_cancel₀ hnz.ne']
      have hre_im : RCLike.re u ^ 2 + RCLike.im u ^ 2 = 1 := by
        have h := RCLike.norm_sq_eq_def (z := u)
        rw [hu_norm, one_pow, ← sq, ← sq] at h
        exact h.symm
      have hre_le : RCLike.re u ≤ 1 := by nlinarith [sq_nonneg (RCLike.im u)]
      have hre_ge : -1 ≤ RCLike.re u := by nlinarith [sq_nonneg (RCLike.im u)]
      set α : ℝ := Real.arccos (RCLike.re u)
      set θ : ℝ := if 0 ≤ RCLike.im u then α else 2 * Real.pi - α
      have hθ_nn : 0 ≤ θ := by
        dsimp only [θ]
        split_ifs
        · exact Real.arccos_nonneg _
        · linarith [Real.arccos_le_pi (RCLike.re u), Real.pi_pos]
      have hθ_le : θ ≤ 2 * Real.pi := by
        dsimp only [θ]
        split_ifs
        · linarith [Real.arccos_le_pi (RCLike.re u), Real.pi_pos]
        · linarith [Real.arccos_nonneg (RCLike.re u)]
      have hu_eq : u = rclikeExpI (𝕜 := 𝕜) θ := by
        rw [← RCLike.re_add_im u]
        dsimp only [rclikeExpI]
        have hcos_θ : Real.cos θ = RCLike.re u := by
          dsimp only [θ]
          split_ifs
          · exact Real.cos_arccos hre_ge hre_le
          · rw [Real.cos_two_pi_sub]; exact Real.cos_arccos hre_ge hre_le
        have hsin_α : Real.sin α = |RCLike.im u| := by
          dsimp only [α]
          rw [Real.sin_arccos, show 1 - RCLike.re u ^ 2 = RCLike.im u ^ 2 by linarith,
            Real.sqrt_sq_eq_abs]
        have hsin_θ : Real.sin θ = RCLike.im u := by
          dsimp only [θ]
          split_ifs with him
          · rw [hsin_α, abs_of_nonneg him]
          · push Not at him
            rw [Real.sin_two_pi_sub, hsin_α, abs_of_neg him, neg_neg]
        rw [hcos_θ, hsin_θ]
      set s : ℕ := ⌊θ * (K : ℝ) / (2 * Real.pi)⌋₊
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have harg_nn : 0 ≤ θ * (K : ℝ) / (2 * Real.pi) := by positivity
      have hs_le : (s : ℝ) ≤ θ * (K : ℝ) / (2 * Real.pi) := Nat.floor_le harg_nn
      have hs_lt : θ * (K : ℝ) / (2 * Real.pi) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiff_nn : 0 ≤ θ - (s : ℝ) * (2 * Real.pi / (K : ℝ)) := by
        rw [le_div_iff₀ h2pi_pos] at hs_le
        have hmul := (div_le_iff₀ hK_pos).2 hs_le
        have hrew : (s : ℝ) * (2 * Real.pi) / (K : ℝ) = (s : ℝ) * (2 * Real.pi / (K : ℝ)) := by
          ring
        linarith
      have hdiff_le : θ - (s : ℝ) * (2 * Real.pi / (K : ℝ)) ≤ 2 * Real.pi / (K : ℝ) := by
        rw [div_lt_iff₀ h2pi_pos] at hs_lt
        have hmul := (lt_div_iff₀ hK_pos).2 hs_lt
        have hrew : ((s : ℝ) + 1) * (2 * Real.pi) / (K : ℝ) =
            (s : ℝ) * (2 * Real.pi / (K : ℝ)) + 2 * Real.pi / (K : ℝ) := by ring
        linarith
      refine ⟨s, ?_⟩
      have hu_diff : ‖u - ζ ^ s‖ ≤ ε := by
        rw [hu_eq, rclikeExpI_pow hI]
        calc ‖rclikeExpI (𝕜 := 𝕜) θ - rclikeExpI (𝕜 := 𝕜) ((s : ℝ) * (2 * Real.pi / (K : ℝ)))‖
            ≤ |θ - (s : ℝ) * (2 * Real.pi / (K : ℝ))| := rclikeExpI_sub_norm_le hI _ _
          _ = θ - (s : ℝ) * (2 * Real.pi / (K : ℝ)) := abs_of_nonneg hdiff_nn
          _ ≤ 2 * Real.pi / (K : ℝ) := hdiff_le
          _ ≤ ε := hstep_le
      have hz_fac : z - ζ ^ s * ((‖z‖ : ℝ) : 𝕜) = (u - ζ ^ s) * ((‖z‖ : ℝ) : 𝕜) := by
        rw [sub_mul]
        dsimp only [u]
        rw [mul_assoc, mul_comm z, ← mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ hnz.ne',
          RCLike.ofReal_one, one_mul]
      rw [hz_fac, norm_mul, RCLike.norm_ofReal, abs_of_pos hnz]
      exact mul_le_mul_of_nonneg_right hu_diff hnz.le

end RootOfUnity


/-! ### Section 2: Positive `ℓ_p` approximation on a uniform net -/

section NonnegApprox

variable {𝕜 : Type*} [RCLike 𝕜]


private lemma rpow_two_div_bounds {p ε₁ : ℝ} (hp : 1 ≤ p) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 48) :
    (1 + ε₁) ^ (2 / p) ≤ 1 + 3 * ε₁ ∧ 1 - 3 * ε₁ ≤ (1 + ε₁) ^ (-(2 / p)) := by
  have hp_pos : 0 < p := by linarith
  have h1e_ge1 : 1 ≤ 1 + ε₁ := by linarith
  have h2p_le2 : 2 / p ≤ 2 := by rw [div_le_iff₀ hp_pos]; linarith
  have hpow_hi : (1 + ε₁) ^ (2 / p) ≤ (1 + ε₁) ^ 2 := by
    calc (1 + ε₁) ^ (2 / p) ≤ (1 + ε₁) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1e_ge1 h2p_le2
      _ = (1 + ε₁) ^ 2 := Real.rpow_two _
  have hpow_hi' : (1 + ε₁) ^ 2 ≤ 1 + 3 * ε₁ := by nlinarith
  refine ⟨hpow_hi.trans hpow_hi', ?_⟩
  rw [Real.rpow_neg (by linarith)]
  have hpos : 0 < (1 + ε₁) ^ (2 / p) := by positivity
  rw [le_inv_comm₀ (by linarith) hpos]
  refine (hpow_hi.trans hpow_hi').trans ?_
  rw [le_inv_comm₀ (by linarith) (by linarith), ← one_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- Finite strictly-positive `ℓ₁`-net on the nonnegative `ℓ_p` unit sphere in `ℝ^m`. -/
private lemma exists_pos_unit_sphere_net {m : ℕ} (hm : 1 ≤ m) {p η₁ : ℝ} (hp : 1 ≤ p)
    (hη₁ : 0 < η₁) (hη₁_q : η₁ ≤ 1 / 4) :
    ∃ Net : Finset (Fin m → ℝ),
      (∀ b ∈ Net, (∀ i, 0 < b i) ∧ (∀ i, b i ≤ 1) ∧ ∑ i : Fin m, (b i) ^ p = 1) ∧
      (∀ a : Fin m → ℝ, (∀ i, 0 ≤ a i) → ∑ i : Fin m, (a i) ^ p = 1 →
        ∃ b ∈ Net, ∑ i : Fin m, |a i - b i| ≤ η₁) := by
  classical
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have hp_pos : 0 < p := by linarith
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  set δ : ℝ := η₁ / (6 * (m : ℝ) ^ 2)
  have hδ : 0 < δ := by positivity
  let S_pos : Set (Fin m → ℝ) := {a | (∀ i, 0 ≤ a i) ∧ ∑ i : Fin m, (a i) ^ p = 1}
  have hS_sub : S_pos ⊆ Metric.closedBall (0 : Fin m → ℝ) 1 := by
    intro a ⟨ha_nn, ha_sum⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (ha_nn i)]
    have hle : (a i) ^ p ≤ 1 := by
      rw [← ha_sum]
      exact single_le_sum (fun j _ ↦ Real.rpow_nonneg (ha_nn j) p) (mem_univ i)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (ha_nn i) p) hle (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul (ha_nn i), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      Real.one_rpow] at h1
  have hS_closed : IsClosed S_pos := by
    have h1 : IsClosed {a : Fin m → ℝ | ∀ i, 0 ≤ a i} := by
      have : {a : Fin m → ℝ | ∀ i, 0 ≤ a i} = ⋂ i : Fin m, {a | 0 ≤ a i} := by ext a; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have hcont_sum : ∀ s : Finset (Fin m),
        Continuous (fun a : Fin m → ℝ ↦ ∑ i ∈ s, (a i) ^ p) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact ((continuous_apply j).rpow_const fun _ ↦ Or.inr hp_pos.le).add ih
    have h2 : IsClosed {a : Fin m → ℝ | ∑ i : Fin m, (a i) ^ p = 1} :=
      isClosed_eq (hcont_sum univ) continuous_const
    exact h1.inter h2
  have hS_comp : IsCompact S_pos := (isCompact_closedBall (0 : Fin m → ℝ) 1).of_isClosed_subset
    hS_closed hS_sub
  obtain ⟨Net₀S, hNet₀_sub, hNet₀_fin, hNet₀_cov⟩ :=
    hS_comp.elim_finite_subcover_image (b := S_pos) (c := fun y ↦ Metric.ball y (δ / 2))
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self (by linarith)))
  let perturb : (Fin m → ℝ) → (Fin m → ℝ) := fun y ↦
    let yp : Fin m → ℝ := fun i ↦ max (y i) (δ / 2)
    let R : ℝ := (∑ i : Fin m, (yp i) ^ p) ^ (1 / p)
    fun i ↦ yp i / R
  have hpert_prop (y : Fin m → ℝ) (hy : y ∈ S_pos) :
      (∀ i, 0 < perturb y i) ∧ (∀ i, perturb y i ≤ 1) ∧
      ∑ i : Fin m, (perturb y i) ^ p = 1 ∧
      ∑ i : Fin m, |perturb y i - y i| ≤ η₁ / 2 := by
    set yp : Fin m → ℝ := fun i ↦ max (y i) (δ / 2)
    have hyp_pos : ∀ i, 0 < yp i := fun i ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hyp_ge : ∀ i, y i ≤ yp i := fun i ↦ le_max_left _ _
    have hyp_diff : ∀ i, yp i - y i ≤ δ / 2 := fun i ↦ by
      dsimp only [yp]; rcases le_total (y i) (δ / 2) with h | h
      · rw [max_eq_right h]; linarith [hy.1 i]
      · rw [max_eq_left h]; linarith
    set R : ℝ := (∑ i : Fin m, (yp i) ^ p) ^ (1 / p)
    have hsum_pos : 0 < ∑ i : Fin m, (yp i) ^ p :=
      sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hyp_pos i) p) ⟨⟨0, hm_pos⟩, mem_univ _⟩
    have hR_pos : 0 < R := Real.rpow_pos_of_pos hsum_pos _
    have hR_ge1 : 1 ≤ R := by
      have h1 : 1 ≤ ∑ i : Fin m, (yp i) ^ p := by
        rw [← hy.2]
        exact sum_le_sum fun i _ ↦ Real.rpow_le_rpow (hy.1 i) (hyp_ge i) hp_pos.le
      have h2 := Real.rpow_le_rpow zero_le_one h1 (by positivity : 0 ≤ 1 / p)
      rwa [Real.one_rpow] at h2
    have hR_le : R ≤ 1 + (m : ℝ) * (δ / 2) := by
      have hp_to : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
      have hn_yp : ‖WithLp.toLp (ENNReal.ofReal p) yp‖ = R := by
        rw [PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos), hp_to]
        congr 1; refine sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_pos (hyp_pos i)]
      have hn_y : ‖WithLp.toLp (ENNReal.ofReal p) y‖ = 1 := by
        rw [PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos), hp_to]
        have heq : ∑ i : Fin m, ‖y i‖ ^ p = 1 := by
          rw [← hy.2]; refine sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (hy.1 i)]
        rw [heq, Real.one_rpow]
      have hn_sub : ‖WithLp.toLp (ENNReal.ofReal p) (yp - y)‖ ≤ (m : ℝ) * (δ / 2) := by
        rw [PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos), hp_to]
        have h1 : ∑ i : Fin m, ‖(yp - y) i‖ ^ p ≤ ∑ _i : Fin m, (δ / 2) ^ p :=
          sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _)
            (by rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hyp_ge i))]
                exact hyp_diff i) hp_pos.le
        calc (∑ i : Fin m, ‖(yp - y) i‖ ^ p) ^ (1 / p)
            ≤ ((m : ℝ) * (δ / 2) ^ p) ^ (1 / p) := by
              have h2 : ∑ _i : Fin m, (δ / 2) ^ p = (m : ℝ) * (δ / 2) ^ p := by simp
              rw [← h2]
              exact Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) h1 (by positivity)
          _ = (m : ℝ) ^ (1 / p) * (δ / 2) := by
              rw [Real.mul_rpow (Nat.cast_nonneg m) (by positivity),
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          _ ≤ (m : ℝ) * (δ / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have h1p : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp_pos.le
              calc (m : ℝ) ^ (1 / p) ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 h1p
                _ = (m : ℝ) := Real.rpow_one _
      have htri : WithLp.toLp (ENNReal.ofReal p) yp =
          WithLp.toLp (ENNReal.ofReal p) y + WithLp.toLp (ENNReal.ofReal p) (yp - y) := by
        ext i; simp
      have hle := norm_add_le (WithLp.toLp (ENNReal.ofReal p) y)
        (WithLp.toLp (ENNReal.ofReal p) (yp - y))
      rw [← htri, hn_yp, hn_y] at hle
      linarith
    have hpert_sum : ∑ i : Fin m, (perturb y i) ^ p = 1 := by
      have hRp : R ^ p = ∑ i : Fin m, (yp i) ^ p := by
        dsimp only [R]
        rw [← Real.rpow_mul hsum_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have heq : ∀ i : Fin m, (perturb y i) ^ p = (yp i) ^ p / R ^ p := fun i ↦
        Real.div_rpow (hyp_pos i).le hR_pos.le p
      simp_rw [heq, ← Finset.sum_div, hRp, div_self hsum_pos.ne']
    have hpert_le1 : ∀ i, perturb y i ≤ 1 := fun i ↦ by
      have hle : (perturb y i) ^ p ≤ 1 := by
        rw [← hpert_sum]
        exact single_le_sum (fun j _ ↦ Real.rpow_nonneg (div_nonneg (hyp_pos j).le hR_pos.le) p)
          (mem_univ i)
      have h1 := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_mul (div_nonneg (hyp_pos i).le hR_pos.le),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.one_rpow] at h1
    refine ⟨fun i ↦ div_pos (hyp_pos i) hR_pos, hpert_le1, hpert_sum, ?_⟩
    have hterm (i : Fin m) : |perturb y i - y i| ≤ (m : ℝ) * δ + δ / 2 := by
      have hy_le1 : y i ≤ 1 := by
        have h := hS_sub hy
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at h
        have hi := h i; rw [Real.norm_eq_abs, abs_of_nonneg (hy.1 i)] at hi; exact hi
      have hyp_le2 : yp i ≤ 2 := by
        dsimp only [yp]
        have hδ1 : δ / 2 ≤ 1 := by
          dsimp only [δ]
          have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            nlinarith
          have : η₁ / (6 * (m : ℝ) ^ 2) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith
        exact max_le (by linarith) (by linarith)
      have hd1 : |yp i / R - yp i| ≤ (m : ℝ) * δ := by
        have hsub : yp i / R - yp i = -(yp i * ((R - 1) / R)) := by field_simp [hR_pos.ne']; ring
        rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg (hyp_pos i).le
          (div_nonneg (by linarith) hR_pos.le))]
        have hdiv : (R - 1) / R ≤ (m : ℝ) * (δ / 2) := by
          rw [div_le_iff₀ hR_pos]; nlinarith
        calc yp i * ((R - 1) / R) ≤ 2 * ((m : ℝ) * (δ / 2)) :=
              mul_le_mul hyp_le2 hdiv (div_nonneg (by linarith) hR_pos.le) zero_le_two
          _ = (m : ℝ) * δ := by ring
      have hd2 : |yp i - y i| ≤ δ / 2 := by
        rw [abs_of_nonneg (sub_nonneg.2 (hyp_ge i))]; exact hyp_diff i
      calc |yp i / R - y i| ≤ |yp i / R - yp i| + |yp i - y i| := abs_sub_le _ _ _
        _ ≤ (m : ℝ) * δ + δ / 2 := add_le_add hd1 hd2
    calc ∑ i : Fin m, |perturb y i - y i|
        ≤ ∑ _i : Fin m, ((m : ℝ) * δ + δ / 2) := sum_le_sum fun i _ ↦ hterm i
      _ = (m : ℝ) * ((m : ℝ) * δ + δ / 2) := by simp; ring
      _ ≤ (m : ℝ) * ((m : ℝ) * δ + (m : ℝ) * δ) := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
      _ = 2 * (m : ℝ) ^ 2 * δ := by ring
      _ = η₁ / 3 := by dsimp only [δ]; field_simp [hm_rpos.ne']; ring
      _ ≤ η₁ / 2 := by linarith
  let Net : Finset (Fin m → ℝ) := hNet₀_fin.toFinset.image perturb
  refine ⟨Net, fun b hb ↦ ?_, fun a ha_nn ha_sum ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    have hyS : y ∈ S_pos := hNet₀_sub (hNet₀_fin.mem_toFinset.1 hy)
    exact ⟨(hpert_prop y hyS).1, (hpert_prop y hyS).2.1, (hpert_prop y hyS).2.2.1⟩
  · have hcov := hNet₀_cov (show a ∈ S_pos from ⟨ha_nn, ha_sum⟩)
    simp only [Set.mem_iUnion, exists_prop] at hcov
    obtain ⟨y, hy₀, hay_ball⟩ := hcov
    have hyS : y ∈ S_pos := hNet₀_sub hy₀
    have hb_mem : perturb y ∈ Net := mem_image_of_mem perturb (hNet₀_fin.mem_toFinset.2 hy₀)
    have hay_dist : ∀ i : Fin m, |a i - y i| ≤ δ / 2 := fun i ↦ by
      have h1 : ‖a - y‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hay_ball
      have h2 := norm_le_pi_norm (a - y) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at h2
      linarith
    refine ⟨perturb y, hb_mem, ?_⟩
    calc ∑ i : Fin m, |a i - perturb y i|
        ≤ ∑ i : Fin m, (|a i - y i| + |perturb y i - y i|) := by
          refine sum_le_sum fun i _ ↦ ?_
          have := abs_sub_le (a i) (y i) (perturb y i)
          rwa [abs_sub_comm (y i)] at this
      _ = (∑ i : Fin m, |a i - y i|) + ∑ i : Fin m, |perturb y i - y i| := sum_add_distrib
      _ ≤ (m : ℝ) * (δ / 2) + η₁ / 2 := by
          have h1 : ∑ i : Fin m, |a i - y i| ≤ (m : ℝ) * (δ / 2) := by
            calc ∑ i : Fin m, |a i - y i| ≤ ∑ _i : Fin m, (δ / 2) :=
                  sum_le_sum fun i _ ↦ hay_dist i
              _ = (m : ℝ) * (δ / 2) := by simp
          exact add_le_add h1 (hpert_prop y hyS).2.2.2
      _ ≤ η₁ := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hmd : (m : ℝ) * (δ / 2) ≤ η₁ / 2 := by
            dsimp only [δ]
            have : (m : ℝ) * (η₁ / (6 * (m : ℝ) ^ 2) / 2) = η₁ / (12 * (m : ℝ)) := by
              field_simp [hm_rpos.ne']; ring
            rw [this, div_le_div_iff₀ (by positivity) zero_lt_two]
            nlinarith
          linarith

/-- Positive `ℓ_p` approximation for symmetric power-law `ν`: there is a single lattice block `u`
with `ν.interleaveNorm u hu0` matching `(∑ (a i)^p)^(1/p)` within `(1 ± η)` for all nonnegative
`a : Fin m → ℝ`. -/
private lemma exists_nonneg_piLp_interleaveNorm (ν : SpreadingNorm 𝕜)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hFR : ν.FinRepIn X)
    (hsym : ν.IsSymmetric)
    {q₁ : ℝ} (hq₁ : 1 ≤ q₁) {C_q : ℝ≥0} (hCq : HasCotype X (ENNReal.ofReal q₁) C_q)
    {p : ℝ} (hp : 1 ≤ p)
    (hpow : ∀ S : Finset ℕ, ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p))
    {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) :
    ∃ (u : ℕ →₀ 𝕜) (hu0 : 0 < ν u),
      ∀ a : Fin m → ℝ, (∀ i, 0 ≤ a i) →
        (1 - η) * (∑ i : Fin m, (a i) ^ p) ^ (1 / p) ≤
          ν.interleaveNorm u hu0 (finToFinsupp fun i : Fin m ↦ ((a i : ℝ) : 𝕜)) ∧
        ν.interleaveNorm u hu0 (finToFinsupp fun i : Fin m ↦ ((a i : ℝ) : 𝕜)) ≤
          (1 + η) * (∑ i : Fin m, (a i) ^ p) ^ (1 / p) := by
  classical
  have hp_pos : 0 < p := by linarith
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  set η₁ : ℝ := min (η / 2) (1 / 4)
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by norm_num)
  have hη₁_le : η₁ ≤ η / 2 := min_le_left _ _
  have hη₁_q : η₁ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨Net, hNet_prop, hNet_cov⟩ := exists_pos_unit_sphere_net hm hp hη₁ hη₁_q
  set ε₁ : ℝ := η₁ / 12
  have hε₁ : 0 < ε₁ := by positivity
  set ε₂ : ℝ := η₁ / (4 * (m : ℝ))
  have hε₂ : 0 < ε₂ := by positivity
  have hsw_b (b : Fin m → ℝ) :
      b ∈ Net →
      ∃ (D : ℕ) (c₁ d₁ c₂ d₂ : Fin m → ℕ) (cL dL cU dU : ℕ),
        0 < D ∧
        (∀ i : Fin m, ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ) ≤ (D : ℝ) * (b i) ^ p ∧
          (D : ℝ) * (b i) ^ p ≤ ((2 ^ c₂ i * 3 ^ d₂ i : ℕ) : ℝ)) ∧
        2 ^ cL * 3 ^ dL ≤ ∑ i : Fin m, 2 ^ c₁ i * 3 ^ d₁ i ∧
        ∑ i : Fin m, 2 ^ c₂ i * 3 ^ d₂ i ≤ 2 ^ cU * 3 ^ dU ∧
        (1 + ε₁) ^ (-2 : ℝ) * (D : ℝ) ≤ ((2 ^ cL * 3 ^ dL : ℕ) : ℝ) ∧
        ((2 ^ cU * 3 ^ dU : ℕ) : ℝ) ≤ (1 + ε₁) ^ (2 : ℝ) * (D : ℝ) := fun hb ↦
    exists_two_three_tuple_approx hp hε₁ b (hNet_prop b hb).1 (hNet_prop b hb).2.2
  have hT_ex (b : Fin m → ℝ) (hb : b ∈ Net) :
      ∃ Tb : ℕ, ∃ (D : ℕ) (c₁ d₁ c₂ d₂ : Fin m → ℕ) (cL dL cU dU : ℕ),
        0 < D ∧
        (∀ i, c₁ i + 2 * d₁ i ≤ Tb) ∧ (∀ i, c₂ i + 2 * d₂ i ≤ Tb) ∧
        cL + 2 * dL ≤ Tb ∧ cU + 2 * dU ≤ Tb ∧
        (∀ i : Fin m, ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ) ≤ (D : ℝ) * (b i) ^ p ∧
          (D : ℝ) * (b i) ^ p ≤ ((2 ^ c₂ i * 3 ^ d₂ i : ℕ) : ℝ)) ∧
        2 ^ cL * 3 ^ dL ≤ ∑ i : Fin m, 2 ^ c₁ i * 3 ^ d₁ i ∧
        ∑ i : Fin m, 2 ^ c₂ i * 3 ^ d₂ i ≤ 2 ^ cU * 3 ^ dU ∧
        (1 + ε₁) ^ (-2 : ℝ) * (D : ℝ) ≤ ((2 ^ cL * 3 ^ dL : ℕ) : ℝ) ∧
        ((2 ^ cU * 3 ^ dU : ℕ) : ℝ) ≤ (1 + ε₁) ^ (2 : ℝ) * (D : ℝ) := by
    obtain ⟨D, c₁, d₁, c₂, d₂, cL, dL, cU, dU, hD, hbd, hL1, hU1, hL2, hU2⟩ := hsw_b b hb
    refine ⟨max (max (univ.sup fun i ↦ c₁ i + 2 * d₁ i) (univ.sup fun i ↦ c₂ i + 2 * d₂ i))
      (max (cL + 2 * dL) (cU + 2 * dU)),
      D, c₁, d₁, c₂, d₂, cL, dL, cU, dU, hD,
      fun i ↦ le_trans (le_sup (f := fun i ↦ c₁ i + 2 * d₁ i) (mem_univ i))
        (le_trans (le_max_left _ _) (le_max_left _ _)),
      fun i ↦ le_trans (le_sup (f := fun i ↦ c₂ i + 2 * d₂ i) (mem_univ i))
        (le_trans (le_max_right _ _) (le_max_left _ _)),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _),
      hbd, hL1, hU1, hL2, hU2⟩
  let T : ℕ := max 1 (Net.sup fun b ↦ if hb : b ∈ Net then Classical.choose (hT_ex b hb) else 0)
  have hT1 : 1 ≤ T := le_max_left _ _
  obtain ⟨r, hr1, hscale⟩ := exists_good_twoThree_scale ν hFR hq₁ hCq hp hpow hT1 hε₂
  let L := (r + 1) * T
  have hL1 : 1 ≤ L := by dsimp only [L]; nlinarith
  let u := twoThreeVec 𝕜 L (1 / p) (twoThreeLattice L)
  have hu0 : 0 < ν u := lt_of_lt_of_le zero_lt_one (ν.one_le_twoThreeVec_lattice hL1 _)
  refine ⟨u, hu0, fun a ha_nn ↦ ?_⟩
  let νb := ν.interleaveNorm u hu0
  have hε₁_le : ε₁ ≤ 1 / 48 := by dsimp only [ε₁]; linarith
  have hrpow_bds := rpow_two_div_bounds hp hε₁ hε₁_le
  have hme2 : (m : ℝ) * ε₂ = η₁ / 4 := by dsimp only [ε₂]; field_simp [hm_rpos.ne']
  have he2_le : ε₂ ≤ η₁ / 4 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : ε₂ ≤ (m : ℝ) * ε₂ := le_mul_of_one_le_left hε₂.le hm1
    linarith
  have h3ε₁ : 3 * ε₁ = η₁ / 4 := by dsimp only [ε₁]; ring
  have hprod_lo : 1 - η₁ ≤ (1 - 3 * ε₁) * (1 - ε₂) := by
    have h1 : (1 - η₁ / 4) * (1 - η₁ / 4) ≤ (1 - 3 * ε₁) * (1 - ε₂) := by
      rw [h3ε₁]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (1 - η₁ / 4) * (1 - η₁ / 4) - (1 - η₁) = η₁ / 2 + η₁ ^ 2 / 16 := by ring
    have h3 : 0 ≤ η₁ / 2 + η₁ ^ 2 / 16 := by positivity
    linarith
  have hNet_bounds (b : Fin m → ℝ) (hb : b ∈ Net) :
      1 - η₁ ≤ νb (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜)) ∧
      νb (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜)) ≤ 1 + η₁ := by
    have hTb_le : Classical.choose (hT_ex b hb) ≤ T := by
      refine le_trans ?_ (le_max_right 1 _)
      have h := le_sup (s := Net) (f := fun b ↦
        if hb : b ∈ Net then Classical.choose (hT_ex b hb) else 0) hb
      simpa [hb] using h
    obtain ⟨D, c₁, d₁, c₂, d₂, cL, dL, cU, dU, hD, hc1, hc2, hcL, hcU, hbd, hL1, hU1, hL2, hU2⟩ :=
      Classical.choose_spec (hT_ex b hb)
    have hlo := interleaveNorm_pos_lower_of_sandwich ν hsym hp hε₁ hm hr1 hT1 hD b
      (fun i ↦ (hNet_prop b hb).1 i |>.le) c₁ d₁ (fun i ↦ (hc1 i).trans hTb_le)
      (hcL.trans hTb_le) (fun i ↦ (hbd i).1) hL1 hL2 hscale hu0
    have hhi := interleaveNorm_pos_upper_of_sandwich ν hsym hp hε₁ hm hr1 hT1 hD b
      (fun i ↦ (hNet_prop b hb).1 i |>.le) (hNet_prop b hb).2.1 c₂ d₂
      (fun i ↦ (hc2 i).trans hTb_le) (hcU.trans hTb_le) (fun i ↦ (hbd i).2) hU1 hU2 hscale hu0
    constructor
    · calc 1 - η₁ ≤ (1 - 3 * ε₁) * (1 - ε₂) := hprod_lo
        _ ≤ (1 + ε₁) ^ (-(2 / p)) * (1 - ε₂) :=
            mul_le_mul_of_nonneg_right hrpow_bds.2 (by linarith)
        _ ≤ νb (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜)) := hlo
    · calc νb (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜))
          ≤ (1 + ε₁) ^ (2 / p) + (m : ℝ) * ε₂ := hhi
        _ ≤ (1 + 3 * ε₁) + η₁ / 4 := by linarith [hrpow_bds.1]
        _ ≤ 1 + η₁ := by linarith
  by_cases ha0 : ∑ i : Fin m, (a i) ^ p = 0
  · have hai0 : ∀ i : Fin m, a i = 0 := fun i ↦ by
      have hle : (a i) ^ p ≤ 0 := by
        rw [← ha0]; exact single_le_sum (fun j _ ↦ Real.rpow_nonneg (ha_nn j) p) (mem_univ i)
      have hge : 0 ≤ (a i) ^ p := Real.rpow_nonneg (ha_nn i) p
      have heq0 : (a i) ^ p = 0 := le_antisymm hle hge
      by_contra hne
      have hpos := Real.rpow_pos_of_pos (lt_of_le_of_ne (ha_nn i) (Ne.symm hne)) p
      linarith
    have hfa0 : finToFinsupp (fun i : Fin m ↦ ((a i : ℝ) : 𝕜)) = 0 := by
      ext k; simp [finToFinsupp_apply, hai0]
    rw [ha0, Real.zero_rpow (by positivity), mul_zero, mul_zero, hfa0, νb.map_zero]
    exact ⟨le_rfl, le_rfl⟩
  · have hsum_pos : 0 < ∑ i : Fin m, (a i) ^ p :=
      lt_of_le_of_ne (sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha_nn i) p) (Ne.symm ha0)
    set Np : ℝ := (∑ i : Fin m, (a i) ^ p) ^ (1 / p)
    have hNp_pos : 0 < Np := Real.rpow_pos_of_pos hsum_pos _
    let a' : Fin m → ℝ := fun i ↦ a i / Np
    have ha'_nn : ∀ i : Fin m, 0 ≤ a' i := fun i ↦ div_nonneg (ha_nn i) hNp_pos.le
    have ha'_sum : ∑ i : Fin m, (a' i) ^ p = 1 := by
      have hNp_p : Np ^ p = ∑ i : Fin m, (a i) ^ p := by
        dsimp only [Np]; rw [← Real.rpow_mul hsum_pos.le, one_div_mul_cancel hp_pos.ne',
          Real.rpow_one]
      have heq (i : Fin m) : (a' i) ^ p = (a i) ^ p / Np ^ p :=
        Real.div_rpow (ha_nn i) hNp_pos.le p
      simp_rw [heq, ← Finset.sum_div, hNp_p, div_self hsum_pos.ne']
    obtain ⟨b, hb_mem, hdiff_sum⟩ := hNet_cov a' ha'_nn ha'_sum
    have hlip :
        |νb (finToFinsupp fun i : Fin m ↦ ((a' i : ℝ) : 𝕜)) -
          νb (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜))| ≤ η₁ := by
      calc |νb (finToFinsupp fun i : Fin m ↦ ((a' i : ℝ) : 𝕜)) -
            νb (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜))|
          ≤ νb (finToFinsupp (fun i : Fin m ↦ ((a' i : ℝ) : 𝕜)) -
              finToFinsupp (fun i : Fin m ↦ ((b i : ℝ) : 𝕜))) := νb.abs_sub_le _ _
        _ = νb (finToFinsupp fun i : Fin m ↦ (((a' i - b i : ℝ) : 𝕜))) := by
            rw [← finToFinsupp_sub]; congr 2; ext i; simp
        _ ≤ ∑ k ∈ (finToFinsupp fun i : Fin m ↦ (((a' i - b i : ℝ) : 𝕜))).support,
              ‖(finToFinsupp fun i : Fin m ↦ (((a' i - b i : ℝ) : 𝕜))) k‖ :=
            νb.le_sum_norm _
        _ ≤ ∑ k ∈ range m,
              ‖(finToFinsupp fun i : Fin m ↦ (((a' i - b i : ℝ) : 𝕜))) k‖ :=
            sum_le_sum_of_subset_of_nonneg (finToFinsupp_support_subset _)
              fun _ _ _ ↦ norm_nonneg _
        _ = ∑ i : Fin m, |a' i - b i| := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine sum_congr rfl fun i _ ↦ ?_
            simp only [finToFinsupp_apply, i.isLt, ↓reduceDIte, RCLike.norm_ofReal]
        _ ≤ η₁ := hdiff_sum
    have hbb := hNet_bounds b hb_mem
    have ha'_lo : 1 - η ≤ νb (finToFinsupp fun i : Fin m ↦ ((a' i : ℝ) : 𝕜)) := by
      linarith [(abs_le.1 hlip).1]
    have ha'_hi : νb (finToFinsupp fun i : Fin m ↦ ((a' i : ℝ) : 𝕜)) ≤ 1 + η := by
      linarith [(abs_le.1 hlip).2]
    have hscale_a : finToFinsupp (fun i : Fin m ↦ ((a i : ℝ) : 𝕜)) =
        ((Np : ℝ) : 𝕜) • finToFinsupp (fun i : Fin m ↦ ((a' i : ℝ) : 𝕜)) := by
      ext k
      rw [smul_apply, smul_eq_mul, finToFinsupp_apply, finToFinsupp_apply]
      split_ifs with hk
      · dsimp only [a']
        rw [← RCLike.ofReal_mul, mul_div_cancel₀ _ hNp_pos.ne']
      · simp
    rw [hscale_a, νb.smul, RCLike.norm_ofReal, abs_of_pos hNp_pos, mul_comm Np]
    exact ⟨mul_le_mul_of_nonneg_right ha'_lo hNp_pos.le,
      mul_le_mul_of_nonneg_right ha'_hi hNp_pos.le⟩

end NonnegApprox

/-! ### Section 4: Link 6a (`ℓ_p` from symmetric power norm) and Link 6b (interior cotype) -/

section InteriorCotype

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Link 6a**: from a symmetric, `ζ`-unconditional spreading norm `ν` finitely representable
in `X` with exact power law `ν (indicatorVec 𝕜 S) = |S|^(1/p)` (`1 ≤ p`) and finite cotype `q₁`
of `X`, constructs `(1 ± δ)`-embeddings of `PiLp (ENNReal.ofReal p) (Fin m → 𝕜)` into `X`
provided `ζ` approximates phases within `θ` with `θ * m ≤ δ / 8`. -/
private lemma exists_piLp_embedding_of_symmetric_power_norm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (ν : SpreadingNorm 𝕜) (hFR : ν.FinRepIn X) (hsym : ν.IsSymmetric)
    {ζ : 𝕜} (hζ : ν.IsPhaseUncond ζ) {θ : ℝ} (_hθ : 0 ≤ θ)
    (hζ_approx : ∀ z : 𝕜, ∃ s : ℕ, ‖z - ζ ^ s * ((‖z‖ : ℝ) : 𝕜)‖ ≤ θ * ‖z‖)
    {q₁ : ℝ} (hq₁ : 1 ≤ q₁) {C_q : ℝ≥0} (hCq : HasCotype X (ENNReal.ofReal q₁) C_q)
    {p : ℝ} (hp : 1 ≤ p)
    (hpow : ∀ S : Finset ℕ, ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p))
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (hθm : θ * (m : ℝ) ≤ δ / 8) :
    ∃ T : PiLp (ENNReal.ofReal p) (fun _ : Fin m ↦ 𝕜) →L[𝕜] X,
      ∀ x, (1 - δ) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + δ) * ‖x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have hp_pos : 0 < p := by linarith
  have hp_to : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  set η : ℝ := min (δ / 8) (1 / 8)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ δ / 8 := min_le_left _ _
  have hη_8 : η ≤ 1 / 8 := min_le_right _ _
  obtain ⟨u, hu0, hu_approx⟩ :=
    exists_nonneg_piLp_interleaveNorm ν hFR hsym hq₁ hCq hp hpow hm hη
  let νb := ν.interleaveNorm u hu0
  have hνb_FR : νb.FinRepIn X := ν.interleaveNorm_finRepIn hFR u hu0
  have hνb_ζ : νb.IsPhaseUncond ζ := ν.interleaveNorm_isPhaseUncond hζ u hu0
  have hνb_bounds (z : Fin m → 𝕜) :
      (1 - δ / 4) * (∑ i : Fin m, ‖z i‖ ^ p) ^ (1 / p) ≤ νb (finToFinsupp z) ∧
      νb (finToFinsupp z) ≤ (1 + δ / 4) * (∑ i : Fin m, ‖z i‖ ^ p) ^ (1 / p) := by
    let s : Fin m → ℕ := fun i ↦ Classical.choose (hζ_approx (z i))
    have hs_spec (i : Fin m) : ‖z i - ζ ^ s i * ((‖z i‖ : ℝ) : 𝕜)‖ ≤ θ * ‖z i‖ :=
      Classical.choose_spec (hζ_approx (z i))
    let w : Fin m → 𝕜 := fun i ↦ ζ ^ s i * ((‖z i‖ : ℝ) : 𝕜)
    let r : Fin m → 𝕜 := fun i ↦ ((‖z i‖ : ℝ) : 𝕜)
    have hνw_eq : νb (finToFinsupp w) = νb (finToFinsupp r) := by
      let s' : ℕ → ℕ := fun k ↦ if hk : k < m then s ⟨k, hk⟩ else 0
      have hmul : finToFinsupp w = mulPhase ζ s' (finToFinsupp r) := by
        ext k
        rw [mulPhase_apply, finToFinsupp_apply, finToFinsupp_apply]
        split_ifs with hk
        · simp [w, r, s', hk]
        · simp
      rw [hmul, hνb_ζ]
    set Np : ℝ := (∑ i : Fin m, ‖z i‖ ^ p) ^ (1 / p)
    have hcoord_le (i : Fin m) : ‖z i‖ ≤ Np := by
      have hle : ‖z i‖ ^ p ≤ ∑ j : Fin m, ‖z j‖ ^ p :=
        single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (mem_univ i)
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hle
        (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
    have hdiff_le : |νb (finToFinsupp z) - νb (finToFinsupp r)| ≤ (δ / 8) * Np := by
      rw [← hνw_eq]
      calc |νb (finToFinsupp z) - νb (finToFinsupp w)|
          ≤ νb (finToFinsupp z - finToFinsupp w) := νb.abs_sub_le _ _
        _ = νb (finToFinsupp (z - w)) := by rw [finToFinsupp_sub]
        _ ≤ ∑ k ∈ (finToFinsupp (z - w)).support, ‖finToFinsupp (z - w) k‖ := νb.le_sum_norm _
        _ ≤ ∑ k ∈ range m, ‖finToFinsupp (z - w) k‖ :=
            sum_le_sum_of_subset_of_nonneg (finToFinsupp_support_subset _)
              fun _ _ _ ↦ norm_nonneg _
        _ = ∑ i : Fin m, ‖z i - w i‖ := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine sum_congr rfl fun i _ ↦ ?_
            simp [finToFinsupp_apply, i.isLt]
        _ ≤ ∑ i : Fin m, θ * ‖z i‖ := sum_le_sum fun i _ ↦ hs_spec i
        _ ≤ ∑ _i : Fin m, θ * Np := sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hcoord_le i) _hθ
        _ = θ * (m : ℝ) * Np := by simp; ring
        _ ≤ (δ / 8) * Np := mul_le_mul_of_nonneg_right hθm (by positivity)
    have hr_ap := hu_approx (fun i ↦ ‖z i‖) (fun i ↦ norm_nonneg _)
    have hNp_nn : 0 ≤ Np := by positivity
    constructor
    · linarith [(abs_le.1 hdiff_le).1, hr_ap.1, mul_le_mul_of_nonneg_right hη_le hNp_nn]
    · linarith [(abs_le.1 hdiff_le).2, hr_ap.2, mul_le_mul_of_nonneg_right hη_le hNp_nn]
  set δ' : ℝ := min (δ / 4) (1 / 4)
  have hδ' : 0 < δ' := lt_min (by positivity) (by norm_num)
  obtain ⟨y, hy⟩ := hνb_FR m hδ'
  let f_lin : PiLp (ENNReal.ofReal p) (fun _ : Fin m ↦ 𝕜) →ₗ[𝕜] X :=
    { toFun := fun x ↦ ∑ i : Fin m, x i • y i
      map_add' := fun x₁ x₂ ↦ by
        simp only [PiLp.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sum] }
  have hnorm_eq (x : PiLp (ENNReal.ofReal p) (fun _ : Fin m ↦ 𝕜)) :
      ‖x‖ = (∑ i : Fin m, ‖x i‖ ^ p) ^ (1 / p) := by
    rw [PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos), hp_to]
  have hbounds (x : PiLp (ENNReal.ofReal p) (fun _ : Fin m ↦ 𝕜)) :
      (1 - δ) * ‖x‖ ≤ ‖f_lin x‖ ∧ ‖f_lin x‖ ≤ (1 + δ) * ‖x‖ := by
    have h1 := hy x.ofLp
    have h2 := hνb_bounds x.ofLp
    rw [← hnorm_eq x] at h2
    have hδ'_le : δ' ≤ δ / 4 := min_le_left _ _
    have hδ'_q : δ' ≤ 1 / 4 := min_le_right _ _
    have hnx : 0 ≤ ‖x‖ := norm_nonneg x
    constructor
    · by_cases hδ1 : δ ≤ 1
      · calc (1 - δ) * ‖x‖ ≤ (1 - δ') * (1 - δ / 4) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (by nlinarith) hnx
          _ = (1 - δ') * ((1 - δ / 4) * ‖x‖) := by ring
          _ ≤ (1 - δ') * νb (finToFinsupp x.ofLp) :=
              mul_le_mul_of_nonneg_left h2.1 (by linarith)
          _ ≤ ‖f_lin x‖ := h1.1
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hnx).trans (norm_nonneg _)
    · calc ‖f_lin x‖ ≤ (1 + δ') * νb (finToFinsupp x.ofLp) := h1.2
        _ ≤ (1 + δ') * ((1 + δ / 4) * ‖x‖) := mul_le_mul_of_nonneg_left h2.2 (by linarith)
        _ = (1 + δ') * (1 + δ / 4) * ‖x‖ := by ring
        _ ≤ (1 + δ) * ‖x‖ := mul_le_mul_of_nonneg_right (by nlinarith) hnx
  refine ⟨f_lin.mkContinuous (1 + δ) fun x ↦ (hbounds x).2, fun x ↦ hbounds x⟩

/-- Monotonicity of finite-dimensional `PiLp` norms: `‖x‖_{r₂} ≤ ‖x‖_{r₁}` for `1 ≤ r₁ ≤ r₂`. -/
private lemma piLp_le_of_le_real {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (h : r₁ ≤ r₂)
    (x : Fin n → 𝕜) :
    ‖WithLp.toLp (ENNReal.ofReal r₂) x‖ ≤ ‖WithLp.toLp (ENNReal.ofReal r₁) x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal r₁) := ⟨ENNReal.one_le_ofReal.2 hr₁⟩
  have : Fact (1 ≤ ENNReal.ofReal r₂) := ⟨ENNReal.one_le_ofReal.2 (hr₁.trans h)⟩
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have h1 : (ENNReal.ofReal r₁).toReal = r₁ := ENNReal.toReal_ofReal hr₁_pos.le
  have h2 : (ENNReal.ofReal r₂).toReal = r₂ := ENNReal.toReal_ofReal hr₂_pos.le
  set N₁ := ‖WithLp.toLp (ENNReal.ofReal r₁) x‖
  have hN₁_nn : 0 ≤ N₁ := norm_nonneg _
  have hN₁_pow : N₁ ^ r₁ = ∑ i : Fin n, ‖x i‖ ^ r₁ := by
    dsimp only [N₁]
    rw [PiLp.norm_eq_sum (by rw [h1]; exact hr₁_pos), h1,
      ← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hr₁_pos.ne', Real.rpow_one]
  have hle_coord (i : Fin n) : ‖x i‖ ≤ N₁ := by
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) hN₁_nn hr₁_pos).1 ?_
    rw [hN₁_pow]
    exact single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (mem_univ i)
  have hsplit (t : ℝ) (ht : 0 ≤ t) : t ^ r₂ = t ^ (r₂ - r₁) * t ^ r₁ := by
    rw [← Real.rpow_add' ht (by linarith), sub_add_cancel]
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) hN₁_nn hr₂_pos).1 ?_
  have hN₂_pow : ‖WithLp.toLp (ENNReal.ofReal r₂) x‖ ^ r₂ = ∑ i : Fin n, ‖x i‖ ^ r₂ := by
    rw [PiLp.norm_eq_sum (by rw [h2]; exact hr₂_pos), h2,
      ← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hr₂_pos.ne', Real.rpow_one]
  rw [hN₂_pow]
  calc ∑ i : Fin n, ‖x i‖ ^ r₂
      ≤ ∑ i : Fin n, N₁ ^ (r₂ - r₁) * ‖x i‖ ^ r₁ := sum_le_sum fun i _ ↦ by
        rw [hsplit _ (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hle_coord i) (sub_nonneg.2 h))
          (Real.rpow_nonneg (norm_nonneg _) _)
    _ = N₁ ^ r₂ := by rw [← mul_sum, ← hN₁_pow, ← hsplit _ hN₁_nn]

/-- Hölder reverse comparison on `Fin n`: `‖x‖_{r₁} ≤ n^(1/r₁ - 1/r₂) * ‖x‖_{r₂}`. -/
private lemma piLp_le_mul_of_le_real {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (h : r₁ ≤ r₂)
    (x : Fin n → 𝕜) :
    ‖WithLp.toLp (ENNReal.ofReal r₁) x‖ ≤
      (n : ℝ) ^ (1 / r₁ - 1 / r₂) * ‖WithLp.toLp (ENNReal.ofReal r₂) x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal r₁) := ⟨ENNReal.one_le_ofReal.2 hr₁⟩
  have : Fact (1 ≤ ENNReal.ofReal r₂) := ⟨ENNReal.one_le_ofReal.2 (hr₁.trans h)⟩
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx1 : WithLp.toLp (ENNReal.ofReal r₁) x = 0 := Subsingleton.elim _ _
    have hx2 : WithLp.toLp (ENNReal.ofReal r₂) x = 0 := Subsingleton.elim _ _
    simp [hx1, hx2]
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have h1 : (ENNReal.ofReal r₁).toReal = r₁ := ENNReal.toReal_ofReal hr₁_pos.le
  have h2 : (ENNReal.ofReal r₂).toReal = r₂ := ENNReal.toReal_ofReal hr₂_pos.le
  set p := r₂ / r₁
  have hp_gt : 1 < p := (one_lt_div hr₁_pos).2 hlt
  set q := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt, ?_⟩
    dsimp [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring
  have hhold := Real.inner_le_Lp_mul_Lq univ (fun i : Fin n ↦ ‖x i‖ ^ r₁)
    (fun _ : Fin n ↦ (1 : ℝ)) hpq
  have hhold' : ∑ i : Fin n, ‖x i‖ ^ r₁ ≤
      (∑ i : Fin n, ‖x i‖ ^ r₂) ^ (1 / p) * (n : ℝ) ^ (1 / q) := by
    convert hhold using 1
    · refine sum_congr rfl fun i _ ↦ by simp
    · congr 1
      · congr 1; refine sum_congr rfl fun i _ ↦ ?_
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _),
          show r₁ * p = r₂ by dsimp [p]; field_simp [hr₁_pos.ne']]
      · simp [Real.one_rpow]
  rw [PiLp.norm_eq_sum (by rw [h1]; exact hr₁_pos),
    PiLp.norm_eq_sum (by rw [h2]; exact hr₂_pos), h1, h2]
  calc (∑ i : Fin n, ‖x i‖ ^ r₁) ^ (1 / r₁)
      ≤ ((∑ i : Fin n, ‖x i‖ ^ r₂) ^ (1 / p) * (n : ℝ) ^ (1 / q)) ^ (1 / r₁) :=
        Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hhold' (by positivity)
    _ = ((∑ i : Fin n, ‖x i‖ ^ r₂) ^ (1 / p)) ^ (1 / r₁) * ((n : ℝ) ^ (1 / q)) ^ (1 / r₁) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = (n : ℝ) ^ (1 / r₁ - 1 / r₂) * (∑ i : Fin n, ‖x i‖ ^ r₂) ^ (1 / r₂) := by
        rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (Nat.cast_nonneg n), mul_comm]
        congr 1
        · congr 1; dsimp [q, p]; field_simp [hr₁_pos.ne', hr₂_pos.ne', show r₂ - r₁ ≠ 0 by linarith]
        · congr 1; dsimp [p]; field_simp [hr₁_pos.ne', hr₂_pos.ne']

/-- **Link 6b (Maurey--Pisier interior cotype embedding)**: if `2 < q₀`, `X` has no cotype
`r ∈ [2, q₀)`, and `X` has cotype `r` for every `r > q₀`, then `PiLp (ENNReal.ofReal q₀)
(Fin n → 𝕜)` embeds `(1 ± ε)`-isometrically into `X` for every `n` and `ε > 0`. -/
theorem exists_piLp_embedding_of_interior_cotype
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
    {q₀ : ℝ} (hq₀ : 2 < q₀)
    (hno : ∀ r : ℝ, 2 ≤ r → r < q₀ → ¬∃ C : ℝ≥0, HasCotype X (ENNReal.ofReal r) C)
    (hyes : ∀ r : ℝ, q₀ < r → ∃ C : ℝ≥0, HasCotype X (ENNReal.ofReal r) C)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : PiLp (ENNReal.ofReal q₀) (fun _ : Fin n ↦ 𝕜) →L[𝕜] X,
      ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  have hq₀1 : 1 ≤ q₀ := by linarith
  have : Fact (1 ≤ ENNReal.ofReal q₀) := ⟨ENNReal.one_le_ofReal.2 hq₀1⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  have hq₀_pos : 0 < q₀ := by linarith
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  have hδ_q : δ ≤ 1 / 4 := min_le_right _ _
  set θ : ℝ := δ / (8 * (n : ℝ))
  have hθ : 0 < θ := by positivity
  obtain ⟨K, ζ, hK2, hζ_pow, hζ_norm, hζ_approx⟩ := exists_root_of_unity_approx (𝕜 := 𝕜) hθ
  have hcont : ContinuousAt (fun t : ℝ ↦ (n : ℝ) ^ t) 0 :=
    Real.continuousAt_const_rpow hn_rpos.ne'
  obtain ⟨τ, hτ_pos, hτ⟩ := Metric.continuousAt_iff.mp hcont δ hδ
  set gap : ℝ := 1 / 2 - 1 / q₀
  have hgap : 0 < gap := by
    have : 1 / q₀ < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hq₀
    dsimp only [gap]; linarith
  set ε₀ : ℝ := min (min (gap / 4) (τ / 4)) ((1 - 1 / q₀) / 4)
  have h1q_lt : 1 / q₀ < 1 := by
    have : 1 / q₀ < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hq₀
    linarith
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  have h2ε₀ : 2 * ε₀ < 1 / 2 - 1 / q₀ := by
    have : ε₀ ≤ gap / 4 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [gap] at this; linarith
  have h3ε₀_lt_τ : 3 * ε₀ < τ := by
    have : ε₀ ≤ τ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hα'_le1 : 1 / q₀ + 3 * ε₀ ≤ 1 := by
    have : ε₀ ≤ (1 - 1 / q₀) / 4 := min_le_right _ _
    linarith
  have hpow_n : (n : ℝ) ^ (3 * ε₀) ≤ 1 + δ := by
    have hd : dist ((n : ℝ) ^ (3 * ε₀)) ((n : ℝ) ^ (0 : ℝ)) < δ :=
      hτ (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; exact h3ε₀_lt_τ)
    rw [Real.rpow_zero, Real.dist_eq, abs_lt] at hd
    linarith
  obtain ⟨C_q, hCq⟩ := hyes (q₀ + 1) (by linarith)
  have hq₁ : 1 ≤ q₀ + 1 := by linarith
  -- Chain Links 2, 3, 4, 5:
  obtain ⟨μ₀, C₀, hC₀, hμ₀_FR, hμ₀_up⟩ :=
    PaperLib.exists_spreadingNorm_of_no_cotype (𝕜 := 𝕜) hq₀ hε₀_pos h2ε₀ hno
  obtain ⟨μ_K, hμK_FR, hμK_ζ, hμK_up⟩ :=
    exists_zeta_unconditional_spreadingNorm μ₀ hμ₀_FR hq₁ hCq
      (α := 1 / q₀ + 2 * ε₀) (α' := 1 / q₀ + 3 * ε₀) (by linarith) hC₀ hμ₀_up hK2 hζ_pow hζ_norm
  obtain ⟨p, hp_lo, _hp_hi, ν, hν_FR, hν_ζ, hν_pow⟩ :=
    exists_power_spreadingNorm μ_K hμK_FR hμK_ζ hq₁ hCq
      (by positivity : 0 < 1 / q₀ + 3 * ε₀) hα'_le1 (by positivity : (0 : ℝ) < (K : ℝ)) hμK_up
  have hp1 : 1 ≤ p :=
    (one_le_one_div (by positivity : 0 < 1 / q₀ + 3 * ε₀) hα'_le1).trans hp_lo
  have hp_pos : 0 < p := by linarith
  obtain ⟨ν_sym, hνs_FR, hνs_ζ, hνs_sym, hνs_pow⟩ :=
    exists_symmetric_power_spreadingNorm ν hν_FR hν_ζ hp1 hν_pow
  -- Pin down `p ≤ q₀` from `hyes` + `constBlock_ge_of_cotype`:
  have hp_le_q₀ : p ≤ q₀ := by
    refine le_of_forall_pos_le_add fun s hs ↦ ?_
    obtain ⟨C_r, hCr⟩ := hyes (q₀ + s) (by linarith)
    have hr1 : 1 ≤ q₀ + s := by linarith
    have hr_pos : 0 < q₀ + s := by linarith
    by_contra hlt
    push Not at hlt
    have hinv_pos : 0 < 1 / (q₀ + s) - 1 / p :=
      sub_pos.2 (one_div_lt_one_div_of_lt hr_pos hlt)
    have hC_nn : (0 : ℝ) ≤ 2 * (C_r : ℝ) := by positivity
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (max ((2 * (C_r : ℝ) + 1) ^ (1 / (1 / (q₀ + s) - 1 / p))) 1)
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one
      ((le_max_right _ _).trans hM_gt.le)
    have hcot := ν_sym.constBlock_ge_of_cotype hνs_FR hr1 hCr M
    have hcb : ν_sym (constBlock 𝕜 M) = (M : ℝ) ^ (1 / p) := by
      have h1 := ν_sym.indicatorVec_eq_constBlock (range M)
      rw [card_range] at h1
      rw [← h1, hνs_pow, card_range]
    rw [hcb] at hcot
    have hdiv : (M : ℝ) ^ (1 / (q₀ + s) - 1 / p) ≤ 2 * (C_r : ℝ) := by
      rw [Real.rpow_sub hM_pos, div_le_iff₀ (Real.rpow_pos_of_pos hM_pos _)]
      linarith
    have hpow_gt : 2 * (C_r : ℝ) + 1 < (M : ℝ) ^ (1 / (q₀ + s) - 1 / p) := by
      have h1 : (2 * (C_r : ℝ) + 1) ^ (1 / (1 / (q₀ + s) - 1 / p)) < (M : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) hM_gt
      have h2 := Real.rpow_lt_rpow (by positivity) h1 hinv_pos
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hinv_pos.ne', Real.rpow_one] at h2
    linarith
  -- Apply Link 6a at exponent `p` and compare `PiLp (ofReal p)` with `PiLp (ofReal q₀)`:
  have hθn : θ * (n : ℝ) ≤ δ / 8 := by
    dsimp only [θ]; field_simp [hn_rpos.ne']; exact le_rfl
  obtain ⟨T₀, hT₀⟩ := exists_piLp_embedding_of_symmetric_power_norm ν_sym hνs_FR hνs_sym hνs_ζ
    hθ.le hζ_approx hq₁ hCq hp1 hνs_pow hn hδ hθn
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  let e_p := PiLp.continuousLinearEquiv (ENNReal.ofReal p) 𝕜 (fun _ : Fin n ↦ 𝕜)
  let e_q := PiLp.continuousLinearEquiv (ENNReal.ofReal q₀) 𝕜 (fun _ : Fin n ↦ 𝕜)
  let equiv : PiLp (ENNReal.ofReal q₀) (fun _ : Fin n ↦ 𝕜) →L[𝕜]
      PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜) :=
    e_p.symm.toContinuousLinearMap.comp e_q.toContinuousLinearMap
  have heq_apply (x : PiLp (ENNReal.ofReal q₀) (fun _ : Fin n ↦ 𝕜)) :
      equiv x = WithLp.toLp (ENNReal.ofReal p) x.ofLp := rfl
  have hexp_le : 1 / p - 1 / q₀ ≤ 3 * ε₀ := by
    have h1 : 1 / p ≤ 1 / q₀ + 3 * ε₀ := by
      have := one_div_le_one_div_of_le (by positivity : 0 < 1 / (1 / q₀ + 3 * ε₀)) hp_lo
      rwa [one_div_one_div] at this
    linarith
  have hn_pow_le : (n : ℝ) ^ (1 / p - 1 / q₀) ≤ 1 + δ := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact (Real.rpow_le_rpow_of_exponent_le hn1 hexp_le).trans hpow_n
  refine ⟨T₀.comp equiv, fun x ↦ ?_⟩
  have hx_eq : x = WithLp.toLp (ENNReal.ofReal q₀) x.ofLp := rfl
  have hlo_norm : ‖x‖ ≤ ‖equiv x‖ := by
    rw [heq_apply]; exact hx_eq ▸ piLp_le_of_le_real hp1 hp_le_q₀ x.ofLp
  have hhi_norm : ‖equiv x‖ ≤ (1 + δ) * ‖x‖ := by
    rw [heq_apply]
    exact (piLp_le_mul_of_le_real hp1 hp_le_q₀ x.ofLp).trans
      (mul_le_mul_of_nonneg_right hn_pow_le (norm_nonneg _))
  have h1 := (hT₀ (equiv x)).1
  have h2 := (hT₀ (equiv x)).2
  constructor
  · calc (1 - ε) * ‖x‖ ≤ (1 - δ) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
      _ ≤ (1 - δ) * ‖equiv x‖ := mul_le_mul_of_nonneg_left hlo_norm (by linarith)
      _ ≤ ‖T₀ (equiv x)‖ := h1
  · calc ‖T₀ (equiv x)‖ ≤ (1 + δ) * ‖equiv x‖ := h2
      _ ≤ (1 + δ) * ((1 + δ) * ‖x‖) := mul_le_mul_of_nonneg_left hhi_norm (by linarith)
      _ = (1 + δ) * (1 + δ) * ‖x‖ := by ring
      _ ≤ (1 + ε) * ‖x‖ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg x)

end InteriorCotype

end TauCeti

end
