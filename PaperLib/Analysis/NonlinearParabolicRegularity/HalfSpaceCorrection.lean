module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicMollifier

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Half-Space Boundary Correction for Linear Parabolic Schauder Estimates

Constructs the classical parabolic boundary-collar correction `W` on the closed half-space
`{y | 0 ≤ y_{n-1}} × [-1, 0]` matching a prescribed `C^{0,α}` boundary datum `g` on
`{y_{n-1} = 0} × [-1, 0]` with `g(·, -1) = 0` via `W = DW = ∂_t W = 0` and
`D²_{ij} W = δ_{i,n-1} δ_{j,n-1} g` along `{y_{n-1} = 0}`, with `W(·, -1) = 0` and uniform
`C^{2,α}` control by `C(n, α) (M_g + H_g)`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Metric Set Topology MeasureTheory
open scoped ContDiff NNReal Interval

variable {n : ℕ}

section HalfSpaceCorrection

/-! ### Section 4: Unified extension `mollifyExt` and `C^{0,α}` estimates -/

private def kernelMass (_ : 0 < n) (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..1, σ τ) * ∏ j ∈ Finset.range (n - 1), ∫ s in (-1 : ℝ)..1, κ j s

private def mollifyExt (hn : 0 < n) (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  if 0 < y (lastIdx hn)
  then mollifyAux hn (n - 1) κ σ (y (lastIdx hn)) G y t
  else kernelMass hn κ σ * G y t

private lemma mollifyExt_pos (hn : 0 < n) (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : 0 < y (lastIdx hn)) (t : ℝ) :
    mollifyExt hn κ σ G y t = mollifyAux hn (n - 1) κ σ (y (lastIdx hn)) G y t := by
  simp [mollifyExt, hy]

private lemma mollifyExt_zero (hn : 0 < n) (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y (lastIdx hn) = 0) (t : ℝ) :
    mollifyExt hn κ σ G y t = kernelMass hn κ σ * G y t := by
  simp [mollifyExt, hy]

private lemma abs_mollifyExt_le (hn : 0 < n) {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hκ : ∀ j < n - 1, Continuous (κ j)) (hσ : Continuous σ) (hG : Continuous (uncurry G))
    (hGbd : ∀ x s, |G x s| ≤ M) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    |mollifyExt hn κ σ G y t| ≤ kernelWeight (n - 1) κ σ * M := by
  by_cases hy : 0 < y (lastIdx hn)
  · rw [mollifyExt_pos hn κ σ G hy]
    exact abs_mollifyAux_le hn (n - 1) κ σ hy.le hM hκ hσ hG fun x s _ _ ↦ hGbd x s
  · simp only [mollifyExt, hy, ↓reduceIte, abs_mul]
    have hmass : |kernelMass hn κ σ| ≤ kernelWeight (n - 1) κ σ := abs_kernelMass_le (n - 1) κ σ
    exact mul_le_mul hmass (hGbd y t) (abs_nonneg _) (kernelWeight_nonneg _ _ _)

private lemma abs_mollifyAux_sub_mass_le (hn : 0 < n) {α : ℝ≥0}
    {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {H : ℝ}
    (hH : 0 ≤ H) (hκ : ∀ j < n - 1, Continuous (κ j)) (hσ : Continuous σ)
    (hG : Continuous (uncurry G))
    (hGh : ∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H * parabolicDist z₁ z₂ ^ (α : ℝ))
    {r : ℝ} (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    |mollifyAux hn (n - 1) κ σ r G y t - kernelMass hn κ σ * G y t| ≤
      kernelWeight (n - 1) κ σ * (n : ℝ) ^ (α : ℝ) * H * r ^ (α : ℝ) := by
  dsimp only [kernelMass]
  rw [← mollifyAux_const hn (n - 1) κ σ r (G y t) y t,
    mollifyAux_sub hn (n - 1) κ σ r G (fun _ _ ↦ G y t) y t hκ hσ hG continuous_const]
  have hM : 0 ≤ (n : ℝ) ^ (α : ℝ) * H * r ^ (α : ℝ) := by positivity
  have h1 := abs_mollifyAux_le hn (n - 1) κ σ (G := fun x s ↦ G x s - G y t) (y := y) (t := t)
    hr hM hκ hσ (hG.sub continuous_const) fun x s hx hs ↦ ?_
  · linarith
  · have hd : parabolicDist (x, s) (y, t) ≤ (n : ℝ) * r := by
      rw [parabolicDist_def]
      have hsq : Real.sqrt |s - t| ≤ r := by
        calc Real.sqrt |s - t| ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hs
          _ = r := Real.sqrt_sq hr
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [Nat.cast_sub hn, Nat.cast_one]; ring
      nlinarith
    calc |G x s - G y t| ≤ H * parabolicDist (x, s) (y, t) ^ (α : ℝ) := hGh (x, s) (y, t)
      _ ≤ H * ((n : ℝ) * r) ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd
            (NNReal.coe_nonneg α)) hH
      _ = (n : ℝ) ^ (α : ℝ) * H * r ^ (α : ℝ) := by
          rw [Real.mul_rpow (Nat.cast_nonneg n) hr]; ring

private lemma mollifyExt_holder (hn : 0 < n) {α : ℝ≥0} (hα1 : α ≤ 1)
    {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hκ : ∀ j < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ j))
    (hσ : IsGoodKernel (1 / 6) (5 / 6) σ) :
    ∃ C_h ≥ 0, ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {H : ℝ}, 0 ≤ H →
      Continuous (uncurry G) →
      (∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H * parabolicDist z₁ z₂ ^ (α : ℝ)) →
      ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) →
      ∀ t₁ t₂ : ℝ,
        |mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂| ≤
          C_h * H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
  let W₀ := kernelWeight (n - 1) κ σ
  let W_dr : ℝ := 2 * kernelWeight (n - 1) κ (dilDeriv σ) +
    ∑ j ∈ Finset.range (n - 1),
      kernelWeight (n - 1) (Function.update κ j (dilDeriv (κ j))) σ
  have hW₀_nn : 0 ≤ W₀ := kernelWeight_nonneg _ _ _
  have hWdr_nn : 0 ≤ W_dr := add_nonneg (mul_nonneg zero_le_two (kernelWeight_nonneg _ _ _))
    (Finset.sum_nonneg fun _ _ ↦ kernelWeight_nonneg _ _ _)
  let C₁ : ℝ := 4 * W₀ * (n : ℝ) ^ (α : ℝ) + |kernelMass hn κ σ|
  let C₂ : ℝ := W₀ + W_dr * (n : ℝ) ^ (α : ℝ)
  let C_h : ℝ := max C₁ C₂
  refine ⟨C_h, le_trans (by positivity : (0 : ℝ) ≤ C₁) (le_max_left _ _), ?_⟩
  intro G H hH hG hGh
  have hκc : ∀ j < n - 1, Continuous (κ j) :=
    fun j hj ↦ (isGoodKernel_iff.mp (hκ j hj)).1.continuous
  have hσc : Continuous σ := (isGoodKernel_iff.mp hσ).1.continuous
  have hpair : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
      0 ≤ y₁ (lastIdx hn) → y₁ (lastIdx hn) ≤ y₂ (lastIdx hn) → ∀ t₁ t₂ : ℝ,
      |mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂| ≤
        C_h * H * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) := by
    intro y₁ y₂ hr₁_nn hr_le t₁ t₂
    let r₁ := y₁ (lastIdx hn)
    let r₂ := y₂ (lastIdx hn)
    let d := parabolicDist (y₁, t₁) (y₂, t₂)
    have hd_nn : 0 ≤ d := parabolicDist_nonneg _ _
    have hr_diff : r₂ - r₁ ≤ d := by
      have h1 : |y₁ (lastIdx hn) - y₂ (lastIdx hn)| ≤ ‖y₁ - y₂‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) (lastIdx hn)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr_le)] at h1
      have : 0 ≤ Real.sqrt |t₁ - t₂| := Real.sqrt_nonneg _
      dsimp only [d, r₁, r₂]; rw [parabolicDist_def]; linarith
    by_cases hcase : r₂ ≤ 2 * d
    · have h1 : |mollifyExt hn κ σ G y₁ t₁ - kernelMass hn κ σ * G y₁ t₁| ≤
          W₀ * (n : ℝ) ^ (α : ℝ) * H * r₁ ^ (α : ℝ) := by
        by_cases hp : 0 < y₁ (lastIdx hn)
        · rw [mollifyExt_pos hn κ σ G hp]
          exact abs_mollifyAux_sub_mass_le hn hH hκc hσc hG hGh hr₁_nn y₁ t₁
        · simp only [mollifyExt, hp, ↓reduceIte, sub_self, abs_zero]
          have hr1_pow : 0 ≤ r₁ ^ (α : ℝ) := Real.rpow_nonneg hr₁_nn _
          positivity
      have h2 : |mollifyExt hn κ σ G y₂ t₂ - kernelMass hn κ σ * G y₂ t₂| ≤
          W₀ * (n : ℝ) ^ (α : ℝ) * H * r₂ ^ (α : ℝ) := by
        by_cases hp : 0 < y₂ (lastIdx hn)
        · rw [mollifyExt_pos hn κ σ G hp]
          exact abs_mollifyAux_sub_mass_le hn hH hκc hσc hG hGh
            (hr₁_nn.trans hr_le) y₂ t₂
        · simp only [mollifyExt, hp, ↓reduceIte, sub_self, abs_zero]
          have hr2_pow : 0 ≤ r₂ ^ (α : ℝ) := Real.rpow_nonneg (hr₁_nn.trans hr_le) _
          positivity
      have h2α : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by exact_mod_cast hα1)
        simpa using this
      have hr2α : r₂ ^ (α : ℝ) ≤ 2 * d ^ (α : ℝ) :=
        (Real.rpow_le_rpow (hr₁_nn.trans hr_le) hcase (NNReal.coe_nonneg α)).trans
          (by rw [Real.mul_rpow zero_le_two hd_nn]
              exact mul_le_mul_of_nonneg_right h2α (Real.rpow_nonneg hd_nn _))
      have hr1α : r₁ ^ (α : ℝ) ≤ 2 * d ^ (α : ℝ) :=
        (Real.rpow_le_rpow hr₁_nn hr_le (NNReal.coe_nonneg α)).trans hr2α
      have hmid : |kernelMass hn κ σ * G y₁ t₁ - kernelMass hn κ σ * G y₂ t₂| ≤
          |kernelMass hn κ σ| * H * d ^ (α : ℝ) := by
        rw [← mul_sub, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hGh (y₁, t₁) (y₂, t₂)) (abs_nonneg _)
      have htri : |mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂| ≤
          |mollifyExt hn κ σ G y₁ t₁ - kernelMass hn κ σ * G y₁ t₁| +
          |kernelMass hn κ σ * G y₁ t₁ - kernelMass hn κ σ * G y₂ t₂| +
          |mollifyExt hn κ σ G y₂ t₂ - kernelMass hn κ σ * G y₂ t₂| := by
        have heq : mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂ =
            (mollifyExt hn κ σ G y₁ t₁ - kernelMass hn κ σ * G y₁ t₁) +
            (kernelMass hn κ σ * G y₁ t₁ - kernelMass hn κ σ * G y₂ t₂) -
            (mollifyExt hn κ σ G y₂ t₂ - kernelMass hn κ σ * G y₂ t₂) := by ring
        rw [heq]
        linarith [abs_sub ((mollifyExt hn κ σ G y₁ t₁ - kernelMass hn κ σ * G y₁ t₁) +
          (kernelMass hn κ σ * G y₁ t₁ - kernelMass hn κ σ * G y₂ t₂))
          (mollifyExt hn κ σ G y₂ t₂ - kernelMass hn κ σ * G y₂ t₂),
          abs_add_le (mollifyExt hn κ σ G y₁ t₁ - kernelMass hn κ σ * G y₁ t₁)
            (kernelMass hn κ σ * G y₁ t₁ - kernelMass hn κ σ * G y₂ t₂)]
      have hcomb : W₀ * (n : ℝ) ^ (α : ℝ) * H * r₁ ^ (α : ℝ) +
          |kernelMass hn κ σ| * H * d ^ (α : ℝ) +
          W₀ * (n : ℝ) ^ (α : ℝ) * H * r₂ ^ (α : ℝ) ≤ C₁ * H * d ^ (α : ℝ) := by
        have hfac : 0 ≤ W₀ * (n : ℝ) ^ (α : ℝ) * H := by positivity
        calc _ ≤ W₀ * (n : ℝ) ^ (α : ℝ) * H * (2 * d ^ (α : ℝ)) +
              |kernelMass hn κ σ| * H * d ^ (α : ℝ) +
              W₀ * (n : ℝ) ^ (α : ℝ) * H * (2 * d ^ (α : ℝ)) := by
              nlinarith [mul_le_mul_of_nonneg_left hr1α hfac,
                mul_le_mul_of_nonneg_left hr2α hfac]
          _ = C₁ * H * d ^ (α : ℝ) := by dsimp only [C₁]; ring
      exact (htri.trans (by linarith)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hH) (Real.rpow_nonneg hd_nn _))
    · have h2d_lt : 2 * d < r₂ := lt_of_not_ge hcase
      have hr₁_gt_d : d < r₁ := by linarith
      have hr₁_pos : 0 < r₁ := hd_nn.trans_lt hr₁_gt_d
      have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hr_le
      rw [mollifyExt_pos hn κ σ G hr₁_pos, mollifyExt_pos hn κ σ G hr₂_pos]
      -- Step A: Shift `(y, t)` at fixed radius `r₁`.
      have hshift_eq : mollifyAux hn (n - 1) κ σ r₁ G y₂ t₂ =
          mollifyAux hn (n - 1) κ σ r₁ (fun x s ↦ G (x + (y₂ - y₁)) (s + (t₂ - t₁))) y₁ t₁ :=
        by simpa [add_sub_cancel] using
          mollifyAux_shift hn (y₂ - y₁) (t₂ - t₁) (n - 1) κ σ r₁ G y₁ t₁
      have hstepA : |mollifyAux hn (n - 1) κ σ r₁ G y₁ t₁ -
          mollifyAux hn (n - 1) κ σ r₁ G y₂ t₂| ≤ W₀ * H * d ^ (α : ℝ) := by
        let Gdiff : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
          fun x s ↦ G x s - G (x + (y₂ - y₁)) (s + (t₂ - t₁))
        have hGshift : Continuous (uncurry fun x s ↦ G (x + (y₂ - y₁)) (s + (t₂ - t₁))) :=
          hG.comp ((continuous_fst.add continuous_const).prodMk
            (continuous_snd.add continuous_const))
        have hGdiff : Continuous (uncurry Gdiff) := hG.sub hGshift
        rw [hshift_eq, mollifyAux_sub hn (n - 1) κ σ r₁ G
          (fun x s ↦ G (x + (y₂ - y₁)) (s + (t₂ - t₁))) y₁ t₁ hκc hσc hG hGshift]
        have h1 := abs_mollifyAux_le hn (n - 1) κ σ (G := Gdiff) (y := y₁) (t := t₁) hr₁_pos.le
          (mul_nonneg hH (Real.rpow_nonneg hd_nn _)) hκc hσc hGdiff fun x s _ _ ↦ by
          have hd_eq : parabolicDist (x, s) (x + (y₂ - y₁), s + (t₂ - t₁)) = d := by
            dsimp only [d]; rw [parabolicDist_def, parabolicDist_def]
            congr 1
            · rw [show x - (x + (y₂ - y₁)) = -(y₂ - y₁) by abel, norm_neg, norm_sub_rev]
            · congr 1; rw [show s - (s + (t₂ - t₁)) = t₁ - t₂ by ring]
          simpa [Gdiff, hd_eq] using hGh (x, s) (x + (y₂ - y₁), s + (t₂ - t₁))
        simpa [W₀, Gdiff, mul_assoc] using h1
      -- Step B: Vary radius from `r₁` to `r₂` at fixed `(y₂, t₂)` via MVT.
      have hstepB : |mollifyAux hn (n - 1) κ σ r₂ G y₂ t₂ -
          mollifyAux hn (n - 1) κ σ r₁ G y₂ t₂| ≤
          W_dr * (n : ℝ) ^ (α : ℝ) * H * d ^ (α : ℝ) := by
        by_cases hd0 : d = 0
        · have hr_eq : r₁ = r₂ := le_antisymm hr_le (by linarith)
          rw [hr_eq, sub_self, abs_zero]; positivity
        · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
          let f_r : ℝ → ℝ := fun ρ ↦ mollifyAux hn (n - 1) κ σ ρ G y₂ t₂
          let df_r : ℝ → ℝ := fun ρ ↦
            -(2 / ρ) * mollifyAux hn (n - 1) κ (dilDeriv σ) ρ G y₂ t₂ -
              (1 / ρ) * ∑ j ∈ Finset.range (n - 1),
                mollifyAux hn (n - 1) (Function.update κ j (dilDeriv (κ j))) σ ρ G y₂ t₂
          have hmass_σ : kernelMass hn κ (dilDeriv σ) = 0 := by
            dsimp only [kernelMass]
            rw [integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num) hσ, zero_mul]
          have hmass_κ : ∀ j ∈ Finset.range (n - 1),
              kernelMass hn (Function.update κ j (dilDeriv (κ j))) σ = 0 := fun j hj ↦ by
            dsimp only [kernelMass]
            have hprod0 : ∏ i ∈ Finset.range (n - 1),
                ∫ s in (-1 : ℝ)..1, Function.update κ j (dilDeriv (κ j)) i s = 0 :=
              Finset.prod_eq_zero hj (by
                rw [Function.update_self]
                exact integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num)
                  (hκ j (Finset.mem_range.mp hj)))
            rw [hprod0, mul_zero]
          have hbd_df : ∀ ρ ∈ Icc r₁ r₂,
              ‖df_r ρ‖ ≤ W_dr * (n : ℝ) ^ (α : ℝ) * H * r₁ ^ ((α : ℝ) - 1) := fun ρ hρ ↦ by
            have hρ_pos : 0 < ρ := hr₁_pos.trans_le hρ.1
            rw [Real.norm_eq_abs]
            have hA : |mollifyAux hn (n - 1) κ (dilDeriv σ) ρ G y₂ t₂| ≤
                kernelWeight (n - 1) κ (dilDeriv σ) * (n : ℝ) ^ (α : ℝ) * H * ρ ^ (α : ℝ) := by
              have h := abs_mollifyAux_sub_mass_le hn (α := α) hH hκc
                (isGoodKernel_iff.mp (isGoodKernel_dilDeriv hσ)).1.continuous hG hGh hρ_pos.le y₂ t₂
              simpa [hmass_σ] using h
            have hB : ∀ j ∈ Finset.range (n - 1),
                |mollifyAux hn (n - 1) (Function.update κ j (dilDeriv (κ j))) σ ρ G y₂ t₂| ≤
                kernelWeight (n - 1) (Function.update κ j (dilDeriv (κ j))) σ *
                  (n : ℝ) ^ (α : ℝ) * H * ρ ^ (α : ℝ) := fun j hj ↦ by
              have hκuc : ∀ i < n - 1, Continuous (Function.update κ j (dilDeriv (κ j)) i) := by
                intro i hi; by_cases hij : i = j
                · subst hij
                  simpa using (isGoodKernel_iff.mp (isGoodKernel_dilDeriv (hκ i hi))).1.continuous
                · simpa [Function.update_of_ne hij] using hκc i hi
              have h := abs_mollifyAux_sub_mass_le hn (α := α) hH hκuc
                hσc hG hGh hρ_pos.le y₂ t₂
              simpa [hmass_κ j hj] using h
            have hsum_bd : |∑ j ∈ Finset.range (n - 1),
                mollifyAux hn (n - 1) (Function.update κ j (dilDeriv (κ j))) σ ρ G y₂ t₂| ≤
                (∑ j ∈ Finset.range (n - 1),
                  kernelWeight (n - 1) (Function.update κ j (dilDeriv (κ j))) σ) *
                  ((n : ℝ) ^ (α : ℝ) * H * ρ ^ (α : ℝ)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun j hj ↦ (hB j hj).trans_eq (by ring)
            have hρ_pow : ρ ^ (α : ℝ) / ρ = ρ ^ ((α : ℝ) - 1) := by
              rw [Real.rpow_sub hρ_pos, Real.rpow_one]
            have hα1_r : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
            have hρ_mono : ρ ^ ((α : ℝ) - 1) ≤ r₁ ^ ((α : ℝ) - 1) :=
              Real.rpow_le_rpow_of_nonpos hr₁_pos hρ.1 (sub_nonpos.mpr hα1_r)
            calc |df_r ρ|
                ≤ |-(2 / ρ) * mollifyAux hn (n - 1) κ (dilDeriv σ) ρ G y₂ t₂| +
                  |(1 / ρ) * ∑ j ∈ Finset.range (n - 1),
                    mollifyAux hn (n - 1) (Function.update κ j (dilDeriv (κ j))) σ ρ G y₂ t₂| :=
                  abs_sub _ _
              _ ≤ (2 / ρ) * (kernelWeight (n - 1) κ (dilDeriv σ) *
                    (n : ℝ) ^ (α : ℝ) * H * ρ ^ (α : ℝ)) +
                  (1 / ρ) * ((∑ j ∈ Finset.range (n - 1),
                    kernelWeight (n - 1) (Function.update κ j (dilDeriv (κ j))) σ) *
                    ((n : ℝ) ^ (α : ℝ) * H * ρ ^ (α : ℝ))) := by
                  rw [abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_two hρ_pos),
                    abs_mul, abs_of_pos (one_div_pos.mpr hρ_pos)]
                  exact add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
                    (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
              _ = W_dr * (n : ℝ) ^ (α : ℝ) * H * (ρ ^ (α : ℝ) / ρ) := by
                  dsimp only [W_dr]; ring
              _ ≤ W_dr * (n : ℝ) ^ (α : ℝ) * H * r₁ ^ ((α : ℝ) - 1) := by
                  rw [hρ_pow]
                  exact mul_le_mul_of_nonneg_left hρ_mono (by positivity)
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := f_r) (f' := df_r) (s := Icc r₁ r₂)
            (C := W_dr * (n : ℝ) ^ (α : ℝ) * H * r₁ ^ ((α : ℝ) - 1))
            (fun ρ hρ ↦ (hasDerivAt_mollifyAux_rad hn (n - 1) κ σ (hr₁_pos.trans_le hρ.1)
              y₂ t₂ hκ hσ hG).hasDerivWithinAt)
            hbd_df (convex_Icc r₁ r₂) (left_mem_Icc.mpr hr_le) (right_mem_Icc.mpr hr_le)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr_le)] at hmvt
          have hpow_le : r₁ ^ ((α : ℝ) - 1) * (r₂ - r₁) ≤ d ^ (α : ℝ) := by
            have hα1_r : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
            have h1 : r₁ ^ ((α : ℝ) - 1) ≤ d ^ ((α : ℝ) - 1) :=
              Real.rpow_le_rpow_of_nonpos hd_pos hr₁_gt_d.le (sub_nonpos.mpr hα1_r)
            calc r₁ ^ ((α : ℝ) - 1) * (r₂ - r₁)
                ≤ d ^ ((α : ℝ) - 1) * d := mul_le_mul h1 hr_diff (sub_nonneg.mpr hr_le)
                  (Real.rpow_nonneg hd_nn _)
              _ = d ^ (α : ℝ) := by
                  rw [Real.rpow_sub hd_pos, Real.rpow_one, div_mul_cancel₀ _ hd_pos.ne']
          calc |f_r r₂ - f_r r₁|
              ≤ W_dr * (n : ℝ) ^ (α : ℝ) * H * r₁ ^ ((α : ℝ) - 1) * (r₂ - r₁) := hmvt
            _ = W_dr * (n : ℝ) ^ (α : ℝ) * H * (r₁ ^ ((α : ℝ) - 1) * (r₂ - r₁)) := by ring
            _ ≤ W_dr * (n : ℝ) ^ (α : ℝ) * H * d ^ (α : ℝ) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have htri : |mollifyAux hn (n - 1) κ σ r₁ G y₁ t₁ -
          mollifyAux hn (n - 1) κ σ r₂ G y₂ t₂| ≤
          |mollifyAux hn (n - 1) κ σ r₁ G y₁ t₁ - mollifyAux hn (n - 1) κ σ r₁ G y₂ t₂| +
          |mollifyAux hn (n - 1) κ σ r₂ G y₂ t₂ - mollifyAux hn (n - 1) κ σ r₁ G y₂ t₂| := by
        rw [abs_sub_comm (mollifyAux hn (n - 1) κ σ r₂ G y₂ t₂)]
        exact abs_sub_le _ _ _
      calc _ ≤ W₀ * H * d ^ (α : ℝ) + W_dr * (n : ℝ) ^ (α : ℝ) * H * d ^ (α : ℝ) :=
            htri.trans (add_le_add hstepA hstepB)
        _ = C₂ * H * d ^ (α : ℝ) := by dsimp only [C₂]; ring
        _ ≤ C_h * H * d ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hH) (Real.rpow_nonneg hd_nn _)
  intro y₁ y₂ hy₁ hy₂ t₁ t₂
  rcases le_total (y₁ (lastIdx hn)) (y₂ (lastIdx hn)) with hle | hle
  · exact hpair y₁ y₂ hy₁ hle t₁ t₂
  · rw [abs_sub_comm, parabolicDist_comm]
    exact hpair y₂ y₁ hy₂ hle t₂ t₁

/-- Product of a compactly-supported smooth radial factor `c(y_{n-1})` with `mollifyExt` obeys
uniform sup and `α`-Hölder bounds on `{0 ≤ y_{n-1}} × ℝ` controlled by `C * (M + H)`. -/
private lemma bound_and_holder_cutoff_mul_mollify (hn : 0 < n) {α : ℝ≥0} (hα1 : α ≤ 1)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc0 : ∀ r, 1 ≤ r → c r = 0)
    {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hκ : ∀ j < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ j))
    (hσ : IsGoodKernel (1 / 6) (5 / 6) σ) :
    ∃ C ≥ 0, ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M H : ℝ}, 0 ≤ M → 0 ≤ H →
      Continuous (uncurry G) → (∀ x s, |G x s| ≤ M) →
      (∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H * parabolicDist z₁ z₂ ^ (α : ℝ)) →
      (∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ y (lastIdx hn) → ∀ t : ℝ,
        |c (y (lastIdx hn)) * mollifyExt hn κ σ G y t| ≤ C * (M + H)) ∧
      (∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) →
        ∀ t₁ t₂ : ℝ,
        |c (y₁ (lastIdx hn)) * mollifyExt hn κ σ G y₁ t₁ -
          c (y₂ (lastIdx hn)) * mollifyExt hn κ σ G y₂ t₂| ≤
          C * (M + H) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) := by
  obtain ⟨C_c, hCc_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨L_c, hLc_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_infty_iff_deriv.mp hc).2.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  let Mc := max C_c 0
  let Lc := max L_c 0
  have hMc_nn : 0 ≤ Mc := le_max_right _ _
  have hLc_nn : 0 ≤ Lc := le_max_right _ _
  have hc_bd : ∀ r, 0 ≤ r → |c r| ≤ Mc := fun r hr ↦ by
    by_cases hle : r ≤ 1
    · have h1 : |c r| ≤ C_c := by simpa [Real.norm_eq_abs] using hCc_bd r ⟨hr, hle⟩
      exact h1.trans (le_max_left _ _)
    · rw [hc0 r (le_of_not_ge hle), abs_zero]; exact hMc_nn
  have hc_lip : ∀ r₁ r₂, 0 ≤ r₁ → 0 ≤ r₂ → |c r₁ - c r₂| ≤ Lc * |r₁ - r₂| := fun r₁ r₂ h1 h2 ↦ by
    have hderiv_bd : ∀ r ∈ Ici (0 : ℝ), ‖deriv c r‖ ≤ Lc := fun r hr ↦ by
      by_cases hle : r ≤ 1
      · exact (hLc_bd r ⟨hr, hle⟩).trans (le_max_left _ _)
      · have hgt : 1 < r := lt_of_not_ge hle
        have hev : c =ᶠ[𝓝 r] 0 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ hc0 s hs.le
        rw [hev.deriv_eq]; simp [hLc_nn]
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun r _ ↦ hc.differentiable (by simp) r) hderiv_bd (convex_Ici 0) h2 h1
  obtain ⟨C_h, hCh_nn, hhold⟩ := mollifyExt_holder hn hα1 hκ hσ
  let W₀ := kernelWeight (n - 1) κ σ
  have hW₀_nn : 0 ≤ W₀ := kernelWeight_nonneg _ _ _
  let C := max (Mc * W₀) (max (Mc * C_h + Lc * W₀) (2 * Mc * W₀))
  refine ⟨C, le_trans (mul_nonneg hMc_nn hW₀_nn) (le_max_left _ _), ?_⟩
  intro G M H hM hH hG hGbd hGh
  have hκc : ∀ j < n - 1, Continuous (κ j) :=
    fun j hj ↦ (isGoodKernel_iff.mp (hκ j hj)).1.continuous
  have hM_bd : ∀ y t, |mollifyExt hn κ σ G y t| ≤ W₀ * M :=
    abs_mollifyExt_le hn hM hκc (isGoodKernel_iff.mp hσ).1.continuous hG hGbd
  refine ⟨fun y hy t ↦ ?_, fun y₁ y₂ hy₁ hy₂ t₁ t₂ ↦ ?_⟩
  · rw [abs_mul]
    calc |c (y (lastIdx hn))| * |mollifyExt hn κ σ G y t|
        ≤ Mc * (W₀ * M) := mul_le_mul (hc_bd _ hy) (hM_bd y t) (abs_nonneg _) hMc_nn
      _ = (Mc * W₀) * M := by ring
      _ ≤ C * (M + H) := mul_le_mul (le_max_left _ _) (by linarith) hM
          (le_trans (mul_nonneg hMc_nn hW₀_nn) (le_max_left _ _))
  · let d := parabolicDist (y₁, t₁) (y₂, t₂)
    have hd_nn : 0 ≤ d := parabolicDist_nonneg _ _
    by_cases hd1 : d ≤ 1
    · have hr_le : |y₁ (lastIdx hn) - y₂ (lastIdx hn)| ≤ d := by
        have h1 : |y₁ (lastIdx hn) - y₂ (lastIdx hn)| ≤ ‖y₁ - y₂‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) (lastIdx hn)
        have : 0 ≤ Real.sqrt |t₁ - t₂| := Real.sqrt_nonneg _
        dsimp only [d]; rw [parabolicDist_def]; linarith
      have hd_le_pow : d ≤ d ^ (α : ℝ) := by
        by_cases hd0 : d = 0
        · rw [hd0]; exact Real.rpow_nonneg le_rfl _
        · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
          have h := Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 (by exact_mod_cast hα1)
          simpa using h
      have htri : |c (y₁ (lastIdx hn)) * mollifyExt hn κ σ G y₁ t₁ -
          c (y₂ (lastIdx hn)) * mollifyExt hn κ σ G y₂ t₂| ≤
          |c (y₁ (lastIdx hn))| * |mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂| +
          |c (y₁ (lastIdx hn)) - c (y₂ (lastIdx hn))| * |mollifyExt hn κ σ G y₂ t₂| := by
        have heq : c (y₁ (lastIdx hn)) * mollifyExt hn κ σ G y₁ t₁ -
            c (y₂ (lastIdx hn)) * mollifyExt hn κ σ G y₂ t₂ =
            c (y₁ (lastIdx hn)) * (mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂) +
            (c (y₁ (lastIdx hn)) - c (y₂ (lastIdx hn))) * mollifyExt hn κ σ G y₂ t₂ := by ring
        rw [heq]
        have hab := abs_add_le
          (c (y₁ (lastIdx hn)) * (mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂))
          ((c (y₁ (lastIdx hn)) - c (y₂ (lastIdx hn))) * mollifyExt hn κ σ G y₂ t₂)
        simpa only [abs_mul] using hab
      have ht1 : |c (y₁ (lastIdx hn))| * |mollifyExt hn κ σ G y₁ t₁ - mollifyExt hn κ σ G y₂ t₂| ≤
          Mc * (C_h * H * d ^ (α : ℝ)) :=
        mul_le_mul (hc_bd _ hy₁) (hhold hH hG hGh y₁ y₂ hy₁ hy₂ t₁ t₂) (abs_nonneg _) hMc_nn
      have ht2 : |c (y₁ (lastIdx hn)) - c (y₂ (lastIdx hn))| * |mollifyExt hn κ σ G y₂ t₂| ≤
          (Lc * d ^ (α : ℝ)) * (W₀ * M) :=
        mul_le_mul ((hc_lip _ _ hy₁ hy₂).trans
          (mul_le_mul_of_nonneg_left (hr_le.trans hd_le_pow) hLc_nn))
          (hM_bd y₂ t₂) (abs_nonneg _) (by positivity)
      have hC_ge : Mc * C_h + Lc * W₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      calc _ ≤ (Mc * C_h * H + Lc * W₀ * M) * d ^ (α : ℝ) := by linarith
        _ ≤ (Mc * C_h + Lc * W₀) * (M + H) * d ^ (α : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd_nn _)
            nlinarith [mul_nonneg hMc_nn hCh_nn, mul_nonneg hLc_nn hW₀_nn]
        _ ≤ C * (M + H) * d ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (add_nonneg hM hH))
              (Real.rpow_nonneg hd_nn _)
    · have h1_le : (1 : ℝ) ≤ d ^ (α : ℝ) :=
        Real.one_le_rpow (le_of_not_ge hd1) (NNReal.coe_nonneg α)
      have htri : |c (y₁ (lastIdx hn)) * mollifyExt hn κ σ G y₁ t₁ -
          c (y₂ (lastIdx hn)) * mollifyExt hn κ σ G y₂ t₂| ≤ 2 * Mc * W₀ * M := by
        calc _ ≤ |c (y₁ (lastIdx hn)) * mollifyExt hn κ σ G y₁ t₁| +
              |c (y₂ (lastIdx hn)) * mollifyExt hn κ σ G y₂ t₂| := abs_sub _ _
          _ ≤ Mc * (W₀ * M) + Mc * (W₀ * M) := by
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_mul (hc_bd _ hy₁) (hM_bd y₁ t₁) (abs_nonneg _) hMc_nn)
                (mul_le_mul (hc_bd _ hy₂) (hM_bd y₂ t₂) (abs_nonneg _) hMc_nn)
          _ = 2 * Mc * W₀ * M := by ring
      have hC_ge : 2 * Mc * W₀ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      calc _ ≤ 2 * Mc * W₀ * M * 1 := by linarith
        _ ≤ C * (M + H) * d ^ (α : ℝ) :=
            mul_le_mul (mul_le_mul hC_ge (by linarith) hM (by positivity)) h1_le zero_le_one
              (by positivity)

/-! ### Section 5: Explicit half-space correction and main theorem -/

private def pRad (r : ℝ) : ℝ := (1 / 2) * r ^ 2 * radCutoff r

private def qRad (r : ℝ) : ℝ := (1 / 2) * r * radCutoff r

private def pRadOverR (r : ℝ) : ℝ := radCutoff r + (1 / 2) * r * deriv radCutoff r

private lemma contDiff_pRad : ContDiff ℝ ∞ pRad :=
  (contDiff_const.mul (contDiff_id.pow 2)).mul contDiff_radCutoff

private lemma contDiff_qRad : ContDiff ℝ ∞ qRad :=
  (contDiff_const.mul contDiff_id).mul contDiff_radCutoff

private lemma contDiff_pRadOverR : ContDiff ℝ ∞ pRadOverR :=
  contDiff_radCutoff.add
    ((contDiff_const.mul contDiff_id).mul (contDiff_infty_iff_deriv.mp contDiff_radCutoff).2)

private lemma hasDerivAt_pRad (r : ℝ) : HasDerivAt pRad (r * pRadOverR r) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) r r := by
    have := ((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact this
  have h2 : HasDerivAt radCutoff (deriv radCutoff r) r :=
    (contDiff_radCutoff.differentiable (by simp) r).hasDerivAt
  exact (h1.mul h2).congr_deriv (by dsimp only [pRadOverR]; ring)

private lemma hasDerivAt_qRad (r : ℝ) :
    HasDerivAt qRad ((1 / 2) * radCutoff r + (1 / 2) * r * deriv radCutoff r) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (1 / 2) r := by
    simpa using (hasDerivAt_id r).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt radCutoff (deriv radCutoff r) r :=
    (contDiff_radCutoff.differentiable (by simp) r).hasDerivAt
  exact (h1.mul h2).congr_deriv (by ring)

private lemma pRad_zero : pRad 0 = 0 := by simp [pRad]

private lemma qRad_zero : qRad 0 = 0 := by simp [qRad]

private lemma deriv_pRad_zero : deriv pRad 0 = 0 := by
  rw [(hasDerivAt_pRad 0).deriv, zero_mul]

private lemma deriv_deriv_pRad_zero : deriv (deriv pRad) 0 = 1 := by
  have hev : pRad =ᶠ[𝓝 (0 : ℝ)] fun r ↦ (1 / 2 : ℝ) * r ^ 2 :=
    Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) fun r hr ↦ by
      simp [pRad, radCutoff_one hr.le]
  have hev1 : deriv pRad =ᶠ[𝓝 (0 : ℝ)] fun r ↦ r := by
    filter_upwards [hev.deriv] with r hr
    rw [hr]
    exact (((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
  rw [hev1.deriv_eq]; simp


private lemma pRad_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : pRad r = 0 := by
  simp [pRad, radCutoff_zero hr]

private lemma qRad_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : qRad r = 0 := by
  simp [qRad, radCutoff_zero hr]

private lemma pRadOverR_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : pRadOverR r = 0 := by
  simp [pRadOverR, radCutoff_zero hr, radCutoff_deriv_zero_of_ge hr]

private lemma deriv_pRad_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : deriv pRad r = 0 := by
  rw [(hasDerivAt_pRad r).deriv, pRadOverR_eq_zero_of_ge hr, mul_zero]

private lemma deriv_qRad_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : deriv qRad r = 0 := by
  rw [(hasDerivAt_qRad r).deriv, radCutoff_zero hr, radCutoff_deriv_zero_of_ge hr]; ring

private lemma deriv_deriv_pRad_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : deriv (deriv pRad) r = 0 := by
  by_cases hgt : 1 < r
  · have hev : deriv pRad =ᶠ[𝓝 r] 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ deriv_pRad_eq_zero_of_ge hs.le
    rw [hev.deriv_eq]; simp
  · have heq : r = 1 := le_antisymm (not_lt.mp hgt) hr
    subst heq
    have hcont := (contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp contDiff_pRad).2).2.continuous
    have ht1 : Tendsto (deriv (deriv pRad)) (𝓝[>] 1) (𝓝 (deriv (deriv pRad) 1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (deriv (deriv pRad)) (𝓝[>] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hev : deriv pRad =ᶠ[𝓝 s] 0 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hs) fun w hw ↦ deriv_pRad_eq_zero_of_ge hw.le
        rw [hev.deriv_eq]; simp)
    exact tendsto_nhds_unique ht1 ht2

/-- A smooth cutoff-mollifier term `fun y t ↦ c(y_{n-1}) * mollifyExt κ σ G y t`. -/
private def cmTerm (hn : 0 < n) (c : ℝ → ℝ) (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  c (y (lastIdx hn)) * mollifyExt hn κ σ G y t

/-- A finite sum of `cmTerm`s has uniform sup and `α`-Hölder bounds on `{0 ≤ y_{n-1}} × ℝ`
depending only on `(n, α)` and the list of `(c, κ, σ)` entries. -/
private lemma bound_and_holder_cmList (hn : 0 < n) {α : ℝ≥0} (hα1 : α ≤ 1)
    (L : List ((ℝ → ℝ) × (ℕ → ℝ → ℝ) × (ℝ → ℝ)))
    (hL : ∀ e ∈ L, ContDiff ℝ ∞ e.1 ∧ (∀ r, 1 ≤ r → e.1 r = 0) ∧
      (∀ j < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (e.2.1 j)) ∧
      IsGoodKernel (1 / 6) (5 / 6) e.2.2) :
    ∃ C ≥ 0, ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M H : ℝ}, 0 ≤ M → 0 ≤ H →
      Continuous (uncurry G) → (∀ x s, |G x s| ≤ M) →
      (∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H * parabolicDist z₁ z₂ ^ (α : ℝ)) →
      let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
        (L.map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G y t).sum
      (∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ y (lastIdx hn) → ∀ t : ℝ, |F y t| ≤ C * (M + H)) ∧
      (∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) →
        ∀ t₁ t₂ : ℝ, |F y₁ t₁ - F y₂ t₂| ≤
          C * (M + H) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) := by
  induction L with
  | nil =>
      refine ⟨0, le_rfl, fun {_ _ _} hM hH _ _ _ ↦ ⟨fun _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩⟩
  | cons e rest ih =>
      obtain ⟨hc, hc0, hκ, hσ⟩ := hL e (List.mem_cons_self ..)
      obtain ⟨C₁, hC₁, h1⟩ := bound_and_holder_cutoff_mul_mollify hn hα1 hc hc0 hκ hσ
      obtain ⟨C₂, hC₂, h2⟩ := ih fun e' he' ↦ hL e' (List.mem_cons_of_mem _ he')
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {G M H} hM hH hG hGbd hGh ↦ ?_⟩
      obtain ⟨h1s, h1h⟩ := h1 hM hH hG hGbd hGh
      obtain ⟨h2s, h2h⟩ := h2 hM hH hG hGbd hGh
      refine ⟨fun y hy t ↦ ?_, fun y₁ y₂ hy₁ hy₂ t₁ t₂ ↦ ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        exact (abs_add_le _ _).trans ((add_le_add (h1s y hy t) (h2s y hy t)).trans_eq (by ring))
      · simp only [List.map_cons, List.sum_cons]
        have heq : (cmTerm hn e.1 e.2.1 e.2.2 G y₁ t₁ +
            (rest.map fun e' ↦ cmTerm hn e'.1 e'.2.1 e'.2.2 G y₁ t₁).sum) -
            (cmTerm hn e.1 e.2.1 e.2.2 G y₂ t₂ +
            (rest.map fun e' ↦ cmTerm hn e'.1 e'.2.1 e'.2.2 G y₂ t₂).sum) =
            (cmTerm hn e.1 e.2.1 e.2.2 G y₁ t₁ - cmTerm hn e.1 e.2.1 e.2.2 G y₂ t₂) +
            ((rest.map fun e' ↦ cmTerm hn e'.1 e'.2.1 e'.2.2 G y₁ t₁).sum -
            (rest.map fun e' ↦ cmTerm hn e'.1 e'.2.1 e'.2.2 G y₂ t₂).sum) := by ring
        rw [heq]
        exact (abs_add_le _ _).trans
          ((add_le_add (h1h y₁ y₂ hy₁ hy₂ t₁ t₂) (h2h y₁ y₂ hy₁ hy₂ t₁ t₂)).trans_eq (by ring))

private def κ₀ : ℕ → ℝ → ℝ := fun _ ↦ spaceKernel

private def d1Terms (hn : 0 < n) (j : Fin n) :
    List ((ℝ → ℝ) × (ℕ → ℝ → ℝ) × (ℝ → ℝ)) :=
  if j = lastIdx hn then
    [(deriv pRad, κ₀, timeKernel),
     (fun r ↦ -2 * qRad r, κ₀, dilDeriv timeKernel)] ++
    (List.range (n - 1)).map fun l ↦
      (fun r ↦ -qRad r, Function.update κ₀ l (dilDeriv spaceKernel), timeKernel)
  else
    [(qRad, Function.update κ₀ j.val (deriv spaceKernel), timeKernel)]

private def d2Terms (hn : 0 < n) (k j : Fin n) :
    List ((ℝ → ℝ) × (ℕ → ℝ → ℝ) × (ℝ → ℝ)) :=
  if j = lastIdx hn then
    if k = lastIdx hn then
      [(deriv (deriv pRad), κ₀, timeKernel),
       (fun r ↦ -2 * pRadOverR r, κ₀, dilDeriv timeKernel)] ++
      ((List.range (n - 1)).map fun l ↦
        (fun r ↦ -pRadOverR r, Function.update κ₀ l (dilDeriv spaceKernel), timeKernel)) ++
      [(fun r ↦ -2 * deriv qRad r, κ₀, dilDeriv timeKernel),
       (fun r ↦ 2 * radCutoff r, κ₀, dilDeriv (dilDeriv timeKernel))] ++
      ((List.range (n - 1)).map fun l ↦
        (radCutoff, Function.update κ₀ l (dilDeriv spaceKernel), dilDeriv timeKernel)) ++
      ((List.range (n - 1)).map fun l ↦
        (fun r ↦ -deriv qRad r, Function.update κ₀ l (dilDeriv spaceKernel), timeKernel)) ++
      ((List.range (n - 1)).map fun l ↦
        (radCutoff, Function.update κ₀ l (dilDeriv spaceKernel), dilDeriv timeKernel)) ++
      ((List.range (n - 1)).flatMap fun l ↦
        (List.range (n - 1)).map fun l' ↦
          let κl := Function.update κ₀ l (dilDeriv spaceKernel)
          (fun r ↦ (1 / 2) * radCutoff r,
            Function.update κl l' (dilDeriv (κl l')), timeKernel))
    else
      [(pRadOverR, Function.update κ₀ k.val (deriv spaceKernel), timeKernel),
       (fun r ↦ -radCutoff r, Function.update κ₀ k.val (deriv spaceKernel),
         dilDeriv timeKernel)] ++
      ((List.range (n - 1)).map fun l ↦
        let κl := Function.update κ₀ l (dilDeriv spaceKernel)
        (fun r ↦ -(1 / 2) * radCutoff r,
          Function.update κl k.val (deriv (κl k.val)), timeKernel))
  else
    let κj := Function.update κ₀ j.val (deriv spaceKernel)
    if k = lastIdx hn then
      [(deriv qRad, κj, timeKernel),
       (fun r ↦ -radCutoff r, κj, dilDeriv timeKernel)] ++
      ((List.range (n - 1)).map fun l ↦
        (fun r ↦ -(1 / 2) * radCutoff r,
          Function.update κj l (dilDeriv (κj l)), timeKernel))
    else
      [(fun r ↦ (1 / 2) * radCutoff r,
        Function.update κj k.val (deriv (κj k.val)), timeKernel)]

private lemma eval_list_map_range_eq_sum {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ((List.range m).map f).sum = ∑ l ∈ Finset.range m, f l := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma isGoodKernel_κ₀ (i : ℕ) : IsGoodKernel (-2 / 3) (2 / 3) (κ₀ i) :=
  isGoodKernel_spaceKernel

private lemma isGoodKernel_update_all {κ : ℕ → ℝ → ℝ} {l : ℕ} {f : ℝ → ℝ}
    (hκ : ∀ i, IsGoodKernel (-2 / 3) (2 / 3) (κ i))
    (hf : IsGoodKernel (-2 / 3) (2 / 3) f) (i : ℕ) :
    IsGoodKernel (-2 / 3) (2 / 3) (Function.update κ l f i) := by
  by_cases hil : i = l
  · rw [hil, Function.update_self]; exact hf
  · rw [Function.update_of_ne hil]; exact hκ i

private lemma isGoodKernel_update {κ : ℕ → ℝ → ℝ} {l : ℕ} {f : ℝ → ℝ}
    (hκ : ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ i))
    (hf : IsGoodKernel (-2 / 3) (2 / 3) f) :
    ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (Function.update κ l f i) := fun i hi ↦ by
  by_cases hil : i = l
  · subst hil; simpa using hf
  · simpa [Function.update_of_ne hil] using hκ i hi

private lemma d1Terms_good (hn : 0 < n) (j : Fin n) :
    ∀ e ∈ d1Terms hn j, ContDiff ℝ ∞ e.1 ∧ (∀ r, 1 ≤ r → e.1 r = 0) ∧
      (∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (e.2.1 i)) ∧
      IsGoodKernel (1 / 6) (5 / 6) e.2.2 := by
  intro e he
  dsimp only [d1Terms] at he
  split_ifs at he with hj
  · rcases List.mem_append.mp he with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h1'
      · exact ⟨(contDiff_infty_iff_deriv.mp contDiff_pRad).2,
          fun _ hr ↦ deriv_pRad_eq_zero_of_ge hr,
          fun i _ ↦ isGoodKernel_κ₀ i, isGoodKernel_timeKernel⟩
      · rcases List.mem_singleton.mp h1' with rfl
        exact ⟨contDiff_const.mul contDiff_qRad, fun _ hr ↦ by simp [qRad_eq_zero_of_ge hr],
          fun i _ ↦ isGoodKernel_κ₀ i, isGoodKernel_dilDeriv isGoodKernel_timeKernel⟩
    · rcases List.mem_map.mp h2 with ⟨l, -, rfl⟩
      exact ⟨contDiff_qRad.neg, fun _ hr ↦ by simp [qRad_eq_zero_of_ge hr],
        isGoodKernel_update (fun i _ ↦ isGoodKernel_κ₀ i)
          (isGoodKernel_dilDeriv isGoodKernel_spaceKernel), isGoodKernel_timeKernel⟩
  · rcases List.mem_singleton.mp he with rfl
    exact ⟨contDiff_qRad, fun _ hr ↦ qRad_eq_zero_of_ge hr,
      isGoodKernel_update (fun i _ ↦ isGoodKernel_κ₀ i)
        (isGoodKernel_deriv isGoodKernel_spaceKernel), isGoodKernel_timeKernel⟩

private lemma d2Terms_good (hn : 0 < n) (k j : Fin n) :
    ∀ e ∈ d2Terms hn k j, ContDiff ℝ ∞ e.1 ∧ (∀ r, 1 ≤ r → e.1 r = 0) ∧
      (∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (e.2.1 i)) ∧
      IsGoodKernel (1 / 6) (5 / 6) e.2.2 := by
  intro e he
  have hκ0 : ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ₀ i) := fun i _ ↦ isGoodKernel_κ₀ i
  have hψ := isGoodKernel_timeKernel
  have hDψ := isGoodKernel_dilDeriv hψ
  have hD2ψ := isGoodKernel_dilDeriv hDψ
  have hDη := isGoodKernel_dilDeriv isGoodKernel_spaceKernel
  have hη' := isGoodKernel_deriv isGoodKernel_spaceKernel
  dsimp only [d2Terms] at he
  split_ifs at he with hj hk
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatMap, List.mem_range] at he
    rcases he with ((((((((rfl | rfl) | ⟨l, -, rfl⟩) | (rfl | rfl)) | ⟨l, -, rfl⟩) |
        ⟨l, -, rfl⟩) | ⟨l, -, rfl⟩) | ⟨l, -, l', -, rfl⟩))
    · exact ⟨(contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp contDiff_pRad).2).2,
        fun _ hr ↦ deriv_deriv_pRad_eq_zero_of_ge hr, hκ0, hψ⟩
    · exact ⟨contDiff_const.mul contDiff_pRadOverR,
        fun _ hr ↦ by simp [pRadOverR_eq_zero_of_ge hr], hκ0, hDψ⟩
    · exact ⟨contDiff_pRadOverR.neg, fun _ hr ↦ by simp [pRadOverR_eq_zero_of_ge hr],
        isGoodKernel_update hκ0 hDη, hψ⟩
    · exact ⟨contDiff_const.mul (contDiff_infty_iff_deriv.mp contDiff_qRad).2,
        fun _ hr ↦ by simp [deriv_qRad_eq_zero_of_ge hr], hκ0, hDψ⟩
    · exact ⟨contDiff_const.mul contDiff_radCutoff,
        fun _ hr ↦ by simp [radCutoff_zero hr], hκ0, hD2ψ⟩
    · exact ⟨contDiff_radCutoff, fun _ hr ↦ radCutoff_zero hr,
        isGoodKernel_update hκ0 hDη, hDψ⟩
    · exact ⟨(contDiff_infty_iff_deriv.mp contDiff_qRad).2.neg,
        fun _ hr ↦ by simp [deriv_qRad_eq_zero_of_ge hr], isGoodKernel_update hκ0 hDη, hψ⟩
    · exact ⟨contDiff_radCutoff, fun _ hr ↦ radCutoff_zero hr,
        isGoodKernel_update hκ0 hDη, hDψ⟩
    · have hκl := isGoodKernel_update_all isGoodKernel_κ₀ hDη (l := l)
      exact ⟨contDiff_const.mul contDiff_radCutoff, fun _ hr ↦ by simp [radCutoff_zero hr],
        isGoodKernel_update (fun i _ ↦ hκl i) (isGoodKernel_dilDeriv (hκl l')), hψ⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at he
    rcases he with (rfl | rfl) | ⟨l, -, rfl⟩
    · exact ⟨contDiff_pRadOverR, fun _ hr ↦ pRadOverR_eq_zero_of_ge hr,
        isGoodKernel_update hκ0 hη', hψ⟩
    · exact ⟨contDiff_radCutoff.neg, fun _ hr ↦ by simp [radCutoff_zero hr],
        isGoodKernel_update hκ0 hη', hDψ⟩
    · have hκl := isGoodKernel_update_all isGoodKernel_κ₀ hDη (l := l)
      exact ⟨contDiff_const.mul contDiff_radCutoff, fun _ hr ↦ by simp [radCutoff_zero hr],
        isGoodKernel_update (fun i _ ↦ hκl i) (isGoodKernel_deriv (hκl k.val)), hψ⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at he
    have hκj := isGoodKernel_update_all isGoodKernel_κ₀ hη' (l := j.val)
    rcases he with (rfl | rfl) | ⟨l, -, rfl⟩
    · exact ⟨(contDiff_infty_iff_deriv.mp contDiff_qRad).2, fun _ hr ↦ deriv_qRad_eq_zero_of_ge hr,
        fun i _ ↦ hκj i, hψ⟩
    · exact ⟨contDiff_radCutoff.neg, fun _ hr ↦ by simp [radCutoff_zero hr],
        fun i _ ↦ hκj i, hDψ⟩
    · exact ⟨contDiff_const.mul contDiff_radCutoff, fun _ hr ↦ by simp [radCutoff_zero hr],
        isGoodKernel_update (fun i _ ↦ hκj i) (isGoodKernel_dilDeriv (hκj l)), hψ⟩
  · simp only [List.mem_singleton] at he
    rcases he with rfl
    have hκj := isGoodKernel_update_all isGoodKernel_κ₀ hη' (l := j.val)
    exact ⟨contDiff_const.mul contDiff_radCutoff, fun _ hr ↦ by simp [radCutoff_zero hr],
      isGoodKernel_update (fun i _ ↦ hκj i) (isGoodKernel_deriv (hκj k.val)), hψ⟩

private lemma hasDerivAt_cmTerm_space (hn : 0 < n)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hκ : ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ i))
    (hσ : IsGoodKernel (1 / 6) (5 / 6) σ)
    {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hG : Continuous (uncurry G))
    (hG_last : ∀ x (a : ℝ) u, G (x + a • EuclideanSpace.single (lastIdx hn) 1) u = G x u)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 0 < y (lastIdx hn)) (t : ℝ) (k : Fin n) :
    HasDerivAt (fun s : ℝ ↦ cmTerm hn c κ σ G (y + s • EuclideanSpace.single k 1) t)
      (if k = lastIdx hn then
        deriv c (y (lastIdx hn)) * mollifyExt hn κ σ G y t -
          (2 * c (y (lastIdx hn)) / y (lastIdx hn)) * mollifyExt hn κ (dilDeriv σ) G y t -
          (c (y (lastIdx hn)) / y (lastIdx hn)) * ∑ l ∈ Finset.range (n - 1),
            mollifyExt hn (Function.update κ l (dilDeriv (κ l))) σ G y t
      else
        (c (y (lastIdx hn)) / y (lastIdx hn)) *
          mollifyExt hn (Function.update κ k.val (deriv (κ k.val))) σ G y t) 0 := by
  let r := y (lastIdx hn)
  let e_k : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  by_cases hk : k = lastIdx hn
  · subst hk
    simp only [↓reduceIte]
    have hlast : ∀ s : ℝ, (y + s • e_k) (lastIdx hn) = r + s :=
      fun s ↦ by simp [r, e_k]
    have hev : (fun s : ℝ ↦ cmTerm hn c κ σ G (y + s • e_k) t) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ c (r + s) * mollifyAux hn (n - 1) κ σ (r + s) G y t := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hy)] with s hs
      have hpos : 0 < (y + s • e_k) (lastIdx hn) := by
        rw [hlast]; linarith [Set.mem_Ioi.mp hs]
      dsimp only [cmTerm]
      rw [mollifyExt_pos hn κ σ G hpos, hlast]
      dsimp only [e_k]
      rw [mollifyAux_add_last hn hG_last]
    have hdc : HasDerivAt (fun s : ℝ ↦ c (r + s)) (deriv c r) 0 := by
      have h1 := ((hc.differentiable (by simp) r).hasDerivAt).comp_of_eq 0
        ((hasDerivAt_id (0 : ℝ)).const_add r) (add_zero r).symm
      simpa [Function.comp_def] using h1
    have hdm : HasDerivAt (fun s : ℝ ↦ mollifyAux hn (n - 1) κ σ (r + s) G y t)
        (-(2 / r) * mollifyAux hn (n - 1) κ (dilDeriv σ) r G y t -
          (1 / r) * ∑ l ∈ Finset.range (n - 1),
            mollifyAux hn (n - 1) (Function.update κ l (dilDeriv (κ l))) σ r G y t) 0 := by
      have h1 := (hasDerivAt_mollifyAux_rad hn (n - 1) κ σ hy y t hκ hσ hG).comp_of_eq 0
        ((hasDerivAt_id (0 : ℝ)).const_add r) (add_zero r).symm
      simpa [Function.comp_def] using h1
    have hmul : HasDerivAt (fun s : ℝ ↦ c (r + s) * mollifyAux hn (n - 1) κ σ (r + s) G y t)
        (deriv c r * mollifyAux hn (n - 1) κ σ (r + 0) G y t +
          c (r + 0) * (-(2 / r) * mollifyAux hn (n - 1) κ (dilDeriv σ) r G y t -
            (1 / r) * ∑ l ∈ Finset.range (n - 1),
              mollifyAux hn (n - 1) (Function.update κ l (dilDeriv (κ l))) σ r G y t)) 0 :=
      hdc.mul hdm
    have hprod := hmul.congr_of_eventuallyEq hev
    refine hprod.congr_deriv ?_
    simp only [add_zero, mollifyExt_pos hn _ _ G hy]
    dsimp only [r]; ring
  · simp only [hk, ↓reduceIte]
    have hk_lt : k.val < n - 1 := by
      have h1 : k.val ≠ n - 1 := fun heq ↦ hk (Fin.ext (heq.trans (lastIdx_val hn).symm))
      omega
    have hcoord_eq : coordIdx hn k.val = k := by
      apply Fin.ext; exact coordIdx_val_of_lt hn k.isLt
    have hlast : ∀ s : ℝ, (y + s • e_k) (lastIdx hn) = r := fun s ↦ by
      simp [r, e_k, Ne.symm hk]
    have hfun : (fun s : ℝ ↦ cmTerm hn c κ σ G (y + s • e_k) t) =
        fun s : ℝ ↦ c r * mollifyAux hn (n - 1) κ σ r G
          (y + s • EuclideanSpace.single (coordIdx hn k.val) 1) t := by
      ext s
      dsimp only [cmTerm]
      have hpos : 0 < (y + s • e_k) (lastIdx hn) := by rw [hlast]; exact hy
      rw [mollifyExt_pos hn κ σ G hpos, hlast, hcoord_eq]
    rw [show (fun s : ℝ ↦ cmTerm hn c κ σ G (y + s • EuclideanSpace.single k 1) t) =
        fun s : ℝ ↦ cmTerm hn c κ σ G (y + s • e_k) t from rfl, hfun]
    have h1 := (hasDerivAt_mollifyAux_space hn (n - 1) κ σ hy y t hk_lt le_rfl hκ hσ hG).const_mul
      (c r)
    refine h1.congr_deriv ?_
    rw [mollifyExt_pos hn _ _ G hy]
    ring

private lemma evalList_deriv_eq (hn : 0 < n)
    {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hG : Continuous (uncurry G))
    (hG_last : ∀ x (a : ℝ) u, G (x + a • EuclideanSpace.single (lastIdx hn) 1) u = G x u)
    {y : EuclideanSpace ℝ (Fin n)} (hy : 0 < y (lastIdx hn)) (t : ℝ) :
    let evalL := fun (L : List ((ℝ → ℝ) × (ℕ → ℝ → ℝ) × (ℝ → ℝ))) (x : EuclideanSpace ℝ (Fin n)) ↦
      (L.map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G x t).sum
    (∀ j : Fin n,
      HasDerivAt (fun s : ℝ ↦ cmTerm hn pRad κ₀ timeKernel G
        (y + s • EuclideanSpace.single j 1) t)
        (evalL (d1Terms hn j) y) 0) ∧
    (∀ k j : Fin n,
      HasDerivAt (fun s : ℝ ↦ evalL (d1Terms hn j) (y + s • EuclideanSpace.single k 1))
        (evalL (d2Terms hn k j) y) 0) := by
  intro evalL
  have hκ0 : ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ₀ i) := fun i _ ↦ isGoodKernel_κ₀ i
  have hψ := isGoodKernel_timeKernel
  have hDψ := isGoodKernel_dilDeriv hψ
  have hDη := isGoodKernel_dilDeriv isGoodKernel_spaceKernel
  have hη' := isGoodKernel_deriv isGoodKernel_spaceKernel
  let r := y (lastIdx hn)
  have hr : r ≠ 0 := hy.ne'
  have hp_div : pRad r / r = qRad r := by dsimp only [pRad, qRad]; field_simp [hr]
  have hq_div : qRad r / r = (1 / 2) * radCutoff r := by dsimp only [qRad]; field_simp [hr]
  have hp'_div : deriv pRad r / r = pRadOverR r := by
    rw [(hasDerivAt_pRad r).deriv]; field_simp [hr]
  refine ⟨fun j ↦ ?_, fun k j ↦ ?_⟩
  · have h1 := hasDerivAt_cmTerm_space hn contDiff_pRad hκ0 hψ hG hG_last hy t j
    refine h1.congr_deriv ?_
    dsimp only [evalL, d1Terms]
    split_ifs with hj
    · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum]
      simp only [cmTerm, neg_mul, Finset.sum_neg_distrib]
      have h2p : 2 * pRad r / r = 2 * qRad r := by rw [mul_div_assoc, hp_div]
      rw [h2p, hp_div, Finset.mul_sum]
      dsimp only [r, κ₀]; ring
    · simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, cmTerm]
      rw [hp_div]; rfl
  · dsimp only [evalL, d1Terms, d2Terms]
    by_cases hj : j = lastIdx hn
    · simp only [hj, ↓reduceIte]
      have hfun : (fun s : ℝ ↦
          (((deriv pRad, κ₀, timeKernel) :: (fun r ↦ -2 * qRad r, κ₀, dilDeriv timeKernel) :: [] ++
            (List.range (n - 1)).map fun l ↦
              (fun r ↦ -qRad r, Function.update κ₀ l (dilDeriv spaceKernel), timeKernel)).map
            fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G (y + s • EuclideanSpace.single k 1) t).sum) =
          fun s : ℝ ↦
            cmTerm hn (deriv pRad) κ₀ timeKernel G (y + s • EuclideanSpace.single k 1) t +
            cmTerm hn (fun r ↦ -2 * qRad r) κ₀ (dilDeriv timeKernel) G
              (y + s • EuclideanSpace.single k 1) t +
            ∑ l ∈ Finset.range (n - 1),
              cmTerm hn (fun r ↦ -qRad r) (Function.update κ₀ l (dilDeriv spaceKernel)) timeKernel G
                (y + s • EuclideanSpace.single k 1) t := by
        ext s
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum]
      rw [hfun]
      have hd1 := hasDerivAt_cmTerm_space hn (contDiff_infty_iff_deriv.mp contDiff_pRad).2
        hκ0 hψ hG hG_last hy t k
      have hd2 := hasDerivAt_cmTerm_space hn (c := fun r ↦ (-2 : ℝ) * qRad r)
        (contDiff_const.mul contDiff_qRad) hκ0 hDψ hG hG_last hy t k
      have hd3 : ∀ l ∈ Finset.range (n - 1),
          HasDerivAt (fun s : ℝ ↦ cmTerm hn (fun r ↦ -qRad r)
            (Function.update κ₀ l (dilDeriv spaceKernel)) timeKernel G
            (y + s • EuclideanSpace.single k 1) t) _ 0 := fun l _ ↦
        hasDerivAt_cmTerm_space hn contDiff_qRad.neg
          (isGoodKernel_update hκ0 hDη) hψ hG hG_last hy t k
      have htot := (hd1.fun_add hd2).fun_add (HasDerivAt.fun_sum hd3)
      refine htot.congr_deriv ?_
      by_cases hk : k = lastIdx hn
      · simp only [hk, ↓reduceIte]
        have hd_m2q : deriv (fun s ↦ -2 * qRad s) r = -2 * deriv qRad r :=
          (((contDiff_qRad.differentiable (by simp) r).hasDerivAt).const_mul (-2)).deriv
        have hd_mq : deriv (fun s ↦ -qRad s) r = -deriv qRad r :=
          ((contDiff_qRad.differentiable (by simp) r).hasDerivAt).neg.deriv
        have h2p' : 2 * deriv pRad r / r = 2 * pRadOverR r := by rw [mul_div_assoc, hp'_div]
        have h2q : 2 * (-2 * qRad r) / r = -2 * radCutoff r := by
          dsimp only [qRad]; field_simp [hr]
        have h1q : -2 * qRad r / r = -radCutoff r := by
          dsimp only [qRad]; field_simp [hr]
        have hmq1 : 2 * -qRad r / r = -radCutoff r := by
          dsimp only [qRad]; field_simp [hr]
        have hmq2 : -qRad r / r = -(1 / 2) * radCutoff r := by
          dsimp only [qRad]; field_simp [hr]
        rw [hd_m2q, hd_mq, h2p', hp'_div, h2q, h1q, hmq1, hmq2]
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil, add_zero, List.map_map, Function.comp_def, List.map_flatMap,
          list_sum_flatMap, eval_list_map_range_eq_sum, cmTerm]
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.mul_sum, neg_mul, sub_neg_eq_add]
        dsimp only [r, κ₀]; ring
      · simp only [hk, ↓reduceIte]
        have h1q : -2 * qRad r / r = -radCutoff r := by dsimp only [qRad]; field_simp [hr]
        have hmq2 : -qRad r / r = -(1 / 2) * radCutoff r := by
          dsimp only [qRad]; field_simp [hr]
        rw [hp'_div, h1q, hmq2]
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum,
          cmTerm]
        dsimp only [r, κ₀]
    · simp only [hj, ↓reduceIte]
      have hκj : ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3)
          (Function.update κ₀ j.val (deriv spaceKernel) i) :=
        isGoodKernel_update hκ0 hη'
      have hfun : (fun s : ℝ ↦ ([(qRad, Function.update κ₀ j.val
          (deriv spaceKernel), timeKernel)].map
          fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G (y + s • EuclideanSpace.single k 1) t).sum) =
          fun s : ℝ ↦ cmTerm hn qRad (Function.update κ₀ j.val (deriv spaceKernel)) timeKernel G
            (y + s • EuclideanSpace.single k 1) t := by ext s; simp
      rw [hfun]
      have hd := hasDerivAt_cmTerm_space hn contDiff_qRad hκj hψ hG hG_last hy t k
      refine hd.congr_deriv ?_
      by_cases hk : k = lastIdx hn
      · simp only [hk, ↓reduceIte]
        have h2q : 2 * qRad r / r = radCutoff r := by dsimp only [qRad]; field_simp [hr]
        rw [h2q, hq_div]
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum,
          cmTerm, Finset.mul_sum, Finset.sum_neg_distrib, neg_mul]
        dsimp only [r, κ₀]; ring
      · simp only [hk, ↓reduceIte]
        rw [hq_div]
        simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, cmTerm]
        rfl

private lemma kernelMass_eq_zero_of_sigma_zero (hn : 0 < n) {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : ∫ τ in (0 : ℝ)..1, σ τ = 0) : kernelMass hn κ σ = 0 := by
  simp [kernelMass, hσ]

private lemma kernelMass_eq_zero_of_kappa_zero (hn : 0 < n) {κ : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    {l : ℕ} (hl : l < n - 1) (hκ : ∫ s in (-1 : ℝ)..1, κ l s = 0) :
    kernelMass hn κ σ = 0 := by
  dsimp only [kernelMass]
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hl) hκ, mul_zero]

private lemma kernelMass_κ₀_ψ (hn : 0 < n) : kernelMass hn κ₀ timeKernel = 1 := by
  dsimp only [kernelMass, κ₀]
  rw [integral_timeKernel, one_mul]
  exact Finset.prod_eq_one fun _ _ ↦ integral_spaceKernel

private lemma d2_boundary_value (hn : 0 < n)
    (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y (lastIdx hn) = 0) (t : ℝ) (k j : Fin n) :
    ((d2Terms hn k j).map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G y t).sum =
      if k = lastIdx hn ∧ j = lastIdx hn then G y t else 0 := by
  have hψ := isGoodKernel_timeKernel
  have hDψ := isGoodKernel_dilDeriv hψ
  have hη := isGoodKernel_spaceKernel
  have hDη := isGoodKernel_dilDeriv hη
  have hη' := isGoodKernel_deriv hη
  have hI_Dψ : ∫ τ in (0 : ℝ)..1, dilDeriv timeKernel τ = 0 :=
    integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num) hψ
  have hI_D2ψ : ∫ τ in (0 : ℝ)..1, dilDeriv (dilDeriv timeKernel) τ = 0 :=
    integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num) hDψ
  have hI_Dη : ∫ s in (-1 : ℝ)..1, dilDeriv spaceKernel s = 0 :=
    integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num) hη
  have hI_η' : ∫ s in (-1 : ℝ)..1, deriv spaceKernel s = 0 :=
    integral_deriv_eq_zero_of_good (by norm_num) (by norm_num) hη
  have hcm0_σ : ∀ c κ σ, ∫ τ in (0 : ℝ)..1, σ τ = 0 → cmTerm hn c κ σ G y t = 0 :=
    fun c κ σ h0 ↦ by
      simp [cmTerm, mollifyExt_zero hn κ σ G hy, kernelMass_eq_zero_of_sigma_zero hn h0]
  have hcm0_κ : ∀ c κ σ l, l < n - 1 → ∫ s in (-1 : ℝ)..1, κ l s = 0 →
      cmTerm hn c κ σ G y t = 0 := fun c κ σ l hl h0 ↦ by
    simp [cmTerm, mollifyExt_zero hn κ σ G hy, kernelMass_eq_zero_of_kappa_zero hn hl h0]
  dsimp only [d2Terms]
  by_cases hj : j = lastIdx hn
  · by_cases hk : k = lastIdx hn
    · simp only [hj, hk, and_self, ↓reduceIte]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, add_zero, List.map_map, Function.comp_def, List.map_flatMap,
        list_sum_flatMap, eval_list_map_range_eq_sum]
      have hfirst : cmTerm hn (deriv (deriv pRad)) κ₀ timeKernel G y t = G y t := by
        rw [cmTerm, hy, deriv_deriv_pRad_zero, mollifyExt_zero hn κ₀ timeKernel G hy,
          kernelMass_κ₀_ψ hn, one_mul, one_mul]
      have hzero_l : ∀ c, ∑ l ∈ Finset.range (n - 1),
          cmTerm hn c (Function.update κ₀ l (dilDeriv spaceKernel)) timeKernel G y t = 0 :=
        fun c ↦ Finset.sum_eq_zero fun l hl ↦
          hcm0_κ c _ _ l (Finset.mem_range.mp hl) (by simpa using hI_Dη)
      have hzero_l2 : ∀ c, ∑ l ∈ Finset.range (n - 1),
          cmTerm hn c (Function.update κ₀ l (dilDeriv spaceKernel)) (dilDeriv timeKernel) G y t =
            0 := fun c ↦ Finset.sum_eq_zero fun l _ ↦ hcm0_σ c _ _ hI_Dψ
      have hzero_ll : ∑ l ∈ Finset.range (n - 1), ∑ l' ∈ Finset.range (n - 1),
          cmTerm hn (fun r ↦ (1 / 2) * radCutoff r)
            (Function.update (Function.update κ₀ l (dilDeriv spaceKernel)) l'
              (dilDeriv (Function.update κ₀ l (dilDeriv spaceKernel) l')))
            timeKernel G y t = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun l' hl' ↦ ?_
        have hκl := isGoodKernel_update_all isGoodKernel_κ₀ hDη (l := l) l'
        exact hcm0_κ _ _ _ l' (Finset.mem_range.mp hl') (by
          rw [Function.update_self]
          exact integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num) hκl)
      rw [hfirst, hcm0_σ _ _ _ hI_Dψ, hcm0_σ _ _ _ hI_Dψ, hcm0_σ _ _ _ hI_D2ψ,
        hzero_l, hzero_l, hzero_l2, hzero_ll]
      ring
    · simp only [hj, hk, false_and, ↓reduceIte]
      have hk_lt : k.val < n - 1 := by
        have h1 : k.val ≠ n - 1 := fun heq ↦ hk (Fin.ext (heq.trans (lastIdx_val hn).symm))
        omega
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum]
      rw [hcm0_κ _ _ _ k.val hk_lt (by simpa using hI_η'), hcm0_σ _ _ _ hI_Dψ]
      have hsum0 : ∑ l ∈ Finset.range (n - 1),
          cmTerm hn (fun r ↦ -(1 / 2) * radCutoff r)
            (Function.update (Function.update κ₀ l (dilDeriv spaceKernel)) k.val
              (deriv (Function.update κ₀ l (dilDeriv spaceKernel) k.val)))
            timeKernel G y t = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hκl := isGoodKernel_update_all isGoodKernel_κ₀ hDη (l := l) k.val
        exact hcm0_κ _ _ _ k.val hk_lt (by
          rw [Function.update_self]
          exact integral_deriv_eq_zero_of_good (by norm_num) (by norm_num) hκl)
      rw [hsum0]; ring
  · have hj_lt : j.val < n - 1 := by
      have h1 : j.val ≠ n - 1 := fun heq ↦ hj (Fin.ext (heq.trans (lastIdx_val hn).symm))
      omega
    have hκj_good := isGoodKernel_update_all isGoodKernel_κ₀ hη' (l := j.val)
    by_cases hk : k = lastIdx hn
    · simp only [hj, hk, and_false, ↓reduceIte]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum]
      rw [hcm0_κ _ _ _ j.val hj_lt (by simpa using hI_η'), hcm0_σ _ _ _ hI_Dψ]
      have hsum0 : ∑ l ∈ Finset.range (n - 1),
          cmTerm hn (fun r ↦ -(1 / 2) * radCutoff r)
            (Function.update (Function.update κ₀ j.val (deriv spaceKernel)) l
              (dilDeriv (Function.update κ₀ j.val (deriv spaceKernel) l)))
            timeKernel G y t = 0 :=
        Finset.sum_eq_zero fun l hl ↦ hcm0_κ _ _ _ l (Finset.mem_range.mp hl) (by
          rw [Function.update_self]
          exact integral_dilDeriv_eq_zero_of_good (by norm_num) (by norm_num) (hκj_good l))
      rw [hsum0]; ring
    · simp only [hj, hk, and_false, ↓reduceIte]
      have hk_lt : k.val < n - 1 := by
        have h1 : k.val ≠ n - 1 := fun heq ↦ hk (Fin.ext (heq.trans (lastIdx_val hn).symm))
        omega
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
      exact hcm0_κ _ _ _ k.val hk_lt (by
        rw [Function.update_self]
        exact integral_deriv_eq_zero_of_good (by norm_num) (by norm_num) (hκj_good k.val))

private lemma norm_sum_proj_smulRight_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin n → E) :
    ‖∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (v j)‖ ≤ ∑ j : Fin n, ‖v j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  have hx : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hx (norm_nonneg (v j))

/-- **Half-space boundary correction**: given any `C^{0,α}` boundary datum `g` on
`{y_{n-1} = 0} × [-1, 0]` with `g(·, -1) = 0`, constructs `W, DW, D2W, dtW` on
`{0 ≤ y_{n-1}} × [-1, 0]` vanishing at `t = -1` and satisfying `W = DW = ∂_t W = 0` and
`D²_{ij} W = δ_{i,n-1} δ_{j,n-1} g` along `{y_{n-1} = 0}`, with uniform sup and parabolic
`α`-Hölder bounds controlled solely by `C_corr(n, α) * (M_g + H_g)`. -/
theorem exists_halfSpace_correction (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C_corr > 0,
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M_g H_g : ℝ},
        0 ≤ M_g → 0 ≤ H_g →
        let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        let H_cl : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 ≤ y i_last}
        let H_op : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y i_last}
        (∀ y, y i_last = 0 → g y (-1) = 0) →
        (∀ y, y i_last = 0 → ∀ t ∈ Icc (-1 : ℝ) 0, |g y t| ≤ M_g) →
        (∀ y₁, y₁ i_last = 0 → ∀ t₁ ∈ Icc (-1 : ℝ) 0,
          ∀ y₂, y₂ i_last = 0 → ∀ t₂ ∈ Icc (-1 : ℝ) 0,
            |g y₁ t₁ - g y₂ t₂| ≤ H_g * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) →
        ∃ (W : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
          (DW : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (D2W : EuclideanSpace ℝ (Fin n) → ℝ →
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (dtW : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
          (∀ y ∈ H_cl, W y (-1) = 0) ∧
          (∀ y ∈ H_cl, y i_last = 0 → ∀ t ∈ Icc (-1 : ℝ) 0,
            W y t = 0 ∧ DW y t = 0 ∧ dtW y t = 0 ∧
            ∀ i j, D2W y t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
              if i = i_last ∧ j = i_last then g y t else 0) ∧
          (∀ y ∈ H_op, ∀ t ∈ Icc (-1 : ℝ) 0, HasFDerivAt (fun x ↦ W x t) (DW y t) y) ∧
          (∀ y ∈ H_op, ∀ t ∈ Icc (-1 : ℝ) 0, HasFDerivAt (fun x ↦ DW x t) (D2W y t) y) ∧
          (∀ y ∈ H_cl, ∀ t ∈ Icc (-1 : ℝ) 0, HasDerivAt (W y) (dtW y t) t) ∧
          let B := C_corr * (M_g + H_g)
          (∀ y ∈ H_cl, ∀ t ∈ Icc (-1 : ℝ) 0,
            |W y t| ≤ B ∧ ‖DW y t‖ ≤ B ∧ ‖D2W y t‖ ≤ B ∧ |dtW y t| ≤ B) ∧
          (∀ y₁ ∈ H_cl, ∀ t₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂ ∈ H_cl, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
            let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
            |W y₁ t₁ - W y₂ t₂| ≤ B * dα ∧
            ‖DW y₁ t₁ - DW y₂ t₂‖ ≤ B * dα ∧
            ‖D2W y₁ t₁ - D2W y₂ t₂‖ ≤ B * dα ∧
            |dtW y₁ t₁ - dtW y₂ t₂| ≤ B * dα) := by
  have hκ0 : ∀ i < n - 1, IsGoodKernel (-2 / 3) (2 / 3) (κ₀ i) := fun i _ ↦ isGoodKernel_κ₀ i
  have hψ := isGoodKernel_timeKernel
  obtain ⟨C_W, hCW_nn, hW_est⟩ := bound_and_holder_cutoff_mul_mollify hn hα1.le
    contDiff_pRad (fun _ hr ↦ pRad_eq_zero_of_ge hr) hκ0 hψ
  obtain ⟨C_dt, hCdt_nn, hdt_est⟩ := bound_and_holder_cutoff_mul_mollify hn hα1.le
    (c := fun r ↦ (1 / 2 : ℝ) * radCutoff r)
    (contDiff_const.mul contDiff_radCutoff) (fun _ hr ↦ by simp [radCutoff_zero hr])
    hκ0 (isGoodKernel_deriv hψ)
  have hd1_ex : ∀ j : Fin n, ∃ C ≥ 0,
      ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M H : ℝ}, 0 ≤ M → 0 ≤ H →
        Continuous (uncurry G) → (∀ x s, |G x s| ≤ M) →
        (∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
          ((d1Terms hn j).map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G y t).sum
        (∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ y (lastIdx hn) → ∀ t : ℝ, |F y t| ≤ C * (M + H)) ∧
        (∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) →
          ∀ t₁ t₂ : ℝ, |F y₁ t₁ - F y₂ t₂| ≤
            C * (M + H) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :=
    fun j ↦ bound_and_holder_cmList hn hα1.le (d1Terms hn j) (d1Terms_good hn j)
  choose C_d1 hCd1_nn hd1_est using hd1_ex
  have hd2_ex : ∀ k j : Fin n, ∃ C ≥ 0,
      ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M H : ℝ}, 0 ≤ M → 0 ≤ H →
        Continuous (uncurry G) → (∀ x s, |G x s| ≤ M) →
        (∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
          ((d2Terms hn k j).map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G y t).sum
        (∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ y (lastIdx hn) → ∀ t : ℝ, |F y t| ≤ C * (M + H)) ∧
        (∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) →
          ∀ t₁ t₂ : ℝ, |F y₁ t₁ - F y₂ t₂| ≤
            C * (M + H) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) :=
    fun k j ↦ bound_and_holder_cmList hn hα1.le (d2Terms hn k j) (d2Terms_good hn k j)
  choose C_d2 hCd2_nn hd2_est using hd2_ex
  let C_corr : ℝ := 1 + C_W + C_dt + (∑ j : Fin n, C_d1 j) + ∑ k : Fin n, ∑ j : Fin n, C_d2 k j
  have hC1_nn : 0 ≤ ∑ j : Fin n, C_d1 j := Finset.sum_nonneg fun j _ ↦ hCd1_nn j
  have hC2_nn : 0 ≤ ∑ k : Fin n, ∑ j : Fin n, C_d2 k j :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hCd2_nn k j
  refine ⟨C_corr, by positivity, ?_⟩
  intro g M_g H_g hMg hHg i_last H_cl H_op hg_init hg_bd hg_h
  have hil_eq : i_last = lastIdx hn := Fin.ext (lastIdx_val hn).symm
  dsimp only [H_cl, H_op] at *
  simp only [hil_eq] at *
  let G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ g (projTang hn y) (max (-1) (min t 0))
  have hclamp_mem : ∀ t : ℝ, max (-1 : ℝ) (min t 0) ∈ Icc (-1 : ℝ) 0 := fun t ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hclamp_lip : ∀ t₁ t₂ : ℝ,
      |max (-1 : ℝ) (min t₁ 0) - max (-1 : ℝ) (min t₂ 0)| ≤ |t₁ - t₂| := fun t₁ t₂ ↦ by
    have h1 : |max (-1 : ℝ) (min t₁ 0) - max (-1 : ℝ) (min t₂ 0)| ≤ |min t₁ 0 - min t₂ 0| := by
      simp only [max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le (min t₁ 0 - min t₂ 0), le_abs_self (min t₁ 0 - min t₂ 0)]
    have h2 : |min t₁ 0 - min t₂ 0| ≤ |t₁ - t₂| := by
      simp only [min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le (t₁ - t₂), le_abs_self (t₁ - t₂)]
    exact h1.trans h2
  have hG_bd : ∀ y t, |G y t| ≤ M_g := fun y t ↦
    hg_bd (projTang hn y) (projTang_last hn y) _ (hclamp_mem t)
  have hG_h : ∀ z₁ z₂, |G z₁.1 z₁.2 - G z₂.1 z₂.2| ≤ H_g * parabolicDist z₁ z₂ ^ (α : ℝ) :=
    fun z₁ z₂ ↦ by
      have hd_le : parabolicDist (projTang hn z₁.1, max (-1) (min z₁.2 0))
          (projTang hn z₂.1, max (-1) (min z₂.2 0)) ≤ parabolicDist z₁ z₂ := by
        rw [parabolicDist_def, parabolicDist_def]
        exact add_le_add (norm_projTang_sub_le hn z₁.1 z₂.1)
          (Real.sqrt_le_sqrt (hclamp_lip z₁.2 z₂.2))
      exact (hg_h _ (projTang_last hn z₁.1) _ (hclamp_mem z₁.2)
        _ (projTang_last hn z₂.1) _ (hclamp_mem z₂.2)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (parabolicDist_nonneg _ _) hd_le
          (NNReal.coe_nonneg α)) hHg)
  have hG_cont : Continuous (uncurry G) := by
    rw [Metric.continuous_iff]
    intro z₀ ε hε
    have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
    let η : ℝ := min 1 ((ε / (H_g + 1)) ^ (1 / (α : ℝ)) / 2)
    have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
    have hη_le1 : η ≤ 1 := min_le_left _ _
    let δ : ℝ := (η / 2) ^ 2
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    have hdx : ‖z.1 - z₀.1‖ < δ := by
      have := (Prod.dist_eq (x := z) (y := z₀)) ▸ hz
      exact lt_of_le_of_lt (le_max_left _ _) this
    have hdt : |z.2 - z₀.2| < δ := by
      have := (Prod.dist_eq (x := z) (y := z₀)) ▸ hz
      simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) this
    have hδ_le_half : δ ≤ η / 2 := by dsimp only [δ]; nlinarith
    have hsqrt_δ : Real.sqrt δ = η / 2 := Real.sqrt_sq (by positivity)
    have hd_lt : parabolicDist z z₀ < η := by
      rw [parabolicDist_def]
      have h2 : Real.sqrt |z.2 - z₀.2| < η / 2 :=
        hsqrt_δ ▸ Real.sqrt_lt_sqrt (abs_nonneg _) hdt
      linarith
    have hη_lt : η < (ε / (H_g + 1)) ^ (1 / (α : ℝ)) :=
      (min_le_right _ _).trans_lt (half_lt_self (by positivity))
    have hpow_lt : parabolicDist z z₀ ^ (α : ℝ) < ε / (H_g + 1) := by
      calc parabolicDist z z₀ ^ (α : ℝ)
          < ((ε / (H_g + 1)) ^ (1 / (α : ℝ))) ^ (α : ℝ) :=
            Real.rpow_lt_rpow (parabolicDist_nonneg _ _) (hd_lt.trans hη_lt) hα_pos
        _ = (ε / (H_g + 1)) ^ ((1 / (α : ℝ)) * (α : ℝ)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = ε / (H_g + 1) := by rw [one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hHg_lt : H_g * (ε / (H_g + 1)) < ε := by
      have hden : 0 < H_g + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
    exact (hG_h z z₀).trans_lt ((mul_le_mul_of_nonneg_left hpow_lt.le hHg).trans_lt hHg_lt)
  have hG_last : ∀ x (a : ℝ) u, G (x + a • EuclideanSpace.single (lastIdx hn) 1) u = G x u :=
    fun x a u ↦ by dsimp only [G]; rw [projTang_add_last]
  let W : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ cmTerm hn pRad κ₀ timeKernel G y t
  let dtW : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y t ↦ cmTerm hn (fun r ↦ (1 / 2) * radCutoff r) κ₀ (deriv timeKernel) G y t
  let d1W : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun j y t ↦
    ((d1Terms hn j).map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G y t).sum
  let d2W : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun k j y t ↦
    ((d2Terms hn k j).map fun e ↦ cmTerm hn e.1 e.2.1 e.2.2 G y t).sum
  let DW : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun y t ↦
    ∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d1W j y t)
  let D2W : EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun y t ↦
    ∑ k : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
      (∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j y t))
  obtain ⟨hW_s, hW_h⟩ := hW_est hMg hHg hG_cont hG_bd hG_h
  obtain ⟨hdt_s, hdt_h⟩ := hdt_est hMg hHg hG_cont hG_bd hG_h
  have hd1_s : ∀ j y, 0 ≤ y (lastIdx hn) → ∀ t, |d1W j y t| ≤ C_d1 j * (M_g + H_g) :=
    fun j ↦ (hd1_est j hMg hHg hG_cont hG_bd hG_h).1
  have hd1_h : ∀ j y₁ y₂, 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) → ∀ t₁ t₂,
      |d1W j y₁ t₁ - d1W j y₂ t₂| ≤
        C_d1 j * (M_g + H_g) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) :=
    fun j ↦ (hd1_est j hMg hHg hG_cont hG_bd hG_h).2
  have hd2_s : ∀ k j y, 0 ≤ y (lastIdx hn) → ∀ t, |d2W k j y t| ≤ C_d2 k j * (M_g + H_g) :=
    fun k j ↦ (hd2_est k j hMg hHg hG_cont hG_bd hG_h).1
  have hd2_h : ∀ k j y₁ y₂, 0 ≤ y₁ (lastIdx hn) → 0 ≤ y₂ (lastIdx hn) → ∀ t₁ t₂,
      |d2W k j y₁ t₁ - d2W k j y₂ t₂| ≤
        C_d2 k j * (M_g + H_g) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ) :=
    fun k j ↦ (hd2_est k j hMg hHg hG_cont hG_bd hG_h).2
  have hcont_of_hold : ∀ {E : Type} [NormedAddCommGroup E] {F : EuclideanSpace ℝ (Fin n) → E}
      {C : ℝ}, 0 ≤ C →
      (∀ x₁ x₂, 0 ≤ x₁ (lastIdx hn) → 0 ≤ x₂ (lastIdx hn) →
        ‖F x₁ - F x₂‖ ≤ C * ‖x₁ - x₂‖ ^ (α : ℝ)) →
      ∀ y ∈ {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastIdx hn)}, ContinuousAt F y := by
    intro E _ F C hC hFh y hy
    have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hy_pos : 0 < y (lastIdx hn) := hy
    let δ : ℝ := min (y (lastIdx hn)) ((ε / (C + 1)) ^ (1 / (α : ℝ)))
    have hδ_pos : 0 < δ := lt_min hy_pos (by positivity)
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    rw [dist_eq_norm] at hx
    have hx_pos : 0 ≤ x (lastIdx hn) := by
      have h1 : |x (lastIdx hn) - y (lastIdx hn)| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (lastIdx hn)
      have h2 : ‖x - y‖ < y (lastIdx hn) := hx.trans_le (min_le_left _ _)
      linarith [neg_abs_le (x (lastIdx hn) - y (lastIdx hn))]
    have hpow : ‖x - y‖ ^ (α : ℝ) < ε / (C + 1) := by
      calc ‖x - y‖ ^ (α : ℝ)
          < ((ε / (C + 1)) ^ (1 / (α : ℝ))) ^ (α : ℝ) :=
            Real.rpow_lt_rpow (norm_nonneg _) (hx.trans_le (min_le_right _ _)) hα_pos
        _ = (ε / (C + 1)) ^ ((1 / (α : ℝ)) * (α : ℝ)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = ε / (C + 1) := by rw [one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hC_lt : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < C + 1)]; nlinarith
    rw [dist_eq_norm]
    exact (hFh x y hx_pos hy_pos.le).trans_lt
      ((mul_le_mul_of_nonneg_left hpow.le hC).trans_lt hC_lt)
  have hHop_open : IsOpen {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastIdx hn)} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx hn)).continuous
  have hI_ψ' : ∫ τ in (0 : ℝ)..1, deriv timeKernel τ = 0 :=
    integral_deriv_eq_zero_of_good (by norm_num) (by norm_num) hψ
  refine ⟨W, DW, D2W, dtW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Initial trace `W y (-1) = 0` on `H_cl`.
    intro y hy
    by_cases hpos : 0 < y (lastIdx hn)
    · dsimp only [W, cmTerm]
      rw [mollifyExt_pos hn _ _ G hpos]
      have hG0 : ∀ x s, s ≤ -1 → G x s = 0 := fun x s hs ↦ by
        dsimp only [G]
        have hm : max (-1 : ℝ) (min s 0) = -1 := by
          rw [min_eq_left (by linarith), max_eq_left hs]
        rw [hm]; exact hg_init _ (projTang_last hn x)
      rw [mollifyAux_eq_zero_of_le hn hG0, mul_zero]
    · have h0 : y (lastIdx hn) = 0 := le_antisymm (not_lt.mp hpos) hy
      simp [W, cmTerm, h0, pRad_zero]
  · -- (2) Boundary jet on `{y i_last = 0} × [-1, 0]`.
    intro y _ hy0 t ht
    have hW0 : W y t = 0 := by simp [W, cmTerm, hy0, pRad_zero]
    have hdt0 : dtW y t = 0 := by
      simp [dtW, cmTerm, mollifyExt_zero hn _ _ G hy0,
        kernelMass_eq_zero_of_sigma_zero hn hI_ψ']
    have hDW0 : DW y t = 0 := by
      have hd10 : ∀ j : Fin n, d1W j y t = 0 := fun j ↦ by
        dsimp only [d1W, d1Terms]
        split_ifs
        · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
            List.sum_nil, add_zero, List.map_map, Function.comp_def, eval_list_map_range_eq_sum]
          simp [cmTerm, hy0, deriv_pRad_zero, qRad_zero]
        · simp [cmTerm, hy0, qRad_zero]
      simp [DW, hd10]
    refine ⟨hW0, hDW0, hdt0, fun i j ↦ ?_⟩
    have hev : D2W y t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = d2W i j y t := by
      simp only [D2W, sum_apply, ContinuousLinearMap.smulRight_apply,
        EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_smul, sum_apply, ContinuousLinearMap.smulRight_apply,
          PiLp.proj_apply, PiLp.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      · intro a _ hai; simp [hai]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hev]
    dsimp only [d2W]
    rw [d2_boundary_value hn G hy0 t i j]
    have hG_eq : G y t = g y t := by
      dsimp only [G]
      rw [projTang_eq_self_of_last_zero hn hy0, min_eq_left ht.2, max_eq_right ht.1]
    rw [hG_eq]
  · -- (3) `HasFDerivAt (W · t) (DW y t) y` on `H_op`.
    intro y hy t _
    exact hasFDerivAt_of_partialDerivs (f := fun x ↦ W x t) (df := fun j x ↦ d1W j x t)
      hHop_open hy
      (fun j x hx ↦ (evalList_deriv_eq hn hG_cont hG_last hx t).1 j)
      (fun j ↦ hcont_of_hold (mul_nonneg (hCd1_nn j) (add_nonneg hMg hHg))
        (fun x₁ x₂ h1 h2 ↦ by
          simpa [Real.norm_eq_abs, parabolicDist_def] using hd1_h j x₁ x₂ h1 h2 t t) y hy)
  · -- (4) `HasFDerivAt (DW · t) (D2W y t) y` on `H_op`.
    intro y hy t _
    refine hasFDerivAt_of_partialDerivs (f := fun x ↦ DW x t)
      (df := fun k x ↦ ∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j x t))
      hHop_open hy (fun k x hx ↦ ?_) (fun k ↦ ?_)
    · have hsum : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          HasDerivAt (fun s : ℝ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
            (d1W j (x + s • EuclideanSpace.single k 1) t))
            ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j x t)) 0 := fun j _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ d1W j (x + s • EuclideanSpace.single k 1) t)
            (d2W k j x t) 0 := (evalList_deriv_eq hn hG_cont hG_last hx t).2 k j
        have h2 := h1.smul_const (EuclideanSpace.proj (𝕜 := ℝ) j)
        have hfun : (fun s : ℝ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
            (d1W j (x + s • EuclideanSpace.single k 1) t)) =
            fun s : ℝ ↦ d1W j (x + s • EuclideanSpace.single k 1) t •
              EuclideanSpace.proj (𝕜 := ℝ) j := by
          ext s v; simp [mul_comm]
        have hder : (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j x t) =
            d2W k j x t • EuclideanSpace.proj (𝕜 := ℝ) j := by
          ext v; simp [mul_comm]
        rw [hfun, hder]; exact h2
      simpa [DW] using HasDerivAt.fun_sum hsum
    · refine hcont_of_hold
        (C := (∑ j : Fin n, C_d2 k j) * (M_g + H_g))
        (mul_nonneg (Finset.sum_nonneg fun j _ ↦ hCd2_nn k j) (add_nonneg hMg hHg))
        (fun x₁ x₂ h1 h2 ↦ ?_) y hy
      have hsub : (∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j x₁ t)) -
          (∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j x₂ t)) =
          ∑ j : Fin n,
            (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j x₁ t - d2W k j x₂ t) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ext v; simp [mul_sub]
      rw [hsub]
      refine (norm_sum_proj_smulRight_le _).trans ?_
      calc ∑ j : Fin n, ‖d2W k j x₁ t - d2W k j x₂ t‖
          ≤ ∑ j : Fin n, C_d2 k j * (M_g + H_g) * ‖x₁ - x₂‖ ^ (α : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ by
              simpa [Real.norm_eq_abs, parabolicDist_def] using hd2_h k j x₁ x₂ h1 h2 t t
        _ = (∑ j : Fin n, C_d2 k j) * (M_g + H_g) * ‖x₁ - x₂‖ ^ (α : ℝ) := by
            simp_rw [← Finset.sum_mul]
  · -- (5) `HasDerivAt (W y) (dtW y t) t` on `H_cl`.
    intro y hy t _
    by_cases hpos : 0 < y (lastIdx hn)
    · let r := y (lastIdx hn)
      have hr : r ≠ 0 := hpos.ne'
      have hfun : W y = fun s ↦ pRad r * mollifyAux hn (n - 1) κ₀ timeKernel r G y s := by
        ext s; dsimp only [W, cmTerm]; rw [mollifyExt_pos hn _ _ G hpos]
      rw [hfun]
      have h1 := (hasDerivAt_mollifyAux_time hn (n - 1) κ₀ timeKernel hpos y t
        hκ0 hψ hG_cont).const_mul (pRad r)
      refine h1.congr_deriv ?_
      dsimp only [dtW, cmTerm]
      rw [mollifyExt_pos hn _ _ G hpos]
      have hpr : pRad r * (1 / r ^ 2) = (1 / 2) * radCutoff r := by
        dsimp only [pRad]; field_simp [hr]
      rw [← mul_assoc, hpr]
    · have h0 : y (lastIdx hn) = 0 := le_antisymm (not_lt.mp hpos) hy
      have hfun : W y = fun _ ↦ (0 : ℝ) := by ext s; simp [W, cmTerm, h0, pRad_zero]
      have hdt0 : dtW y t = 0 := by
        simp [dtW, cmTerm, mollifyExt_zero hn _ _ G h0,
          kernelMass_eq_zero_of_sigma_zero hn hI_ψ']
      rw [hfun, hdt0]; exact hasDerivAt_const t (0 : ℝ)
  · -- (6) Uniform sup bounds on `H_cl × [-1, 0]`.
    intro y hy t _
    have hMH : 0 ≤ M_g + H_g := add_nonneg hMg hHg
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hW_s y hy t).trans (mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH)
    · refine (norm_sum_proj_smulRight_le _).trans ?_
      calc ∑ j : Fin n, ‖d1W j y t‖
          ≤ ∑ j : Fin n, C_d1 j * (M_g + H_g) :=
            Finset.sum_le_sum fun j _ ↦ by simpa [Real.norm_eq_abs] using hd1_s j y hy t
        _ = (∑ j : Fin n, C_d1 j) * (M_g + H_g) := (Finset.sum_mul _ _ _).symm
        _ ≤ C_corr * (M_g + H_g) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH
    · refine (norm_sum_proj_smulRight_le _).trans ?_
      calc ∑ k : Fin n, ‖∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d2W k j y t)‖
          ≤ ∑ k : Fin n, ∑ j : Fin n, C_d2 k j * (M_g + H_g) :=
            Finset.sum_le_sum fun k _ ↦ (norm_sum_proj_smulRight_le _).trans
              (Finset.sum_le_sum fun j _ ↦ by simpa [Real.norm_eq_abs] using hd2_s k j y hy t)
        _ = (∑ k : Fin n, ∑ j : Fin n, C_d2 k j) * (M_g + H_g) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ C_corr * (M_g + H_g) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH
    · exact (hdt_s y hy t).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH)
  · -- (7) Parabolic `α`-Hölder bounds on `H_cl × [-1, 0]`.
    intro y₁ hy₁ t₁ _ y₂ hy₂ t₂ _
    let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
    have hMH : 0 ≤ M_g + H_g := add_nonneg hMg hHg
    have hdα_nn : 0 ≤ dα := Real.rpow_nonneg (parabolicDist_nonneg _ _) _
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hW_h y₁ y₂ hy₁ hy₂ t₁ t₂).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH) hdα_nn)
    · have hsub : DW y₁ t₁ - DW y₂ t₂ =
          ∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d1W j y₁ t₁ - d1W j y₂ t₂) := by
        dsimp only [DW]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ext v; simp [mul_sub]
      rw [hsub]
      refine (norm_sum_proj_smulRight_le _).trans ?_
      calc ∑ j : Fin n, ‖d1W j y₁ t₁ - d1W j y₂ t₂‖
          ≤ ∑ j : Fin n, C_d1 j * (M_g + H_g) * dα :=
            Finset.sum_le_sum fun j _ ↦ by
              simpa [Real.norm_eq_abs] using hd1_h j y₁ y₂ hy₁ hy₂ t₁ t₂
        _ = (∑ j : Fin n, C_d1 j) * (M_g + H_g) * dα := by simp_rw [← Finset.sum_mul]
        _ ≤ C_corr * (M_g + H_g) * dα := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH) hdα_nn
    · have hsub : D2W y₁ t₁ - D2W y₂ t₂ =
          ∑ k : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
            (∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
              (d2W k j y₁ t₁ - d2W k j y₂ t₂)) := by
        dsimp only [D2W]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ext v w
        simp [sum_apply, Finset.sum_sub_distrib, mul_sub]
      rw [hsub]
      refine (norm_sum_proj_smulRight_le _).trans ?_
      calc ∑ k : Fin n, ‖∑ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
              (d2W k j y₁ t₁ - d2W k j y₂ t₂)‖
          ≤ ∑ k : Fin n, ∑ j : Fin n, C_d2 k j * (M_g + H_g) * dα :=
            Finset.sum_le_sum fun k _ ↦ (norm_sum_proj_smulRight_le _).trans
              (Finset.sum_le_sum fun j _ ↦ by
                simpa [Real.norm_eq_abs] using hd2_h k j y₁ y₂ hy₁ hy₂ t₁ t₂)
        _ = (∑ k : Fin n, ∑ j : Fin n, C_d2 k j) * (M_g + H_g) * dα := by
            simp_rw [← Finset.sum_mul]
        _ ≤ C_corr * (M_g + H_g) * dα := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH) hdα_nn
    · exact (hdt_h y₁ y₂ hy₁ hy₂ t₁ t₂).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C_corr]; linarith) hMH) hdα_nn)

end HalfSpaceCorrection

end TauCeti.PDE

end
