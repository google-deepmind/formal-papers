/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MusielakSobolev.MusielakFunction

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Musielak--Sobolev Conjugates

Pointwise and spatial Donaldson--Trudinger fractional Sobolev conjugate $N$-functions in
dimension `d ≥ 1` with fractional order `s > 0` (`s ∈ (0, 1)` in applications):

1. **Fractional conjugate exponent (`fracSobolevConjugateExp d s p`)**: `d * p / (d - s * p)`,
   reciprocal identity `(fracSobolevConjugateExp d s p)⁻¹ = p⁻¹ - s / d`, and strict monotonicity
   on `(0, d / s)`.
2. **Fractional Donaldson--Trudinger condition (`FracDonaldsonTrudinger`,
   `FracDonaldsonTrudingerOn`, `UniformFracDTZeroBoundOn`)**: local integrability on `(0, 1]` and
   divergence on `[1, ∞)` of `Φ⁻¹(τ) * τ ^ (-((d + s) / d))`, inverse conjugate
   `fracSobolevConjugateInv d s Φ`, and forward conjugate `fracSobolevConjugate d s Φ`, together
   with `IsNFunction` and `IsGenNFunction` stability (concavity of the inverse conjugate via
   `AntitoneOn.concaveOn_of_deriv` and convexity of epigraph via `convexOn_of_convex_epigraph`,
   without requiring scaling hypotheses).

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Fractional Sobolev conjugate exponent -/

section FractionalConjugateExponent

/-- Fractional Sobolev conjugate exponent `d * p / (d - s * p)` in dimension `d` with order `s`.
-/
def fracSobolevConjugateExp (d : ℕ) (s p : ℝ) : ℝ := (d : ℝ) * p / ((d : ℝ) - s * p)

theorem fracSobolevConjugateExp_def (d : ℕ) (s p : ℝ) :
    fracSobolevConjugateExp d s p = (d : ℝ) * p / ((d : ℝ) - s * p) := rfl

@[simp, grind =]
theorem fracSobolevConjugateExp_zero (d : ℕ) (s : ℝ) : fracSobolevConjugateExp d s 0 = 0 := by
  simp [fracSobolevConjugateExp_def]

/-- Positivity of `fracSobolevConjugateExp d s p` for `0 < s`, `0 < p`, and `s * p < d`. -/
theorem fracSobolevConjugateExp_pos {d : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hsp : s * p < (d : ℝ)) : 0 < fracSobolevConjugateExp d s p :=
  div_pos (mul_pos (lt_trans (mul_pos hs hp) hsp) hp) (sub_pos.2 hsp)

/-- Strict enlargement `p < fracSobolevConjugateExp d s p` for `0 < s`, `0 < p`, `s * p < d`. -/
theorem lt_fracSobolevConjugateExp {d : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hsp : s * p < (d : ℝ)) : p < fracSobolevConjugateExp d s p := by
  rw [fracSobolevConjugateExp_def, lt_div_iff₀ (sub_pos.2 hsp)]
  nlinarith [mul_pos hs (sq_pos_of_pos hp)]

/-- For `0 < s`, `1 ≤ p`, and `s * p < d`, `1 < fracSobolevConjugateExp d s p`. -/
theorem one_lt_fracSobolevConjugateExp {d : ℕ} {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p)
    (hsp : s * p < (d : ℝ)) : 1 < fracSobolevConjugateExp d s p :=
  lt_of_le_of_lt hp (lt_fracSobolevConjugateExp hs (lt_of_lt_of_le zero_lt_one hp) hsp)

/-- Strict monotonicity of `fracSobolevConjugateExp d s` on `(0, d / s)`. -/
theorem fracSobolevConjugateExp_strictMono {d : ℕ} {s p q : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hpq : p < q) (hsq : s * q < (d : ℝ)) :
    fracSobolevConjugateExp d s p < fracSobolevConjugateExp d s q := by
  have hsp : s * p < (d : ℝ) := (mul_lt_mul_of_pos_left hpq hs).trans hsq
  have hd : 0 < (d : ℝ) := (mul_pos hs (lt_trans hp hpq)).trans hsq
  rw [fracSobolevConjugateExp_def, fracSobolevConjugateExp_def,
    div_lt_div_iff₀ (sub_pos.2 hsp) (sub_pos.2 hsq)]
  nlinarith [mul_pos (sq_pos_of_pos hd) (sub_pos.2 hpq)]

/-- Monotonicity of `fracSobolevConjugateExp d s` on `(0, d / s)`. -/
theorem fracSobolevConjugateExp_mono {d : ℕ} {s p q : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hpq : p ≤ q) (hsq : s * q < (d : ℝ)) :
    fracSobolevConjugateExp d s p ≤ fracSobolevConjugateExp d s q :=
  (eq_or_lt_of_le hpq).elim (· ▸ le_rfl) fun h ↦
    (fracSobolevConjugateExp_strictMono hs hp h hsq).le

/-- Reciprocal identity `(fracSobolevConjugateExp d s p)⁻¹ = p⁻¹ - s / d`. -/
theorem inv_fracSobolevConjugateExp_eq {d : ℕ} {s p : ℝ} (hd : 0 < d) (hp : 0 < p) :
    (fracSobolevConjugateExp d s p)⁻¹ = p⁻¹ - s / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [fracSobolevConjugateExp_def, inv_div]
  field_simp [hp.ne', hd_pos.ne']

end FractionalConjugateExponent

/-! ### 2. Fractional Donaldson--Trudinger condition and Musielak--Sobolev conjugates -/

section FractionalConjugateCore

/-- Integrand `τ ↦ Φ⁻¹(τ) * τ ^ (-((d + s) / d))` defining the inverse fractional conjugate. -/
def fracConjugateIntegrand (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  nFunctionInv Φ τ * τ ^ (-(((d : ℝ) + s) / (d : ℝ)))

theorem fracConjugateIntegrand_def (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) (τ : ℝ) :
    fracConjugateIntegrand d s Φ τ = nFunctionInv Φ τ * τ ^ (-(((d : ℝ) + s) / (d : ℝ))) := rfl

/-- Subcritical fractional Donaldson--Trudinger condition for `Φ : ℝ → ℝ`: integrability near `0`
and divergence of the tail integral on `[1, ∞)`. -/
def FracDonaldsonTrudinger (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) : Prop :=
  IntegrableOn (fracConjugateIntegrand d s Φ) (Ioc 0 1) volume ∧
    (∫⁻ τ in Ici (1 : ℝ), ENNReal.ofReal (fracConjugateIntegrand d s Φ τ)) = ∞

@[simp, grind =]
theorem fracDonaldsonTrudinger_iff {d : ℕ} {s : ℝ} {Φ : ℝ → ℝ} :
    FracDonaldsonTrudinger d s Φ ↔
      IntegrableOn (fracConjugateIntegrand d s Φ) (Ioc 0 1) volume ∧
        (∫⁻ τ in Ici (1 : ℝ), ENNReal.ofReal (fracConjugateIntegrand d s Φ τ)) = ∞ :=
  Iff.rfl

/-- Spatial fractional Donaldson--Trudinger condition for `Φ : X → ℝ → ℝ` on `S ⊆ X`. -/
def FracDonaldsonTrudingerOn {X : Type*} (S : Set X) (d : ℕ) (s : ℝ) (Φ : X → ℝ → ℝ) : Prop :=
  ∀ x ∈ S, FracDonaldsonTrudinger d s (Φ x)

@[simp, grind =]
theorem fracDonaldsonTrudingerOn_iff {X : Type*} {S : Set X} {d : ℕ} {s : ℝ} {Φ : X → ℝ → ℝ} :
    FracDonaldsonTrudingerOn S d s Φ ↔ ∀ x ∈ S, FracDonaldsonTrudinger d s (Φ x) := Iff.rfl

theorem FracDonaldsonTrudingerOn.mono {X : Type*} {S T : Set X} {d : ℕ} {s : ℝ} {Φ : X → ℝ → ℝ}
    (h : FracDonaldsonTrudingerOn T d s Φ) (hST : S ⊆ T) : FracDonaldsonTrudingerOn S d s Φ :=
  fun x hx ↦ h x (hST hx)

/-- Inverse fractional Musielak--Sobolev conjugate `(Φ^*)⁻¹(u) = ∫₀^{|u|} Φ⁻¹(τ) τ^{-(d+s)/d} dτ`.
-/
def fracSobolevConjugateInv (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..|u|, fracConjugateIntegrand d s Φ τ

theorem fracSobolevConjugateInv_def (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) (u : ℝ) :
    fracSobolevConjugateInv d s Φ u = ∫ τ in (0 : ℝ)..|u|, fracConjugateIntegrand d s Φ τ := rfl

@[simp, grind =]
theorem fracSobolevConjugateInv_zero (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) :
    fracSobolevConjugateInv d s Φ 0 = 0 := by simp [fracSobolevConjugateInv_def]

@[simp, grind =]
theorem fracSobolevConjugateInv_neg (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) (u : ℝ) :
    fracSobolevConjugateInv d s Φ (-u) = fracSobolevConjugateInv d s Φ u := by
  simp [fracSobolevConjugateInv_def]

@[simp, grind =]
theorem fracSobolevConjugateInv_abs (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) (u : ℝ) :
    fracSobolevConjugateInv d s Φ |u| = fracSobolevConjugateInv d s Φ u := by
  simp [fracSobolevConjugateInv_def]

theorem fracSobolevConjugateInv_of_nonneg (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    fracSobolevConjugateInv d s Φ u = ∫ τ in (0 : ℝ)..u, fracConjugateIntegrand d s Φ τ := by
  rw [fracSobolevConjugateInv_def, abs_of_nonneg hu]

/-- Uniform bound on `∫₀¹ Φ_x⁻¹(τ) τ^{-(d+s)/d} dτ` across `x ∈ S`. -/
def UniformFracDTZeroBoundOn {X : Type*} (S : Set X) (d : ℕ) (s : ℝ) (Φ : X → ℝ → ℝ)
    (K₀ : ℝ) : Prop :=
  0 < K₀ ∧ ∀ x ∈ S, fracSobolevConjugateInv d s (Φ x) 1 ≤ K₀

@[simp, grind =]
theorem uniformFracDTZeroBoundOn_iff {X : Type*} {S : Set X} {d : ℕ} {s : ℝ} {Φ : X → ℝ → ℝ}
    {K₀ : ℝ} : UniformFracDTZeroBoundOn S d s Φ K₀ ↔
      0 < K₀ ∧ ∀ x ∈ S, fracSobolevConjugateInv d s (Φ x) 1 ≤ K₀ :=
  Iff.rfl

theorem UniformFracDTZeroBoundOn.mono {X : Type*} {S T : Set X} {d : ℕ} {s : ℝ}
    {Φ : X → ℝ → ℝ} {K₀ : ℝ} (h : UniformFracDTZeroBoundOn T d s Φ K₀) (hST : S ⊆ T) :
    UniformFracDTZeroBoundOn S d s Φ K₀ :=
  ⟨h.1, fun x hx ↦ h.2 x (hST hx)⟩

/-- Forward fractional Sobolev conjugate `Φ^*(t)` solving `(Φ^*)⁻¹(|t|) = Φ^*` for `t ≠ 0` and
`0` at `t = 0`. -/
def fracSobolevConjugate (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else sSup {u : ℝ | 0 ≤ u ∧ fracSobolevConjugateInv d s Φ u ≤ |t|}

theorem fracSobolevConjugate_def (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    fracSobolevConjugate d s Φ t =
      if t = 0 then 0 else sSup {u : ℝ | 0 ≤ u ∧ fracSobolevConjugateInv d s Φ u ≤ |t|} :=
  rfl

@[simp, grind =]
theorem fracSobolevConjugate_zero (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) :
    fracSobolevConjugate d s Φ 0 = 0 := by simp [fracSobolevConjugate_def]

@[simp, grind =]
theorem fracSobolevConjugate_neg (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    fracSobolevConjugate d s Φ (-t) = fracSobolevConjugate d s Φ t := by
  simp [fracSobolevConjugate_def]

theorem fracSobolevConjugate_even (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) :
    Function.Even (fracSobolevConjugate d s Φ) :=
  fracSobolevConjugate_neg d s Φ

@[simp, grind =]
theorem fracSobolevConjugate_abs (d : ℕ) (s : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    fracSobolevConjugate d s Φ |t| = fracSobolevConjugate d s Φ t := by
  simp [fracSobolevConjugate_def]

/-- Strict positivity of `nFunctionInv Φ τ` at any `τ > 0` for an $N$-function `Φ`. -/
theorem IsNFunction.nFunctionInv_pos {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {τ : ℝ} (hτ : 0 < τ) :
    0 < nFunctionInv Φ τ := by
  simpa [nFunctionInv_zero] using hΦ.strictMonoOn_nFunctionInv le_rfl hτ.le hτ

private lemma monotoneOn_div_nFunctionInv {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    MonotoneOn (fun τ : ℝ ↦ τ / nFunctionInv Φ τ) (Ioi 0) := fun a ha b hb hab ↦ by
  have hua := hΦ.nFunctionInv_pos ha
  have hub := hΦ.nFunctionInv_pos hb
  have hsec := hΦ.le_div_mul_of_le hua.le
    (hΦ.strictMonoOn_nFunctionInv.monotoneOn ha.le hb.le hab) hub
  rw [hΦ.apply_nFunctionInv ha.le, hΦ.apply_nFunctionInv hb.le] at hsec
  have hmul := mul_le_mul_of_nonneg_right hsec hub.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hub.ne', mul_comm (nFunctionInv Φ a)] at hmul
  exact (div_le_div_iff₀ hua hub).2 hmul

private lemma antitoneOn_nFunctionInv_div {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    AntitoneOn (fun τ : ℝ ↦ nFunctionInv Φ τ / τ) (Ioi 0) := fun a ha b hb hab ↦ by
  have hua := hΦ.nFunctionInv_pos ha
  have hub := hΦ.nFunctionInv_pos hb
  have hmono := monotoneOn_div_nFunctionInv hΦ ha hb hab
  dsimp only
  simpa only [inv_div] using (inv_le_inv₀ (div_pos hb hub) (div_pos ha hua)).2 hmono

private lemma tendsto_div_nFunctionInv_zero {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Tendsto (fun τ : ℝ ↦ τ / nFunctionInv Φ τ) (𝓝[>] 0) (𝓝 0) :=
  (hΦ.tendsto_div_nhdsWithin_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [nFunctionInv_zero] using ((hΦ.continuous_nFunctionInv.continuousAt
      (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))))
    (eventually_nhdsWithin_of_forall fun _ hτ ↦ hΦ.nFunctionInv_pos hτ))).congr'
    (eventually_nhdsWithin_of_forall fun τ hτ ↦ by
      dsimp only [Function.comp_apply]; rw [hΦ.apply_nFunctionInv hτ.le])

private lemma tendsto_div_nFunctionInv_atTop {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Tendsto (fun τ : ℝ ↦ τ / nFunctionInv Φ τ) atTop atTop :=
  (hΦ.tendsto_div_atTop.comp hΦ.tendsto_nFunctionInv_atTop).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun τ hτ ↦ by
      dsimp only [Function.comp_apply]; rw [hΦ.apply_nFunctionInv hτ])

/-- Continuity of `fracConjugateIntegrand d s Φ` on `(0, ∞)`. -/
theorem continuousOn_fracConjugateIntegrand {d : ℕ} {s : ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) : ContinuousOn (fracConjugateIntegrand d s Φ) (Ioi 0) :=
  hΦ.continuous_nFunctionInv.continuousOn.mul
    (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx))

/-- Nonnegativity of `fracConjugateIntegrand d s Φ τ` for `τ ≥ 0`. -/
theorem fracConjugateIntegrand_nonneg {d : ℕ} {s : ℝ} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ fracConjugateIntegrand d s Φ τ :=
  mul_nonneg (hΦ.nFunctionInv_nonneg τ) (Real.rpow_nonneg hτ _)

/-- Strict positivity of `fracConjugateIntegrand d s Φ τ` for `τ > 0`. -/
theorem fracConjugateIntegrand_pos {d : ℕ} {s : ℝ} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {τ : ℝ} (hτ : 0 < τ) : 0 < fracConjugateIntegrand d s Φ τ :=
  mul_pos (hΦ.nFunctionInv_pos hτ) (Real.rpow_pos_of_pos hτ _)

private lemma fracConjugateIntegrand_eq_div_mul {d : ℕ} (hd : 0 < d) (s : ℝ) (Φ : ℝ → ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    fracConjugateIntegrand d s Φ τ = (nFunctionInv Φ τ / τ) * τ ^ (-(s / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hexp : -(((d : ℝ) + s) / (d : ℝ)) = -1 + -(s / (d : ℝ)) := by
    field_simp [hd_pos.ne']; ring
  rw [fracConjugateIntegrand_def, hexp, Real.rpow_add hτ, Real.rpow_neg_one, ← mul_assoc,
    ← div_eq_mul_inv]

private lemma antitoneOn_fracConjugateIntegrand {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) : AntitoneOn (fracConjugateIntegrand d s Φ) (Ioi 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  intro a ha b hb hab
  rw [fracConjugateIntegrand_eq_div_mul hd s Φ ha, fracConjugateIntegrand_eq_div_mul hd s Φ hb]
  refine mul_le_mul (antitoneOn_nFunctionInv_div hΦ ha hb hab) ?_
    (Real.rpow_nonneg hb.le _) (div_nonneg (hΦ.nFunctionInv_nonneg a) ha.le)
  rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos ha _)).2
    (Real.rpow_le_rpow ha.le hab (div_pos hs hd_pos).le)

section OfFracDonaldsonTrudinger

variable {d : ℕ} {s : ℝ} {Φ : ℝ → ℝ}
  (hd : 0 < d) (hs : 0 < s) (hΦ : IsNFunction Φ) (hdt : FracDonaldsonTrudinger d s Φ)

include hΦ hdt in
/-- Local `IntervalIntegrable` on any `[a, b] ⊆ [0, ∞)` under `FracDonaldsonTrudinger`. -/
theorem intervalIntegrable_fracConjugateIntegrand {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fracConjugateIntegrand d s Φ) volume a b := by
  have h0 : ∀ u ≥ 0, IntervalIntegrable (fracConjugateIntegrand d s Φ) volume 0 u := fun u hu ↦ by
    rcases le_or_gt u 1 with hu1 | hu1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).2
        (hdt.1.mono_set (Ioc_subset_Ioc_right hu1))
    · have h01 : IntervalIntegrable (fracConjugateIntegrand d s Φ) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hdt.1
      have h1u : IntervalIntegrable (fracConjugateIntegrand d s Φ) volume 1 u :=
        ((continuousOn_fracConjugateIntegrand hΦ).mono fun τ hτ ↦ by
          rw [uIcc_of_le hu1.le] at hτ; exact lt_of_lt_of_le zero_lt_one hτ.1).intervalIntegrable
      exact h01.trans h1u
  exact (h0 a ha).symm.trans (h0 b hb)

include hΦ hdt in
/-- Derivative of `fracSobolevConjugateInv d s Φ` at every `u > 0`. -/
theorem hasDerivAt_fracSobolevConjugateInv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fracSobolevConjugateInv d s Φ) (fracConjugateIntegrand d s Φ u) u :=
  (integral_hasDerivAt_right (intervalIntegrable_fracConjugateIntegrand hΦ hdt le_rfl hu.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (continuousOn_fracConjugateIntegrand hΦ) u hu)
    ((continuousOn_fracConjugateIntegrand hΦ).continuousAt (Ioi_mem_nhds hu))).congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds hu) fun _ hx ↦ fracSobolevConjugateInv_of_nonneg d s Φ hx.le)

include hΦ hdt in
private lemma continuousOn_Ici_fracSobolevConjugateInv :
    ContinuousOn (fracSobolevConjugateInv d s Φ) (Ici 0) := fun u hu ↦ by
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_fracConjugateIntegrand hΦ hdt le_rfl (by linarith [mem_Ici.1 hu]))
    (left_mem_uIcc (a := (0 : ℝ)) (b := u + 1))
  rw [uIcc_of_le (by linarith [mem_Ici.1 hu] : (0 : ℝ) ≤ u + 1)] at hprim
  exact ((hprim.congr fun x hx ↦ fracSobolevConjugateInv_of_nonneg d s Φ hx.1) u
    ⟨mem_Ici.1 hu, by linarith⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds (by linarith)))

include hd hs hΦ hdt in
/-- Concavity of the inverse fractional conjugate `fracSobolevConjugateInv d s Φ` on `[0, ∞)`. -/
theorem concaveOn_fracSobolevConjugateInv :
    ConcaveOn ℝ (Ici 0) (fracSobolevConjugateInv d s Φ) := by
  have hdiff : DifferentiableOn ℝ (fracSobolevConjugateInv d s Φ) (interior (Ici 0)) := by
    rw [interior_Ici]
    intro u hu
    exact (hasDerivAt_fracSobolevConjugateInv hΦ hdt hu).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn (deriv (fracSobolevConjugateInv d s Φ)) (interior (Ici 0)) := by
    rw [interior_Ici]
    intro a ha b hb hab
    rw [(hasDerivAt_fracSobolevConjugateInv hΦ hdt ha).deriv,
      (hasDerivAt_fracSobolevConjugateInv hΦ hdt hb).deriv]
    exact antitoneOn_fracConjugateIntegrand hd hs hΦ ha hb hab
  exact hanti.concaveOn_of_deriv (convex_Ici 0)
    (continuousOn_Ici_fracSobolevConjugateInv hΦ hdt) hdiff

include hΦ hdt in
/-- Global continuity of `fracSobolevConjugateInv d s Φ` on `ℝ`. -/
@[fun_prop]
theorem continuous_fracSobolevConjugateInv : Continuous (fracSobolevConjugateInv d s Φ) :=
  ((continuousOn_Ici_fracSobolevConjugateInv hΦ hdt).comp_continuous
    continuous_abs abs_nonneg).congr (fracSobolevConjugateInv_abs d s Φ)

include hΦ in
/-- Nonnegativity of `fracSobolevConjugateInv d s Φ` on `ℝ`. -/
theorem fracSobolevConjugateInv_nonneg (u : ℝ) : 0 ≤ fracSobolevConjugateInv d s Φ u := by
  rw [fracSobolevConjugateInv_def]
  exact intervalIntegral.integral_nonneg (abs_nonneg u) fun τ hτ ↦
    fracConjugateIntegrand_nonneg hΦ hτ.1

include hΦ hdt in
/-- Strict positivity of `fracSobolevConjugateInv d s Φ u` for `u ≠ 0`. -/
theorem fracSobolevConjugateInv_pos {u : ℝ} (hu : u ≠ 0) :
    0 < fracSobolevConjugateInv d s Φ u := by
  rw [← fracSobolevConjugateInv_abs]
  have habs : 0 < |u| := abs_pos.2 hu
  have hpos_Ioi : StrictMonoOn (fracSobolevConjugateInv d s Φ) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (continuous_fracSobolevConjugateInv hΦ hdt).continuousOn (by
        rw [interior_Ioi]
        intro x hx
        rw [(hasDerivAt_fracSobolevConjugateInv hΦ hdt hx).deriv]
        exact fracConjugateIntegrand_pos hΦ hx)
  exact lt_of_le_of_lt (fracSobolevConjugateInv_nonneg hΦ (|u| / 2))
    (hpos_Ioi (half_pos habs) habs (half_lt_self habs))

include hΦ hdt in
/-- Zero-set characterization `fracSobolevConjugateInv d s Φ u = 0 ↔ u = 0`. -/
theorem fracSobolevConjugateInv_eq_zero_iff (u : ℝ) :
    fracSobolevConjugateInv d s Φ u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by_contra fun hu ↦ (fracSobolevConjugateInv_pos hΦ hdt hu).ne' h,
    fun h ↦ by rw [h, fracSobolevConjugateInv_zero]⟩

include hΦ hdt in
/-- Strict monotonicity of `fracSobolevConjugateInv d s Φ` on `[0, ∞)`. -/
theorem strictMonoOn_fracSobolevConjugateInv :
    StrictMonoOn (fracSobolevConjugateInv d s Φ) (Ici 0) := by
  have hpos : StrictMonoOn (fracSobolevConjugateInv d s Φ) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (continuous_fracSobolevConjugateInv hΦ hdt).continuousOn (by
        rw [interior_Ioi]
        intro x hx
        rw [(hasDerivAt_fracSobolevConjugateInv hΦ hdt hx).deriv]
        exact fracConjugateIntegrand_pos hΦ hx)
  intro a ha b _ hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [fracSobolevConjugateInv_zero]
    exact fracSobolevConjugateInv_pos hΦ hdt hab.ne'
  · exact hpos ha_pos (lt_trans ha_pos hab) hab

include hΦ hdt in
/-- Coercivity: `fracSobolevConjugateInv d s Φ u → +∞` as `u → +∞`. -/
theorem tendsto_fracSobolevConjugateInv_atTop :
    Tendsto (fracSobolevConjugateInv d s Φ) atTop atTop := by
  refine Filter.tendsto_atTop.2 fun M ↦ ?_
  have hdiv : (⨆ n : ℕ, ∫⁻ τ in Ioc (1 : ℝ) ((n : ℝ) + 1),
      ENNReal.ofReal (fracConjugateIntegrand d s Φ τ)) = ∞ := by
    let g : ℕ → ℝ → ℝ≥0∞ := fun n ↦
      (Ioc (1 : ℝ) ((n : ℝ) + 1)).indicator fun τ ↦
        ENNReal.ofReal (fracConjugateIntegrand d s Φ τ)
    have hg_meas : ∀ n, Measurable (g n) := fun n ↦
      (ENNReal.measurable_ofReal.comp ((hΦ.continuous_nFunctionInv.measurable.mul
        (measurable_id.pow_const _)))).indicator measurableSet_Ioc
    have hg_mono : Monotone g := fun a b hab ↦
      indicator_le_indicator_of_subset
        (Ioc_subset_Ioc_right (by linarith [show (a : ℝ) ≤ b by exact_mod_cast hab]))
        fun _ ↦ bot_le
    have hsup : ∀ τ : ℝ, (⨆ n : ℕ, g n τ) =
        (Ioi (1 : ℝ)).indicator
          (fun τ ↦ ENNReal.ofReal (fracConjugateIntegrand d s Φ τ)) τ := fun τ ↦ by
      by_cases hτ : 1 < τ
      · obtain ⟨n, hn⟩ := exists_nat_gt τ
        have hmem : ∀ m ≥ n, τ ∈ Ioc (1 : ℝ) ((m : ℝ) + 1) := fun m hm ↦ ⟨hτ, by
          have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm
          linarith⟩
        have hconst : ⨆ m : ℕ, g m τ = ENNReal.ofReal (fracConjugateIntegrand d s Φ τ) :=
          le_antisymm (iSup_le fun m ↦ indicator_le_self _ _ _)
            (le_iSup_of_le n (by simp [g, hmem n le_rfl]))
        simpa [hτ] using hconst
      · simp [g, show ∀ m : ℕ, τ ∉ Ioc (1 : ℝ) ((m : ℝ) + 1) from fun m h ↦ hτ h.1, hτ]
    have hli : (⨆ n : ℕ, ∫⁻ τ in Ioc (1 : ℝ) ((n : ℝ) + 1),
          ENNReal.ofReal (fracConjugateIntegrand d s Φ τ)) =
        ∫⁻ τ in Ioi (1 : ℝ), ENNReal.ofReal (fracConjugateIntegrand d s Φ τ) := by
      have h1 := lintegral_iSup (μ := volume) hg_meas hg_mono
      simp_rw [hsup] at h1
      simp_rw [g, lintegral_indicator measurableSet_Ioc] at h1
      rw [lintegral_indicator measurableSet_Ioi] at h1
      exact h1.symm
    rw [hli, Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact hdt.2
  have hgt : ENNReal.ofReal M < ⨆ n : ℕ, ∫⁻ τ in Ioc (1 : ℝ) ((n : ℝ) + 1),
      ENNReal.ofReal (fracConjugateIntegrand d s Φ τ) := hdiv ▸ ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hgt
  refine eventually_atTop.2 ⟨(n : ℝ) + 1, fun u hu ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hi_n : IntegrableOn (fracConjugateIntegrand d s Φ) (Ioc 0 ((n : ℝ) + 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one.trans hn1)).1
      (intervalIntegrable_fracConjugateIntegrand hΦ hdt le_rfl (zero_le_one.trans hn1))
  have hle_lint : ENNReal.ofReal M < ∫⁻ τ in Ioc (0 : ℝ) ((n : ℝ) + 1),
      ENNReal.ofReal (fracConjugateIntegrand d s Φ τ) :=
    hn.trans_le (lintegral_mono_set (Ioc_subset_Ioc_left zero_le_one))
  rw [← ofReal_integral_eq_lintegral_ofReal hi_n (ae_restrict_of_forall_mem measurableSet_Ioc
    fun τ hτ ↦ fracConjugateIntegrand_nonneg hΦ hτ.1.le)] at hle_lint
  have hM_lt : M < ∫ τ in (0 : ℝ)..((n : ℝ) + 1), fracConjugateIntegrand d s Φ τ := by
    rw [intervalIntegral.integral_of_le (zero_le_one.trans hn1)]
    by_contra hge
    push Not at hge
    exact (ENNReal.ofReal_le_ofReal hge).not_gt hle_lint
  rw [← fracSobolevConjugateInv_of_nonneg d s Φ (zero_le_one.trans hn1)] at hM_lt
  exact hM_lt.le.trans ((strictMonoOn_fracSobolevConjugateInv hΦ hdt).monotoneOn
    (zero_le_one.trans hn1) (zero_le_one.trans (hn1.trans hu)) hu)

include hΦ hdt in
/-- Surjectivity of `fracSobolevConjugateInv d s Φ` from `[0, ∞)` onto `[0, ∞)`. -/
theorem surjOn_fracSobolevConjugateInv_Ici :
    SurjOn (fracSobolevConjugateInv d s Φ) (Ici 0) (Ici 0) := by
  have h := intermediate_value_Ici (a := (0 : ℝ))
    (continuous_fracSobolevConjugateInv hΦ hdt).continuousOn
    (tendsto_fracSobolevConjugateInv_atTop hΦ hdt)
  rwa [fracSobolevConjugateInv_zero] at h

include hΦ hdt in
private lemma bddAbove_fracSobolevConjugate_sublevel (t : ℝ) :
    BddAbove {u : ℝ | 0 ≤ u ∧ fracSobolevConjugateInv d s Φ u ≤ |t|} := by
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (Filter.tendsto_atTop.1 (tendsto_fracSobolevConjugateInv_atTop hΦ hdt) (|t| + 1))
  refine ⟨max M 0, fun u hu ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  linarith [hM u ((le_max_left M 0).trans hgt.le), hu.2]

include hΦ hdt in
/-- Nonnegativity of `fracSobolevConjugate d s Φ` on `ℝ`. -/
theorem fracSobolevConjugate_nonneg (t : ℝ) : 0 ≤ fracSobolevConjugate d s Φ t := by
  rw [fracSobolevConjugate_def]
  split_ifs with ht
  · exact le_rfl
  · exact le_csSup (bddAbove_fracSobolevConjugate_sublevel hΦ hdt t)
      ⟨le_rfl, by rw [fracSobolevConjugateInv_zero]; exact abs_nonneg t⟩

include hΦ hdt in
/-- Right-inverse identity: `(Φ^*)⁻¹ (Φ^*(t)) = |t|`. -/
theorem fracSobolevConjugateInv_fracSobolevConjugate (t : ℝ) :
    fracSobolevConjugateInv d s Φ (fracSobolevConjugate d s Φ t) = |t| := by
  by_cases ht : t = 0
  · simp [ht]
  obtain ⟨u₀, hu₀, heq⟩ := surjOn_fracSobolevConjugateInv_Ici hΦ hdt (abs_nonneg t)
  suffices fracSobolevConjugate d s Φ t = u₀ by rw [this, heq]
  rw [fracSobolevConjugate_def, ite_eq_right_iff.2 fun h ↦ absurd h ht]
  refine le_antisymm (csSup_le ⟨u₀, hu₀, heq.le⟩ fun u hu ↦ ?_)
    (le_csSup (bddAbove_fracSobolevConjugate_sublevel hΦ hdt t) ⟨hu₀, heq.le⟩)
  by_contra hgt
  push Not at hgt
  linarith [strictMonoOn_fracSobolevConjugateInv hΦ hdt hu₀ hu.1 hgt, hu.2]

include hΦ hdt in
/-- Left-inverse identity: `Φ^* ((Φ^*)⁻¹(u)) = |u|`. -/
theorem fracSobolevConjugate_fracSobolevConjugateInv (u : ℝ) :
    fracSobolevConjugate d s Φ (fracSobolevConjugateInv d s Φ u) = |u| :=
  (strictMonoOn_fracSobolevConjugateInv hΦ hdt).injOn
    (fracSobolevConjugate_nonneg hΦ hdt _) (abs_nonneg u) (by
      rw [fracSobolevConjugateInv_fracSobolevConjugate hΦ hdt,
        abs_of_nonneg (fracSobolevConjugateInv_nonneg hΦ u),
        fracSobolevConjugateInv_abs])

include hΦ hdt in
/-- Strict monotonicity of `fracSobolevConjugate d s Φ` on `[0, ∞)`. -/
theorem strictMonoOn_fracSobolevConjugate :
    StrictMonoOn (fracSobolevConjugate d s Φ) (Ici 0) := fun a ha b hb hab ↦ by
  by_contra hge
  push Not at hge
  have h := (strictMonoOn_fracSobolevConjugateInv hΦ hdt).monotoneOn
    (fracSobolevConjugate_nonneg hΦ hdt b) (fracSobolevConjugate_nonneg hΦ hdt a) hge
  rw [fracSobolevConjugateInv_fracSobolevConjugate hΦ hdt,
    fracSobolevConjugateInv_fracSobolevConjugate hΦ hdt, abs_of_nonneg ha,
    abs_of_nonneg hb] at h
  linarith

include hΦ hdt in
/-- Strict positivity of `fracSobolevConjugate d s Φ t` for `t ≠ 0`. -/
theorem fracSobolevConjugate_pos {t : ℝ} (ht : t ≠ 0) :
    0 < fracSobolevConjugate d s Φ t := by
  rw [← fracSobolevConjugate_abs, ← fracSobolevConjugate_zero d s Φ]
  exact strictMonoOn_fracSobolevConjugate hΦ hdt le_rfl (abs_nonneg t) (abs_pos.2 ht)

include hΦ hdt in
/-- Zero-set characterization `fracSobolevConjugate d s Φ t = 0 ↔ t = 0`. -/
theorem fracSobolevConjugate_eq_zero_iff (t : ℝ) :
    fracSobolevConjugate d s Φ t = 0 ↔ t = 0 :=
  ⟨fun h ↦ by_contra fun ht ↦ (fracSobolevConjugate_pos hΦ hdt ht).ne' h,
    fun h ↦ by rw [h, fracSobolevConjugate_zero]⟩

include hΦ hdt in
/-- Sublevel characterization `fracSobolevConjugate d s Φ t ≤ u ↔ 0 ≤ u ∧ |t| ≤ ψ u`. -/
theorem fracSobolevConjugate_le_iff {t u : ℝ} :
    fracSobolevConjugate d s Φ t ≤ u ↔
      0 ≤ u ∧ |t| ≤ fracSobolevConjugateInv d s Φ u := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, htu⟩ ↦ ?_⟩
  · have hu : 0 ≤ u := (fracSobolevConjugate_nonneg hΦ hdt t).trans h
    refine ⟨hu, ?_⟩
    have hmon := (strictMonoOn_fracSobolevConjugateInv hΦ hdt).monotoneOn
      (fracSobolevConjugate_nonneg hΦ hdt t) hu h
    rwa [fracSobolevConjugateInv_fracSobolevConjugate hΦ hdt] at hmon
  · have hmon := (strictMonoOn_fracSobolevConjugate hΦ hdt).monotoneOn (abs_nonneg t)
      (fracSobolevConjugateInv_nonneg hΦ u) htu
    rw [fracSobolevConjugate_abs, fracSobolevConjugate_fracSobolevConjugateInv hΦ hdt,
      abs_of_nonneg hu] at hmon
    exact hmon

include hΦ hdt in
/-- Global continuity of `fracSobolevConjugate d s Φ` on `ℝ`. -/
@[fun_prop]
theorem continuous_fracSobolevConjugate : Continuous (fracSobolevConjugate d s Φ) := by
  let g : ℝ → ℝ := fun t ↦ if t < 0 then t else fracSobolevConjugate d s Φ t
  have hg_mono : Monotone g := fun a b hab ↦ by
    dsimp only [g]
    split_ifs with ha hb hb
    · exact hab
    · exact ha.le.trans (fracSobolevConjugate_nonneg hΦ hdt b)
    · linarith
    · exact (strictMonoOn_fracSobolevConjugate hΦ hdt).monotoneOn
        (not_lt.1 ha) (not_lt.1 hb) hab
  have hg_surj : Function.Surjective g := fun y ↦
    (lt_or_ge y 0).elim (fun hy ↦ ⟨y, by simp [g, hy]⟩) fun hy ↦
      ⟨fracSobolevConjugateInv d s Φ y, by
        simp [g, not_lt.2 (fracSobolevConjugateInv_nonneg hΦ y),
          fracSobolevConjugate_fracSobolevConjugateInv hΦ hdt, abs_of_nonneg hy]⟩
  exact ((hg_mono.continuous_of_surjective hg_surj).comp continuous_abs).congr fun t ↦ by
    simp [g, not_lt.2 (abs_nonneg t)]

include hΦ hdt in
/-- Coercivity `fracSobolevConjugate d s Φ t → +∞` as `t → +∞`. -/
theorem tendsto_fracSobolevConjugate_atTop :
    Tendsto (fracSobolevConjugate d s Φ) atTop atTop :=
  Filter.tendsto_atTop.2 fun M ↦ eventually_atTop.2
    ⟨fracSobolevConjugateInv d s Φ (max M 0), fun t ht ↦ by
      have hnn := fracSobolevConjugateInv_nonneg (d := d) (s := s) hΦ (max M 0)
      have hle := (strictMonoOn_fracSobolevConjugate hΦ hdt).monotoneOn
        hnn (le_trans hnn ht) ht
      rw [fracSobolevConjugate_fracSobolevConjugateInv hΦ hdt,
        abs_of_nonneg (le_max_right M 0)] at hle
      linarith [le_max_left M 0]⟩

include hd hs hΦ hdt in
/-- Global convexity of `fracSobolevConjugate d s Φ` via epigraph concavity of the inverse. -/
theorem convexOn_fracSobolevConjugate :
    ConvexOn ℝ univ (fracSobolevConjugate d s Φ) := by
  refine convexOn_of_convex_epigraph ?_
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, mem_univ, true_and, fracSobolevConjugate_le_iff hΦ hdt] at hp hq ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1), ?_⟩
  have hconv := concaveOn_fracSobolevConjugateInv hd hs hΦ hdt
  have h1 : |a * p.1 + b * q.1| ≤ a * |p.1| + b * |q.1| := by
    calc |a * p.1 + b * q.1| ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
      _ = a * |p.1| + b * |q.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : a * |p.1| + b * |q.1| ≤
      a * fracSobolevConjugateInv d s Φ p.2 + b * fracSobolevConjugateInv d s Φ q.2 := by
    gcongr
    · exact hp.2
    · exact hq.2
  exact (h1.trans h2).trans (hconv.2 hp.1 hq.1 ha hb hab)

include hd hs hΦ hdt in
/-- **The fractional Musielak--Sobolev conjugate `fracSobolevConjugate d s Φ` is a real
$N$-function** whenever `Φ` is an $N$-function satisfying `FracDonaldsonTrudinger d s Φ`. -/
theorem IsNFunction.fracSobolevConjugate : IsNFunction (fracSobolevConjugate d s Φ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hcont_inv := continuous_fracSobolevConjugateInv hΦ hdt
  have hcont_conj := continuous_fracSobolevConjugate hΦ hdt
  have hψ_div_top : Tendsto (fun u : ℝ ↦ fracSobolevConjugateInv d s Φ u / u) (𝓝[>] 0) atTop := by
    have hinv_top : Tendsto (fun u : ℝ ↦ nFunctionInv Φ u / u) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun u : ℝ ↦ (u / nFunctionInv Φ u)⁻¹) (𝓝[>] 0) atTop :=
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_div_nFunctionInv_zero hΦ)
          (eventually_nhdsWithin_of_forall fun u hu ↦
            div_pos hu (hΦ.nFunctionInv_pos hu))).inv_tendsto_nhdsGT_zero
      refine h1.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
      simp
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hinv_top
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fracSobolevConjugateInv d s Φ)
      (fracConjugateIntegrand d s Φ) hu.1 hcont_inv.continuousOn
      fun x hx ↦ hasDerivAt_fracSobolevConjugateInv hΦ hdt hx.1
    rw [fracSobolevConjugateInv_zero, sub_zero, sub_zero] at hslope
    have hanti := antitoneOn_fracConjugateIntegrand hd hs hΦ hc.1 hu.1 hc.2.le
    have hrpow : 1 ≤ u ^ (-(s / (d : ℝ))) := by
      rw [Real.rpow_neg hu.1.le, one_le_inv₀ (Real.rpow_pos_of_pos hu.1 _)]
      exact Real.rpow_le_one hu.1.le hu.2.le (div_pos hs hd_pos).le
    have hcomp := (le_mul_of_one_le_right (div_nonneg (hΦ.nFunctionInv_nonneg u) hu.1.le)
      hrpow).trans_eq (fracConjugateIntegrand_eq_div_mul hd s Φ hu.1).symm
    exact hcomp.trans (hanti.trans_eq hslope)
  have hψ_div_zero : Tendsto (fun u : ℝ ↦ fracSobolevConjugateInv d s Φ u / u) atTop (𝓝 0) := by
    have hftend : Tendsto (fracConjugateIntegrand d s Φ) atTop (𝓝 0) := by
      have hinv0 : Tendsto (fun τ : ℝ ↦ nFunctionInv Φ τ / τ) atTop (𝓝 0) := by
        have h1 := (tendsto_div_nFunctionInv_atTop hΦ).inv_tendsto_atTop
        exact h1.congr fun τ ↦ by simp
      refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦
        fracConjugateIntegrand_nonneg hΦ hτ.le) ?_ hinv0
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
      have hτpos : 0 < τ := zero_lt_one.trans_le hτ
      rw [fracConjugateIntegrand_eq_div_mul hd s Φ hτpos]
      exact mul_le_of_le_one_right (div_nonneg (hΦ.nFunctionInv_nonneg τ) hτpos.le)
        (Real.rpow_le_one_of_one_le_of_nonpos hτ (neg_nonpos.2 (div_pos hs hd_pos).le))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.1 hftend) (ε / 2) (half_pos hε)
    let R : ℝ := max R₀ 1
    have hR1 : 1 ≤ R := le_max_right _ _
    have hRpos : 0 < R := zero_lt_one.trans_le hR1
    let C : ℝ := fracSobolevConjugateInv d s Φ R
    refine ⟨max R (2 * (C + 1) / ε), fun u hu ↦ ?_⟩
    have hRu : R ≤ u := (le_max_left _ _).trans hu
    have hu_pos : 0 < u := lt_of_lt_of_le hRpos hRu
    have hCbd : C / u < ε / 2 := by
      have hCu : 2 * (C + 1) ≤ u * ε := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hu)
      rw [div_lt_iff₀ hu_pos]
      linarith
    have hsplit : fracSobolevConjugateInv d s Φ u =
        C + ∫ τ in R..u, fracConjugateIntegrand d s Φ τ := by
      rw [fracSobolevConjugateInv_of_nonneg d s Φ hu_pos.le]
      dsimp only [C]
      rw [fracSobolevConjugateInv_of_nonneg d s Φ hRpos.le]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_fracConjugateIntegrand hΦ hdt le_rfl hRpos.le)
        (intervalIntegrable_fracConjugateIntegrand hΦ hdt hRpos.le hu_pos.le)).symm
    have hint_bd : ∫ τ in R..u, fracConjugateIntegrand d s Φ τ ≤ (u - R) * (ε / 2) :=
      calc ∫ τ in R..u, fracConjugateIntegrand d s Φ τ
          ≤ ∫ _ in R..u, ε / 2 := intervalIntegral.integral_mono_on hRu
            (intervalIntegrable_fracConjugateIntegrand hΦ hdt hRpos.le hu_pos.le)
            intervalIntegrable_const fun τ hτ ↦ by
              have hdist := hR₀ τ ((le_max_left R₀ 1).trans hτ.1)
              rw [Real.dist_eq, sub_zero, abs_of_nonneg
                (fracConjugateIntegrand_nonneg hΦ (hRpos.le.trans hτ.1))] at hdist
              exact hdist.le
        _ = (u - R) * (ε / 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have hψ_bd : fracSobolevConjugateInv d s Φ u / u ≤ C / u + ε / 2 := by
      rw [hsplit, add_div]
      refine add_le_add le_rfl ((div_le_iff₀ hu_pos).2 ?_)
      nlinarith [half_pos hε]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (fracSobolevConjugateInv_nonneg hΦ u) hu_pos.le)]
    linarith
  refine isNFunction_iff.2 ⟨fracSobolevConjugate_neg d s Φ,
    convexOn_fracSobolevConjugate hd hs hΦ hdt, fracSobolevConjugate_eq_zero_iff hΦ hdt, ?_, ?_⟩
  · have h_abs : Tendsto (fun t : ℝ ↦ _root_.MeasureTheory.fracSobolevConjugate d s Φ t / |t|)
        (𝓝[≠] 0) (𝓝 0) := by
      have hφ_nhds : Tendsto (_root_.MeasureTheory.fracSobolevConjugate d s Φ) (𝓝[≠] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [fracSobolevConjugate_zero] using
            (hcont_conj.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ ht ↦ fracSobolevConjugate_pos hΦ hdt ht)
      have hinv := (hψ_div_top.comp hφ_nhds).inv_tendsto_atTop
      refine hinv.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
      simp [fracSobolevConjugateInv_fracSobolevConjugate hΦ hdt]
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      (h_abs.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht))
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (fracSobolevConjugate_nonneg hΦ hdt t)]
  · have hφ_top : Tendsto (_root_.MeasureTheory.fracSobolevConjugate d s Φ) atTop atTop :=
      tendsto_fracSobolevConjugate_atTop hΦ hdt
    have hcomp : Tendsto (fun t : ℝ ↦
        fracSobolevConjugateInv d s Φ (_root_.MeasureTheory.fracSobolevConjugate d s Φ t) /
          _root_.MeasureTheory.fracSobolevConjugate d s Φ t) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hψ_div_zero.comp hφ_top)
        ((hφ_top.eventually (eventually_gt_atTop (0 : ℝ))).mono fun t ht ↦
          div_pos (fracSobolevConjugateInv_pos hΦ hdt ht.ne') ht)
    refine (hcomp.inv_tendsto_nhdsGT_zero).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    simp [fracSobolevConjugateInv_fracSobolevConjugate hΦ hdt, abs_of_pos ht]

end OfFracDonaldsonTrudinger

section Measurability

private lemma measurable_intervalIntegral_of_continuousOn_Ioi {X : Type*} [MeasurableSpace X]
    {f : X → ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hmeas : ∀ τ ∈ Ioi (0 : ℝ), Measurable fun x ↦ f x τ)
    (hcont : ∀ x, ContinuousOn (f x) (Ioi 0)) :
    Measurable fun x ↦ ∫ τ in a..b, f x τ := by
  let u : Ioi (0 : ℝ) → X → ℝ := fun τ x ↦ f x τ.val
  have hu_meas : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x ↦ continuousOn_iff_continuous_domRestrict.1 (hcont x))
      (fun τ ↦ hmeas τ.val τ.property)
  let κ : ℝ → Ioi (0 : ℝ) := fun τ ↦
    ⟨if 0 < τ then τ else 1, by split_ifs with hτ <;> [exact hτ; exact zero_lt_one]⟩
  have hκ : Measurable κ :=
    (measurable_id.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const).subtype_mk
  let F : X × ℝ → ℝ := fun p ↦ if 0 < p.2 then f p.1 p.2 else 0
  have hF_eq : F = fun p ↦ if 0 < p.2 then Function.uncurry u (κ p.2, p.1) else 0 := by
    ext ⟨x, τ⟩; dsimp [F, u, κ]; split_ifs with hτ <;> rfl
  have hF_meas : Measurable F := by
    rw [hF_eq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (hu_meas.comp ((hκ.comp measurable_snd).prodMk measurable_fst)) measurable_const
  have hint_eq : ∀ x, ∫ τ in a..b, f x τ = ∫ τ in Ioc a b, F (x, τ) := fun x ↦ by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
      simp [F, ha.trans hτ.1]
  simp_rw [hint_eq]
  exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))
    hF_meas.stronglyMeasurable).measurable

/-- Measurability of `x ↦ nFunctionInv (Φ x) τ` for a generalized $N$-function `Φ`. -/
theorem IsGenNFunction.measurable_nFunctionInv_eval {X : Type*} [MeasurableSpace X]
    {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) (τ : ℝ) :
    Measurable fun x ↦ nFunctionInv (Φ x) τ := by
  refine measurable_of_Ici fun r ↦ ?_
  by_cases hr : r ≤ 0
  · convert MeasurableSet.univ
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ hr.trans ((hΦ.isNFunction x).nFunctionInv_nonneg τ)⟩
  · push Not at hr
    by_cases hτ : τ ≤ 0
    · convert MeasurableSet.empty
      ext x
      simp only [mem_preimage, mem_Ici, nFunctionInv_of_nonpos _ hτ, mem_empty_iff_false,
        iff_false, not_le]
      exact hr
    · push Not at hτ
      have heq : (fun x ↦ nFunctionInv (Φ x) τ) ⁻¹' Ici r = {x | Φ x r ≤ τ} := by
        ext x
        simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
        have hx := hΦ.isNFunction x
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have h1 := hx.strictMonoOn_Ici.monotoneOn hr.le (hx.nFunctionInv_nonneg τ) h
          rwa [hx.apply_nFunctionInv hτ.le] at h1
        · have h1 := hx.strictMonoOn_nFunctionInv.monotoneOn (hx.nonneg r) hτ.le h
          rwa [hx.nFunctionInv_apply, abs_of_pos hr] at h1
      rw [heq]
      exact measurableSet_le (hΦ.measurable_eval r) measurable_const

/-- Measurability of `x ↦ fracSobolevConjugateInv d s (Φ x) u` under `FracDonaldsonTrudinger`.
-/
theorem IsGenNFunction.measurable_fracSobolevConjugateInv_eval {X : Type*} [MeasurableSpace X]
    {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) {d : ℕ} {s : ℝ}
    (hdt : ∀ x : X, FracDonaldsonTrudinger d s (Φ x)) (u : ℝ) :
    Measurable fun x ↦ fracSobolevConjugateInv d s (Φ x) u := by
  simp_rw [fracSobolevConjugateInv_def]
  set v : ℝ := |u|
  have hv0 : 0 ≤ v := abs_nonneg u
  rcases eq_or_lt_of_le hv0 with hv_eq | hv_pos
  · simp [← hv_eq, measurable_const]
  let a : ℕ → ℝ := fun n ↦ v / ((n : ℝ) + 1)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos hv_pos (by positivity)
  have ha_le : ∀ n : ℕ, a n ≤ v := fun n ↦
    div_le_self hv_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let F : ℕ → X → ℝ := fun n x ↦
    ∫ τ in a n..v, fracConjugateIntegrand d s (Φ x) τ
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦
    measurable_intervalIntegral_of_continuousOn_Ioi (ha_pos n) (ha_le n)
      (fun τ hτ ↦ (hΦ.measurable_nFunctionInv_eval τ).mul measurable_const)
      (fun x ↦ continuousOn_fracConjugateIntegrand (hΦ.isNFunction x))
  have ha_tend : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.2 fun x ↦ ?_)
  have hi_ioc : IntegrableOn (fracConjugateIntegrand d s (Φ x)) (Ioc 0 v) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hv_pos.le).1
      (intervalIntegrable_fracConjugateIntegrand (hΦ.isNFunction x) (hdt x) le_rfl hv_pos.le)
  have hF_eq : ∀ n : ℕ, F n x = ∫ τ in Ioc (0 : ℝ) v,
      (Ioc (a n) v).indicator (fracConjugateIntegrand d s (Φ x)) τ := fun n ↦ by
    dsimp only [F]
    conv_lhs =>
      rw [intervalIntegral.integral_of_le (ha_le n),
        ← inter_eq_self_of_subset_right (Ioc_subset_Ioc_left (ha_pos n).le),
        ← setIntegral_indicator measurableSet_Ioc]
  have hint_eq : ∫ τ in (0 : ℝ)..v, fracConjugateIntegrand d s (Φ x) τ =
      ∫ τ in Ioc (0 : ℝ) v, fracConjugateIntegrand d s (Φ x) τ :=
    intervalIntegral.integral_of_le hv_pos.le
  simp_rw [hF_eq, hint_eq]
  refine tendsto_integral_of_dominated_convergence
    (fun τ ↦ ‖fracConjugateIntegrand d s (Φ x) τ‖)
    (fun n ↦ (hi_ioc.1.indicator measurableSet_Ioc)) hi_ioc.norm ?_ ?_
  · refine fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ ↦ ?_
    exact norm_indicator_le_norm_self _ _
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
    have hev : ∀ᶠ n in atTop,
        (Ioc (a n) v).indicator (fracConjugateIntegrand d s (Φ x)) τ =
          fracConjugateIntegrand d s (Φ x) τ := by
      filter_upwards [ha_tend.eventually (Iio_mem_nhds hτ.1)] with n hn
      exact indicator_of_mem (Set.mem_Ioc.2 ⟨hn, hτ.2⟩) _
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Stability of `IsGenNFunction` under fractional Sobolev conjugation `fracSobolevConjugate`. -/
theorem IsGenNFunction.fracSobolevConjugate {X : Type*} [MeasurableSpace X]
    {Φ : X → ℝ → ℝ} {d : ℕ} {s : ℝ} (hd : 0 < d) (hs : 0 < s) (hΦ : IsGenNFunction Φ)
    (hdt : ∀ x : X, FracDonaldsonTrudinger d s (Φ x)) :
    IsGenNFunction fun x ↦ _root_.MeasureTheory.fracSobolevConjugate d s (Φ x) := by
  refine isGenNFunction_iff.2 ⟨fun t ↦ measurable_of_Iic fun u ↦ ?_,
    fun x ↦ (hΦ.isNFunction x).fracSobolevConjugate hd hs (hdt x)⟩
  rcases lt_or_ge u 0 with hu | hu
  · convert MeasurableSet.empty
    ext x
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact hu.trans_le (fracSobolevConjugate_nonneg (hΦ.isNFunction x) (hdt x) t)
  · have heq : (fun x ↦ _root_.MeasureTheory.fracSobolevConjugate d s (Φ x) t) ⁻¹' Iic u =
        {x | |t| ≤ fracSobolevConjugateInv d s (Φ x) u} := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq,
        fracSobolevConjugate_le_iff (hΦ.isNFunction x) (hdt x)]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩
    rw [heq]
    exact measurableSet_le measurable_const (hΦ.measurable_fracSobolevConjugateInv_eval hdt u)

end Measurability

end FractionalConjugateCore

end MeasureTheory


