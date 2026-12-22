module

public import PaperLib.Analysis.DifferenceEquation.BirkhoffAdams

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Birkhoff–Adams Double-Root Frobenius Realizations and Minimal Solutions

Analytic realization and Casoratian/minimality theory for homogeneous second-order complex linear
difference equations $x(n + 2) + A(n)\,x(n + 1) + B(n)\,x(n) = 0$ whose coefficient sequences
admit all-orders Poincaré expansions $A(n) \sim \sum_{k=0}^\infty a_k n^{-k}$ and
$B(n) \sim \sum_{k=0}^\infty b_k n^{-k}$ in the regular-singular Frobenius double-root case
$a_0 = -2 r$, $b_0 = r^2$ ($r \neq 0$), and $a_1 r + b_1 = 0$:

1. **Indicial polynomial factorizations**: algebraic factorization of the indicial quadratic
   `baIndicial a b r β` for distinct roots (`baIndicial_eq_mul_of_roots`) and characterization of
   repeated indicial roots (`baIndicial_eq_sq_iff`).
2. **Nonresonant Frobenius regime**: tail and global asymptotic bases
   (`exists_birkhoff_adams_frob_nonres`, `exists_birkhoff_adams_frob_nonres_global`) when the
   indicial roots $\alpha_1 \neq \alpha_2$ do not differ by a nonzero integer, together with
   minimality of $x_1$ when $\mathrm{Re}(\alpha_1) < \mathrm{Re}(\alpha_2)$.
3. **Resonant integer-difference logarithmic Frobenius regime**: tail and global asymptotic bases
   (`exists_birkhoff_adams_frob_log_res`, `exists_birkhoff_adams_frob_log_res_global`) when
   $\alpha_+ - \alpha_- = k \ge 1$, realizing the logarithmic coupling term
   `baFrobLogConst a b r αp αm k * xMinus n * Complex.log n` and unconditional minimality of
   `xMinus`.
4. **Equal indicial-root logarithmic Frobenius regime**: tail and global asymptotic bases
   (`exists_birkhoff_adams_frob_equal`, `exists_birkhoff_adams_frob_equal_global`) when
   $\mathrm{baIndicial}(\beta) = r^2 (\beta - \alpha)^2$, realizing the pure logarithmic second
   solution $x_+(n) \sim x_-(n) \log n$ and unconditional minimality of `xMinus`.
5. **Active rational-coefficient witnesses**: explicit rational-coefficient difference equations
   instantiating the equal-root, nonresonant fractional-exponent, and resonant integer-difference
   Frobenius regimes with global minimal solutions (`exists_frob_equal_harmonic_witness`,
   `exists_frob_nonres_half_witness`, `exists_frob_log_res_witness`).

## Main declarations

* `DifferenceEquation.baIndicial_eq_mul_of_roots`, `DifferenceEquation.baIndicial_eq_sq_iff`
* `DifferenceEquation.exists_birkhoff_adams_frob_nonres`,
  `DifferenceEquation.exists_birkhoff_adams_frob_nonres_global`
* `DifferenceEquation.exists_birkhoff_adams_frob_log_res`,
  `DifferenceEquation.exists_birkhoff_adams_frob_log_res_global`
* `DifferenceEquation.exists_birkhoff_adams_frob_equal`,
  `DifferenceEquation.exists_birkhoff_adams_frob_equal_global`
* `DifferenceEquation.exists_frob_equal_harmonic_witness`,
  `DifferenceEquation.exists_frob_nonres_half_witness`,
  `DifferenceEquation.exists_frob_log_res_witness`

## References

* Davide Batic, Marek Nowakowski, *The mathematical foundations of the asymptotic iteration
  method*, arXiv:2303.03262 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Asymptotics
open scoped Topology BigOperators

namespace DifferenceEquation

/-! ### 1. Indicial Factorizations and Shared Frobenius Analytic Helpers -/

section Helpers

/-- If $\alpha_1 \neq \alpha_2$ are roots of the indicial quadratic `baIndicial a b r`, then
`baIndicial a b r β = r ^ 2 * (β - α₁) * (β - α₂)` for every $\beta \in \mathbb{C}$. -/
theorem baIndicial_eq_mul_of_roots {a b : ℕ → ℂ} {r α₁ α₂ : ℂ}
    (h₁ : baIndicial a b r α₁ = 0) (h₂ : baIndicial a b r α₂ = 0)
    (hne : α₁ ≠ α₂) (β : ℂ) :
    baIndicial a b r β = r ^ 2 * (β - α₁) * (β - α₂) := by
  have hlin : (baIndicial a b r β - r ^ 2 * (β - α₁) * (β - α₂)) * (α₁ - α₂) =
      baIndicial a b r α₁ * (β - α₂) - baIndicial a b r α₂ * (β - α₁) := by
    simp only [baIndicial_def]; ring
  rw [h₁, h₂, zero_mul, zero_mul, sub_zero] at hlin
  exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr hne))

/-- The indicial quadratic `baIndicial a b r` factors as $r^2 (\beta - \alpha)^2$ identically in
$\beta$ if and only if $\alpha$ is a root and $(2\alpha - 1) r^2 + a_1 r = 0$. -/
theorem baIndicial_eq_sq_iff {a b : ℕ → ℂ} {r α : ℂ} :
    (∀ β : ℂ, baIndicial a b r β = r ^ 2 * (β - α) ^ 2) ↔
      (baIndicial a b r α = 0 ∧ (2 * α - 1) * r ^ 2 + a 1 * r = 0) := by
  have hdecomp : ∀ β : ℂ, baIndicial a b r β - r ^ 2 * (β - α) ^ 2 =
      baIndicial a b r α + ((2 * α - 1) * r ^ 2 + a 1 * r) * (β - α) := fun β ↦ by
    simp only [baIndicial_def]; ring
  constructor
  · intro h
    have hα : baIndicial a b r α = 0 := by simpa using h α
    have hα1 := sub_eq_zero.mpr (h (α + 1))
    rw [hdecomp (α + 1), hα, zero_add, add_sub_cancel_left, mul_one] at hα1
    exact ⟨hα, hα1⟩
  · rintro ⟨hα, hd⟩ β
    exact sub_eq_zero.mp (by rw [hdecomp β, hα, hd, zero_mul, add_zero])

private lemma nat_pos_real {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (n : ℝ) := by
  exact_mod_cast Nat.succ_le_iff.mp hn

private lemma nat_ne_zero_complex {n : ℕ} (hn : 1 ≤ n) : (n : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'

private lemma nat_succ_ne_zero_complex (m : ℕ) : ((m + 1 : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)

private lemma cpow_nat_ne_zero {n : ℕ} (hn : 1 ≤ n) (α : ℂ) : (n : ℂ) ^ α ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (nat_ne_zero_complex hn)]
  exact Complex.exp_ne_zero _

private lemma frobScale_ne_zero {r : ℂ} (hr : r ≠ 0) (α : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    r ^ n * (n : ℂ) ^ α ≠ 0 :=
  mul_ne_zero (pow_ne_zero n hr) (cpow_nat_ne_zero hn α)

private lemma frobScale_eventually_ne_zero {r : ℂ} (hr : r ≠ 0) (α : ℂ) :
    ∀ᶠ n : ℕ in atTop, r ^ n * (n : ℂ) ^ α ≠ 0 :=
  (eventually_ge_atTop 1).mono fun _ hn ↦ frobScale_ne_zero hr α hn

private lemma frobScale_div_frobScale {r : ℂ} (hr : r ≠ 0) (α₁ α₂ : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (r ^ n * (n : ℂ) ^ α₁) / (r ^ n * (n : ℂ) ^ α₂) = (n : ℂ) ^ (α₁ - α₂) := by
  have hnc := nat_ne_zero_complex hn
  rw [mul_div_mul_left _ _ (pow_ne_zero n hr), sub_eq_add_neg, Complex.cpow_add _ _ hnc,
    Complex.cpow_neg, div_eq_mul_inv]

private lemma frobScale_succ_div_tendsto {r : ℂ} (hr : r ≠ 0) (α : ℂ) :
    Tendsto (fun n : ℕ ↦ (r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ α) / (r ^ n * (n : ℂ) ^ α))
      atTop (𝓝 r) := by
  have hlim : Tendsto (fun n : ℕ ↦ r * (1 + (n : ℂ)⁻¹) ^ α) atTop (𝓝 r) := by
    simpa only [mul_one] using (tendsto_one_add_inv_cpow_atTop α).const_mul r
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  have hn0 : (0 : ℝ) < (n : ℝ) := nat_pos_real hn
  have hcp := Complex.ofReal_mul_cpow hn0.le ((1 + (n : ℝ)⁻¹ : ℝ) : ℂ) α
  have hsucc : ((n + 1 : ℕ) : ℂ) ^ α = (n : ℂ) ^ α * (1 + (n : ℂ)⁻¹) ^ α := by
    rw [← Complex.ofReal_mul, ← show ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + (n : ℝ)⁻¹) by
      push_cast; field_simp [hn0.ne']] at hcp
    simpa using hcp
  have hrn := pow_ne_zero n hr
  have hna := cpow_nat_ne_zero hn α
  rw [pow_succ, hsucc]
  field_simp [hrn, hna]

private lemma frobScale_succ_div_isBigO {r : ℂ} (hr : r ≠ 0) (α : ℂ) :
    (fun n : ℕ ↦ (r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ α) / (r ^ n * (n : ℂ) ^ α)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
  (frobScale_succ_div_tendsto hr α).isBigO_one ℝ

private lemma frobScale_div_succ_isBigO {r : ℂ} (hr : r ≠ 0) (α : ℂ) :
    (fun n : ℕ ↦ (r ^ n * (n : ℂ) ^ α) / (r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ α)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
  (((frobScale_succ_div_tendsto hr α).inv₀ hr).isBigO_one ℝ).congr_left fun _ ↦ inv_div _ _

private lemma frobScale_ratio_pow_bound {r : ℂ} (hr : r ≠ 0) (α₁ α₂ : ℂ) :
    ∃ D : ℕ,
      (fun n : ℕ ↦ (r ^ n * (n : ℂ) ^ α₁) / (r ^ n * (n : ℂ) ^ α₂)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ D) ∧
      (fun n : ℕ ↦ (r ^ n * (n : ℂ) ^ α₂) / (r ^ n * (n : ℂ) ^ α₁)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ D) := by
  let D : ℕ := Nat.ceil |(α₁ - α₂).re|
  have hD1 : (α₁ - α₂).re ≤ (D : ℝ) := (le_abs_self _).trans (Nat.le_ceil _)
  have hD2 : (α₂ - α₁).re ≤ (D : ℝ) := by
    rw [Complex.sub_re, show α₂.re - α₁.re = -(α₁ - α₂).re by rw [Complex.sub_re]; ring]
    exact (neg_le_abs _).trans (Nat.le_ceil _)
  exact ⟨D,
    (isBigO_cpow_nat_le hD1).congr'
      ((eventually_ge_atTop 1).mono fun _ hn ↦ (frobScale_div_frobScale hr α₁ α₂ hn).symm)
      EventuallyEq.rfl,
    (isBigO_cpow_nat_le hD2).congr'
      ((eventually_ge_atTop 1).mono fun _ hn ↦ (frobScale_div_frobScale hr α₂ α₁ hn).symm)
      EventuallyEq.rfl⟩

private lemma tendsto_of_hasAllOrders_invNat {f c : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invNatScale f c) :
    Tendsto f atTop (𝓝 (c 0)) := by
  have h := (hasAllOrdersPoincareExpansion_iff.mp hf 1).tendsto_inv_smul_sub_sum
    isAsymptoticScale_invNatScale (invNatScale_eventually_ne_zero 0)
  exact h.congr fun _ ↦ by
    simp only [invNatScale_apply, pow_zero, inv_one, one_smul, range_zero, sum_empty, sub_zero]

private lemma baFrobAnsatz_div_tendsto_one {r : ℂ} (hr : r ≠ 0) (a b : ℕ → ℂ) (α : ℂ) :
    Tendsto (fun n : ℕ ↦ baFrobAnsatz a b r α n / (r ^ n * (n : ℂ) ^ α)) atTop (𝓝 1) := by
  have hf : Tendsto (borelRittNat (baFrobCoeff a b r α)) atTop (𝓝 1) := by
    simpa [baFrobCoeff_zero] using tendsto_borelRittNat_atTop (baFrobCoeff a b r α)
  exact hf.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
    dsimp only [baFrobAnsatz_apply]
    exact (mul_div_cancel_left₀ _ (frobScale_ne_zero hr α hn)).symm)

private lemma hasAllOrders_of_baFrobAnsatz_superpoly {a b x : ℕ → ℂ} {r α : ℂ} (hr : r ≠ 0)
    (he : ∀ M : ℕ, (fun n : ℕ ↦ (x n - baFrobAnsatz a b r α n) / (r ^ n * (n : ℂ) ^ α))
        =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) :
    HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n : ℕ ↦ x n / (r ^ n * (n : ℂ) ^ α)) (baFrobCoeff a b r α) := by
  have hy_exp : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n : ℕ ↦ baFrobAnsatz a b r α n / (r ^ n * (n : ℂ) ^ α)) (baFrobCoeff a b r α) :=
    (hasAllOrdersPoincareExpansion_borelRittNat (baFrobCoeff a b r α)).congr_left
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        dsimp only [baFrobAnsatz_apply]
        exact (mul_div_cancel_left₀ _ (frobScale_ne_zero hr α hn)).symm)
  exact hasAllOrders_add_superpoly_invNat hy_exp fun M ↦
    (he M).congr_left fun n ↦ sub_div (x n) (baFrobAnsatz a b r α n) (r ^ n * (n : ℂ) ^ α)

private lemma tendsto_inv_log_nat_zero :
    Tendsto (fun n : ℕ ↦ (Complex.log (n : ℂ))⁻¹) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hcomp : Tendsto (fun n : ℕ ↦ (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hreal
  exact hcomp.congr fun n ↦ by rw [Complex.ofReal_inv, Complex.natCast_log]

private lemma isBigO_log_nat_pow_one :
    (fun n : ℕ ↦ Complex.log (n : ℂ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 1) :=
  isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) := nat_pos_real hn
    rw [← Complex.natCast_log, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hn1),
      pow_one, Real.norm_of_nonneg hpos.le, one_mul]
    linarith [Real.log_le_sub_one_of_pos hpos]⟩

private lemma isBigO_log_div_nat_one :
    (fun n : ℕ ↦ Complex.log (n : ℂ) / (n : ℂ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) := nat_pos_real hn
    rw [norm_div, ← Complex.natCast_log, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (Real.log_nonneg hn1), Real.norm_of_nonneg zero_le_one, mul_one,
      div_le_one hpos]
    linarith [Real.log_le_sub_one_of_pos hpos]⟩

private lemma tendsto_inv_pow_mul_log_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹) ^ k * Complex.log (n : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt0 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmaj : Tendsto (fun n : ℕ ↦ 2 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsqrt0.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) hmaj
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) := nat_pos_real hn
  let s : ℝ := Real.sqrt (n : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hpos.le
  have hlog : Real.log (n : ℝ) ≤ 2 * s := by
    rw [← hs_sq, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hs_pos]
  have hpow : ((n : ℝ)⁻¹) ^ k ≤ (n : ℝ)⁻¹ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (inv_nonneg.mpr hpos.le)
      (inv_le_one_of_one_le₀ hn1) hk
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, ← Complex.natCast_log,
    Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hn1)]
  calc ((n : ℝ)⁻¹) ^ k * Real.log (n : ℝ)
      ≤ (n : ℝ)⁻¹ * (2 * s) := mul_le_mul hpow hlog (Real.log_nonneg hn1) (by positivity)
    _ = 2 * s⁻¹ := by rw [← hs_sq]; field_simp [hs_pos.ne']

private lemma isBigO_shift_pow {f : ℕ → ℂ} {D : ℕ}
    (hf : f =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ D)) :
    (fun k : ℕ ↦ f (k + 1)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ D) := by
  refine (hf.comp_tendsto (tendsto_add_atTop_nat 1)).trans ?_
  refine isBigO_iff.mpr ⟨(2 : ℝ) ^ D, (eventually_ge_atTop 1).mono fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := nat_pos_real hk
  simp only [Function.comp_def]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (pow_nonneg hk0.le D), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) D

private lemma isBigO_mul_pow {f g : ℕ → ℂ} {D₁ D₂ : ℕ}
    (hf : f =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ D₁))
    (hg : g =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ D₂)) :
    (fun k : ℕ ↦ f k * g k) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (D₁ + D₂)) :=
  (hf.mul hg).congr_right fun k ↦ (pow_add (k : ℝ) D₁ D₂).symm

private lemma isBigO_pow_mono {f : ℕ → ℂ} {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    (hf : f =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ D₁)) :
    f =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ D₂) := by
  refine hf.trans (isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun k hk ↦ ?_⟩)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact pow_le_pow_right₀ hk1 hD

private lemma exists_frob_variation_pair {A B y₁ y₂ s₁ s₂ : ℕ → ℂ} {L : ℂ} {D : ℕ}
    (hs₁ : ∀ᶠ n in atTop, s₁ n ≠ 0) (hs₂ : ∀ᶠ n in atTop, s₂ n ≠ 0)
    (hs₁_inv : (fun n : ℕ ↦ s₁ n / s₁ (n + 1)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hs₂_inv : (fun n : ℕ ↦ s₂ n / s₂ (n + 1)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hs₁₂ : (fun n : ℕ ↦ s₁ n / s₂ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ D))
    (hs₂₁ : (fun n : ℕ ↦ s₂ n / s₁ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ D))
    (hy₁ : (fun n : ℕ ↦ y₁ n / s₁ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ D))
    (hy₂ : (fun n : ℕ ↦ y₂ n / s₂ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ D))
    (hW_lim : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian y₁ y₂ (n + 1) /
        (s₁ (n + 1) * s₂ (n + 1))) atTop (𝓝 L))
    (hL : L ≠ 0)
    (hR₁ : ∀ M : ℕ, (fun k : ℕ ↦ (y₁ (k + 2) + A k * y₁ (k + 1) + B k * y₁ k) / s₁ k)
        =O[atTop] (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M))
    (hR₂ : ∀ M : ℕ, (fun k : ℕ ↦ (y₂ (k + 2) + A k * y₂ (k + 1) + B k * y₂ k) / s₂ k)
        =O[atTop] (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M)) :
    ∃ (N : ℕ) (x₁ x₂ : ℕ → ℂ),
      IsOrderTwoSolFrom (-A) (-B) N x₁ ∧
      IsOrderTwoSolFrom (-A) (-B) N x₂ ∧
      (∀ M : ℕ, (fun n : ℕ ↦ (x₁ n - y₁ n) / s₁ n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) ∧
      (∀ M : ℕ, (fun n : ℕ ↦ (x₂ n - y₂ n) / s₂ n) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) := by
  have hW_ev : ∀ᶠ k in atTop, casoratian y₁ y₂ (k + 1) ≠ 0 :=
    (hW_lim.eventually_ne hL).mono fun k hk hW0 ↦ hk (by simp [hW0])
  have hWinv_one : (fun k : ℕ ↦ (s₁ (k + 1) * s₂ (k + 1)) /
      ((k : ℂ) * casoratian y₁ y₂ (k + 1))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    ((hW_lim.inv₀ hL).isBigO_one ℝ).congr_left fun k ↦ inv_div _ _
  have hnat_pow1 : (fun k : ℕ ↦ (k : ℂ)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ 1) :=
    isBigO_iff.mpr ⟨1, Eventually.of_forall fun k ↦ by simp⟩
  have hW_ratio : (fun k : ℕ ↦ (s₁ (k + 1) * s₂ (k + 1)) / casoratian y₁ y₂ (k + 1))
      =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ 1) := by
    have h := (hnat_pow1.mul hWinv_one).congr_right fun _ ↦ mul_one _
    refine h.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_) EventuallyEq.rfl
    have hkc := nat_ne_zero_complex hk
    field_simp [hkc]
  have hs₁_succ : ∀ᶠ k in atTop, s₁ (k + 1) ≠ 0 := (tendsto_add_atTop_nat 1).eventually hs₁
  have hs₂_succ : ∀ᶠ k in atTop, s₂ (k + 1) ≠ 0 := (tendsto_add_atTop_nat 1).eventually hs₂
  have hy₁s₂_d1 : (fun k : ℕ ↦ y₁ (k + 1) * s₂ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (D + 1)) := by
    have h1 := ((isBigO_shift_pow hy₁).mul hs₂_inv).congr_right fun _ ↦ mul_one _
    refine (isBigO_mul_pow h1 hW_ratio).congr' ?_ EventuallyEq.rfl
    filter_upwards [hs₁_succ, hs₂_succ] with k hk1 hk2
    have hk1' : s₁ (k + 1) ≠ 0 := hk1; have hk2' : s₂ (k + 1) ≠ 0 := hk2
    field_simp [hk1', hk2']
  have hy₂s₁_d1 : (fun k : ℕ ↦ y₂ (k + 1) * s₁ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (D + 1)) := by
    have h1 := ((isBigO_shift_pow hy₂).mul hs₁_inv).congr_right fun _ ↦ mul_one _
    refine (isBigO_mul_pow h1 hW_ratio).congr' ?_ EventuallyEq.rfl
    filter_upwards [hs₁_succ, hs₂_succ] with k hk1 hk2
    have hk1' : s₁ (k + 1) ≠ 0 := hk1; have hk2' : s₂ (k + 1) ≠ 0 := hk2
    field_simp [hk1', hk2']
  have hy₁s₁ : (fun k : ℕ ↦ y₁ (k + 1) * s₁ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (2 * D + 1)) :=
    ((isBigO_mul_pow hy₁s₂_d1 hs₁₂).congr_right fun _ ↦ by
      rw [show D + 1 + D = 2 * D + 1 by omega]).congr'
      (hs₂.mono fun _ hk2 ↦ by field_simp [hk2]) EventuallyEq.rfl
  have hy₂s₂ : (fun k : ℕ ↦ y₂ (k + 1) * s₂ k / casoratian y₁ y₂ (k + 1)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (2 * D + 1)) :=
    ((isBigO_mul_pow hy₂s₁_d1 hs₂₁).congr_right fun _ ↦ by
      rw [show D + 1 + D = 2 * D + 1 by omega]).congr'
      (hs₁.mono fun _ hk1 ↦ by field_simp [hk1]) EventuallyEq.rfl
  have hy₁s₂ := isBigO_pow_mono (by omega : D + 1 ≤ 2 * D + 1) hy₁s₂_d1
  have hy₂s₁ := isBigO_pow_mono (by omega : D + 1 ≤ 2 * D + 1) hy₂s₁_d1
  have hR₁' : ∀ M : ℕ, (fun k : ℕ ↦ (y₁ (k + 2) - (-A) k * y₁ (k + 1) - (-B) k * y₁ k) / s₁ k)
      =O[atTop] (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M) := fun M ↦
    (hR₁ M).congr_left fun _ ↦ by simp only [Pi.neg_apply]; ring
  have hR₂' : ∀ M : ℕ, (fun k : ℕ ↦ (y₂ (k + 2) - (-A) k * y₂ (k + 1) - (-B) k * y₂ k) / s₂ k)
      =O[atTop] (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ M) := fun M ↦
    (hR₂ M).congr_left fun _ ↦ by simp only [Pi.neg_apply]; ring
  obtain ⟨N₁, u₁, v₁, hsol₁, hu₁, hv₁⟩ := exists_variation_backward (a₀ := 1) (b₀ := 0)
    hW_ev hs₁ hs₂ hy₁s₁ hy₁s₂ hy₂s₁ hy₂s₂ hR₁' hR₂'
  obtain ⟨N₂, u₂, v₂, hsol₂, hu₂, hv₂⟩ := exists_variation_backward (a₀ := 0) (b₀ := 1)
    hW_ev hs₁ hs₂ hy₁s₁ hy₁s₂ hy₂s₁ hy₂s₂ hR₁' hR₂'
  let x₁ : ℕ → ℂ := fun n ↦ u₁ n * y₁ n + v₁ n * y₂ n
  let x₂ : ℕ → ℂ := fun n ↦ u₂ n * y₁ n + v₂ n * y₂ n
  have hy₂_s₁ : (fun n : ℕ ↦ y₂ n / s₁ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (D + D)) :=
    (isBigO_mul_pow hy₂ hs₂₁).congr' (hs₂.mono fun _ hn ↦ by field_simp [hn]) EventuallyEq.rfl
  have hy₁_s₂ : (fun n : ℕ ↦ y₁ n / s₂ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (D + D)) :=
    (isBigO_mul_pow hy₁ hs₁₂).congr' (hs₁.mono fun _ hn ↦ by field_simp [hn]) EventuallyEq.rfl
  refine ⟨max N₁ N₂, x₁, x₂, hsol₁.mono (le_max_left _ _), hsol₂.mono (le_max_right _ _),
    fun M ↦ ?_, fun M ↦ ?_⟩
  · have hv₁' : ∀ K : ℕ, v₁ =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ K) := fun K ↦ by
      simpa only [sub_zero] using hv₁ K
    exact ((isBigO_superpoly_mul_pow hu₁ hy₁ M).add
      (isBigO_superpoly_mul_pow hv₁' hy₂_s₁ M)).congr'
      (hs₁.mono fun n hn ↦ by dsimp only [x₁]; field_simp [hn]; ring) EventuallyEq.rfl
  · have hu₂' : ∀ K : ℕ, u₂ =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ K) := fun K ↦ by
      simpa only [sub_zero] using hu₂ K
    exact ((isBigO_superpoly_mul_pow hu₂' hy₁_s₂ M).add
      (isBigO_superpoly_mul_pow hv₂ hy₂ M)).congr'
      (hs₂.mono fun n hn ↦ by dsimp only [x₂]; field_simp [hn]; ring) EventuallyEq.rfl

private lemma tail_nonvanishing_threshold {A B x₁ x₂ : ℕ → ℂ} {N₀ : ℕ}
    (hsol₁ : IsOrderTwoSolFrom (-A) (-B) N₀ x₁)
    (hsol₂ : IsOrderTwoSolFrom (-A) (-B) N₀ x₂)
    (hx₁ : ∀ᶠ n : ℕ in atTop, x₁ n ≠ 0)
    (hx₂ : ∀ᶠ n : ℕ in atTop, x₂ n ≠ 0)
    (hW : ∀ᶠ n : ℕ in atTop, casoratian x₁ x₂ (n + 1) ≠ 0) :
    ∃ N : ℕ, IsOrderTwoSolFrom (-A) (-B) N x₁ ∧ IsOrderTwoSolFrom (-A) (-B) N x₂ ∧
      ∀ n ≥ N, x₁ n ≠ 0 ∧ x₂ n ≠ 0 ∧ casoratian x₁ x₂ n ≠ 0 := by
  obtain ⟨NW, hNW⟩ := eventually_atTop.mp hW
  have hW_all : ∀ᶠ n : ℕ in atTop, casoratian x₁ x₂ n ≠ 0 :=
    (eventually_ge_atTop (NW + 1)).mono fun n hn ↦ by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hNW (n - 1) (by omega)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hx₁.and (hx₂.and hW_all))
  exact ⟨max N₀ N₁, hsol₁.mono (le_max_left _ _), hsol₂.mono (le_max_left _ _),
    fun n hn ↦ hN₁ n (le_trans (le_max_right _ _) hn)⟩

private lemma casoratian_succ_eventuallyEq {x₁ x₂ x₁₀ x₂₀ : ℕ → ℂ}
    (hev₁ : x₁ =ᶠ[atTop] x₁₀) (hev₂ : x₂ =ᶠ[atTop] x₂₀) :
    (fun n : ℕ ↦ casoratian x₁ x₂ (n + 1)) =ᶠ[atTop]
      (fun n : ℕ ↦ casoratian x₁₀ x₂₀ (n + 1)) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hev₁,
    (tendsto_add_atTop_nat 1).eventually hev₂,
    (tendsto_add_atTop_nat 2).eventually hev₁,
    (tendsto_add_atTop_nat 2).eventually hev₂] with n h11 h21 h12 h22
  change x₁ (n + 1) = x₁₀ (n + 1) at h11
  change x₂ (n + 1) = x₂₀ (n + 1) at h21
  change x₁ (n + 2) = x₁₀ (n + 2) at h12
  change x₂ (n + 2) = x₂₀ (n + 2) at h22
  simp only [casoratian_apply, h11, h21, h12, h22]

private lemma extend_frob_pair_global {A B x₁₀ x₂₀ : ℕ → ℂ} {N : ℕ}
    (hB_nz : ∀ n : ℕ, B n ≠ 0)
    (hx₁₀ : IsOrderTwoSolFrom (-A) (-B) N x₁₀)
    (hx₂₀ : IsOrderTwoSolFrom (-A) (-B) N x₂₀)
    (hnz : ∀ n ≥ N, x₁₀ n ≠ 0 ∧ x₂₀ n ≠ 0 ∧ casoratian x₁₀ x₂₀ n ≠ 0) :
    ∃ x₁ x₂ : ℕ → ℂ,
      IsOrderTwoSol (-A) (-B) x₁ ∧
      IsOrderTwoSol (-A) (-B) x₂ ∧
      casoratian x₁ x₂ 0 ≠ 0 ∧
      (∀ n ≥ N, x₁ n ≠ 0 ∧ x₂ n ≠ 0 ∧ casoratian x₁ x₂ n ≠ 0) ∧
      x₁ =ᶠ[atTop] x₁₀ ∧
      x₂ =ᶠ[atTop] x₂₀ := by
  have hq : ∀ k < N, (-B) k ≠ 0 := fun k _ ↦ neg_ne_zero.mpr (hB_nz k)
  let x₁ := extendFromTail (-A) (-B) N x₁₀
  let x₂ := extendFromTail (-A) (-B) N x₂₀
  have hx₁ : IsOrderTwoSol (-A) (-B) x₁ := isOrderTwoSol_extendFromTail hq hx₁₀
  have hx₂ : IsOrderTwoSol (-A) (-B) x₂ := isOrderTwoSol_extendFromTail hq hx₂₀
  have heq₁ : ∀ n ≥ N, x₁ n = x₁₀ n := fun n hn ↦ extendFromTail_eq_of_le (-A) (-B) N x₁₀ hn
  have heq₂ : ∀ n ≥ N, x₂ n = x₂₀ n := fun n hn ↦ extendFromTail_eq_of_le (-A) (-B) N x₂₀ hn
  have hW_eq : ∀ n ≥ N, casoratian x₁ x₂ n = casoratian x₁₀ x₂₀ n := fun n hn ↦ by
    simp only [casoratian_apply, heq₁ n hn, heq₂ n hn, heq₁ (n + 1) (by omega),
      heq₂ (n + 1) (by omega)]
  have hWN : casoratian x₁ x₂ N ≠ 0 := by rw [hW_eq N le_rfl]; exact (hnz N le_rfl).2.2
  have hW0 : casoratian x₁ x₂ 0 ≠ 0 := fun h0 ↦
    hWN (by rw [casoratian_eq_prod_of_isOrderTwoSol hx₁ hx₂ N, h0, mul_zero])
  refine ⟨x₁, x₂, hx₁, hx₂, hW0, fun n hn ↦ ?_, (eventually_ge_atTop N).mono heq₁,
    (eventually_ge_atTop N).mono heq₂⟩
  rw [heq₁ n hn, heq₂ n hn, hW_eq n hn]
  exact hnz n hn

end Helpers

/-! ### 2. Regime 3: Nonresonant Double-Root Frobenius Realizations -/

section NonresonantFrobenius

/-- **Birkhoff–Adams theorem, nonresonant Frobenius double-root regime (tail basis)**:
when $a_0 = -2 r$, $b_0 = r^2$ ($r \neq 0$), $a_1 r + b_1 = 0$, and the indicial quadratic
`baIndicial a b r` has distinct roots $\alpha_1 \neq \alpha_2$ whose difference is not a nonzero
integer, there exist a tail index $N$ and tail solutions $x_1, x_2$ admitting the full Frobenius
asymptotic expansions `baFrobCoeff a b r α₁` and `baFrobCoeff a b r α₂` along `invNatScale` and
satisfying $n\,W(x_1, x_2)(n + 1) / (x_1(n + 1)\,x_2(n + 1)) \to r (\alpha_2 - \alpha_1)$. -/
theorem exists_birkhoff_adams_frob_nonres {A B a b : ℕ → ℂ} {r α₁ α₂ : ℂ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b)
    (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hα₁ : baIndicial a b r α₁ = 0) (hα₂ : baIndicial a b r α₂ = 0) (hne : α₁ ≠ α₂)
    (hnonres₁ : ∀ m : ℕ, α₁ - α₂ ≠ ((m + 1 : ℕ) : ℂ))
    (hnonres₂ : ∀ m : ℕ, α₂ - α₁ ≠ ((m + 1 : ℕ) : ℂ)) :
    ∃ (N : ℕ) (x₁ x₂ : ℕ → ℂ),
      IsOrderTwoSolFrom (-A) (-B) N x₁ ∧
      IsOrderTwoSolFrom (-A) (-B) N x₂ ∧
      (∀ n ≥ N, x₁ n ≠ 0 ∧ x₂ n ≠ 0 ∧ casoratian x₁ x₂ n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ x₁ n / (r ^ n * (n : ℂ) ^ α₁)) (baFrobCoeff a b r α₁) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ x₂ n / (r ^ n * (n : ℂ) ^ α₂)) (baFrobCoeff a b r α₂) ∧
      Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)))
        atTop (𝓝 (r * (α₂ - α₁))) := by
  have hfac₁ := baIndicial_eq_mul_of_roots hα₁ hα₂ hne
  have hfac₂ := baIndicial_eq_mul_of_roots hα₂ hα₁ hne.symm
  have hnr₁ : ∀ m : ℕ, baIndicial a b r (α₁ - ((m + 1 : ℕ) : ℂ)) ≠ 0 := fun m ↦ by
    rw [hfac₁, show α₁ - ((m + 1 : ℕ) : ℂ) - α₁ = -((m + 1 : ℕ) : ℂ) by ring,
      show α₁ - ((m + 1 : ℕ) : ℂ) - α₂ = (α₁ - α₂) - ((m + 1 : ℕ) : ℂ) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr)
      (neg_ne_zero.mpr (nat_succ_ne_zero_complex m))) (sub_ne_zero.mpr (hnonres₁ m))
  have hnr₂ : ∀ m : ℕ, baIndicial a b r (α₂ - ((m + 1 : ℕ) : ℂ)) ≠ 0 := fun m ↦ by
    rw [hfac₂, show α₂ - ((m + 1 : ℕ) : ℂ) - α₂ = -((m + 1 : ℕ) : ℂ) by ring,
      show α₂ - ((m + 1 : ℕ) : ℂ) - α₁ = (α₂ - α₁) - ((m + 1 : ℕ) : ℂ) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr)
      (neg_ne_zero.mpr (nat_succ_ne_zero_complex m))) (sub_ne_zero.mpr (hnonres₂ m))
  let s₁ : ℕ → ℂ := fun n ↦ r ^ n * (n : ℂ) ^ α₁
  let s₂ : ℕ → ℂ := fun n ↦ r ^ n * (n : ℂ) ^ α₂
  let y₁ : ℕ → ℂ := baFrobAnsatz a b r α₁
  let y₂ : ℕ → ℂ := baFrobAnsatz a b r α₂
  obtain ⟨D, hs₁₂, hs₂₁⟩ := frobScale_ratio_pow_bound hr α₁ α₂
  have hy₁_lim : Tendsto (fun n : ℕ ↦ y₁ n / s₁ n) atTop (𝓝 1) :=
    baFrobAnsatz_div_tendsto_one hr a b α₁
  have hy₂_lim : Tendsto (fun n : ℕ ↦ y₂ n / s₂ n) atTop (𝓝 1) :=
    baFrobAnsatz_div_tendsto_one hr a b α₂
  have hy₁_one := hy₁_lim.isBigO_one ℝ
  have hy₂_one := hy₂_lim.isBigO_one ℝ
  have hW_y_raw := baFrobAnsatz_casoratian_tendsto (a := a) (b := b) (αm := α₁) (αp := α₂) hr
  have hW_y : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian y₁ y₂ (n + 1) /
      (s₁ (n + 1) * s₂ (n + 1))) atTop (𝓝 (r * (α₂ - α₁))) := by
    have hmul := hW_y_raw.mul ((hy₁_lim.comp (tendsto_add_atTop_nat 1)).mul
      (hy₂_lim.comp (tendsto_add_atTop_nat 1)))
    rw [mul_one, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (hy₁_lim.eventually_ne one_ne_zero),
      (tendsto_add_atTop_nat 1).eventually (hy₂_lim.eventually_ne one_ne_zero),
      eventually_ge_atTop 1] with n h1 h2 _
    have hs1 : s₁ (n + 1) ≠ 0 := frobScale_ne_zero hr α₁ (by omega)
    have hs2 : s₂ (n + 1) ≠ 0 := frobScale_ne_zero hr α₂ (by omega)
    have hy1n : baFrobAnsatz a b r α₁ (n + 1) ≠ 0 := fun h0 ↦
      h1 (by change baFrobAnsatz a b r α₁ (n + 1) / s₁ (n + 1) = 0; rw [h0, zero_div])
    have hy2n : baFrobAnsatz a b r α₂ (n + 1) ≠ 0 := fun h0 ↦
      h2 (by change baFrobAnsatz a b r α₂ (n + 1) / s₂ (n + 1) = 0; rw [h0, zero_div])
    dsimp only [Function.comp_def, y₁, y₂]
    field_simp [hs1, hs2, hy1n, hy2n]
  have hL : r * (α₂ - α₁) ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr hne.symm)
  obtain ⟨N₀, x₁, x₂, hsol₁, hsol₂, he₁, he₂⟩ := exists_frob_variation_pair
    (frobScale_eventually_ne_zero hr α₁) (frobScale_eventually_ne_zero hr α₂)
    (frobScale_div_succ_isBigO hr α₁) (frobScale_div_succ_isBigO hr α₂) hs₁₂ hs₂₁
    (isBigO_pow_mono (Nat.zero_le D) (by simpa only [pow_zero] using hy₁_one))
    (isBigO_pow_mono (Nat.zero_le D) (by simpa only [pow_zero] using hy₂_one)) hW_y hL
    (baFrobAnsatz_residual_isBigO ha0 hb0 hr hb1 hα₁ hnr₁ hA hB)
    (baFrobAnsatz_residual_isBigO ha0 hb0 hr hb1 hα₂ hnr₂ hA hB)
  have hexp₁ := hasAllOrders_of_baFrobAnsatz_superpoly hr he₁
  have hexp₂ := hasAllOrders_of_baFrobAnsatz_superpoly hr he₂
  have hx₁_lim : Tendsto (fun n : ℕ ↦ x₁ n / s₁ n) atTop (𝓝 1) := by
    simpa [baFrobCoeff_zero] using tendsto_of_hasAllOrders_invNat hexp₁
  have hx₂_lim : Tendsto (fun n : ℕ ↦ x₂ n / s₂ n) atTop (𝓝 1) := by
    simpa [baFrobCoeff_zero] using tendsto_of_hasAllOrders_invNat hexp₂
  have hW_x_scale : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian x₁ x₂ (n + 1) /
      (s₁ (n + 1) * s₂ (n + 1))) atTop (𝓝 (r * (α₂ - α₁))) :=
    casoratian_perturb_tendsto (D := 1) hW_y
      (isBigO_iff.mpr ⟨1, Eventually.of_forall fun _ ↦ by simp⟩)
      (frobScale_eventually_ne_zero hr α₁) (frobScale_eventually_ne_zero hr α₂)
      hy₁_one hy₂_one (frobScale_succ_div_isBigO hr α₁) (frobScale_succ_div_isBigO hr α₂) he₁ he₂
  have hW_x : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)))
      atTop (𝓝 (r * (α₂ - α₁))) := by
    have hdiv := hW_x_scale.div
      ((hx₁_lim.comp (tendsto_add_atTop_nat 1)).mul (hx₂_lim.comp (tendsto_add_atTop_nat 1)))
      (by norm_num : (1 : ℂ) * 1 ≠ 0)
    rw [mul_one, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (hx₁_lim.eventually_ne one_ne_zero),
      (tendsto_add_atTop_nat 1).eventually (hx₂_lim.eventually_ne one_ne_zero),
      eventually_ge_atTop 1] with n h1 h2 _
    have hs1 : s₁ (n + 1) ≠ 0 := frobScale_ne_zero hr α₁ (by omega)
    have hs2 : s₂ (n + 1) ≠ 0 := frobScale_ne_zero hr α₂ (by omega)
    have hx1n : x₁ (n + 1) ≠ 0 := fun h0 ↦ h1 (by simp [h0])
    have hx2n : x₂ (n + 1) ≠ 0 := fun h0 ↦ h2 (by simp [h0])
    simp only [Pi.div_apply, Function.comp_def]
    field_simp [hs1, hs2, hx1n, hx2n]
  obtain ⟨N, hsol₁', hsol₂', hnz⟩ := tail_nonvanishing_threshold hsol₁ hsol₂
    ((hx₁_lim.eventually_ne one_ne_zero).mono fun _ hn h0 ↦ hn (by simp [h0]))
    ((hx₂_lim.eventually_ne one_ne_zero).mono fun _ hn h0 ↦ hn (by simp [h0]))
    ((hW_x.eventually_ne hL).mono fun _ hn h0 ↦ hn (by simp [h0]))
  exact ⟨N, x₁, x₂, hsol₁', hsol₂', hnz, hexp₁, hexp₂, hW_x⟩

/-- **Birkhoff–Adams theorem, nonresonant Frobenius double-root regime (global basis and
minimality)**: under $B(n) \neq 0$ for all $n \in \mathbb{N}$, the nonresonant Frobenius basis
extends to global linearly independent solutions $x_1, x_2$ with $W(x_1, x_2)(0) \neq 0$; when
$\mathrm{Re}(\alpha_1) < \mathrm{Re}(\alpha_2)$, $x_1(n) / x_2(n) \to 0$ and $x_1$ is a minimal
solution. -/
theorem exists_birkhoff_adams_frob_nonres_global {A B a b : ℕ → ℂ} {r α₁ α₂ : ℂ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b)
    (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hα₁ : baIndicial a b r α₁ = 0) (hα₂ : baIndicial a b r α₂ = 0) (hne : α₁ ≠ α₂)
    (hnonres₁ : ∀ m : ℕ, α₁ - α₂ ≠ ((m + 1 : ℕ) : ℂ))
    (hnonres₂ : ∀ m : ℕ, α₂ - α₁ ≠ ((m + 1 : ℕ) : ℂ))
    (hB_nz : ∀ n : ℕ, B n ≠ 0) :
    ∃ (N : ℕ) (x₁ x₂ : ℕ → ℂ),
      IsOrderTwoSol (-A) (-B) x₁ ∧
      IsOrderTwoSol (-A) (-B) x₂ ∧
      casoratian x₁ x₂ 0 ≠ 0 ∧
      (∀ n ≥ N, x₁ n ≠ 0 ∧ x₂ n ≠ 0 ∧ casoratian x₁ x₂ n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ x₁ n / (r ^ n * (n : ℂ) ^ α₁)) (baFrobCoeff a b r α₁) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ x₂ n / (r ^ n * (n : ℂ) ^ α₂)) (baFrobCoeff a b r α₂) ∧
      Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)))
        atTop (𝓝 (r * (α₂ - α₁))) ∧
      (α₁.re < α₂.re →
        Tendsto (fun n ↦ x₁ n / x₂ n) atTop (𝓝 0) ∧
          IsMinimalSol (fun n ↦ -A n) (fun n ↦ -B n) x₁) := by
  obtain ⟨N, x₁₀, x₂₀, hsol₁₀, hsol₂₀, hnz₀, hexp₁₀, hexp₂₀, hW₀⟩ :=
    exists_birkhoff_adams_frob_nonres hA hB ha0 hb0 hr hb1 hα₁ hα₂ hne hnonres₁ hnonres₂
  obtain ⟨x₁, x₂, hx₁, hx₂, hW0, hnz, hev₁, hev₂⟩ :=
    extend_frob_pair_global hB_nz hsol₁₀ hsol₂₀ hnz₀
  have hexp₁ : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ x₁ n / (r ^ n * (n : ℂ) ^ α₁)) (baFrobCoeff a b r α₁) :=
    hexp₁₀.congr_left (hev₁.symm.mono fun _ hn ↦ by dsimp only; rw [hn])
  have hexp₂ : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ x₂ n / (r ^ n * (n : ℂ) ^ α₂)) (baFrobCoeff a b r α₂) :=
    hexp₂₀.congr_left (hev₂.symm.mono fun _ hn ↦ by dsimp only; rw [hn])
  have hW : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian x₁ x₂ (n + 1) / (x₁ (n + 1) * x₂ (n + 1)))
      atTop (𝓝 (r * (α₂ - α₁))) := by
    refine hW₀.congr' ?_
    filter_upwards [(casoratian_succ_eventuallyEq hev₁ hev₂).symm,
      (tendsto_add_atTop_nat 1).eventually hev₁.symm,
      (tendsto_add_atTop_nat 1).eventually hev₂.symm] with n hWn h1 h2
    change casoratian x₁₀ x₂₀ (n + 1) = casoratian x₁ x₂ (n + 1) at hWn
    change x₁₀ (n + 1) = x₁ (n + 1) at h1
    change x₂₀ (n + 1) = x₂ (n + 1) at h2
    rw [hWn, h1, h2]
  refine ⟨N, x₁, x₂, hx₁, hx₂, hW0, hnz, hexp₁, hexp₂, hW, fun hre ↦ ?_⟩
  let s₁ : ℕ → ℂ := fun n ↦ r ^ n * (n : ℂ) ^ α₁
  let s₂ : ℕ → ℂ := fun n ↦ r ^ n * (n : ℂ) ^ α₂
  have hx₁_lim : Tendsto (fun n : ℕ ↦ x₁ n / s₁ n) atTop (𝓝 1) := by
    simpa [baFrobCoeff_zero, s₁] using tendsto_of_hasAllOrders_invNat hexp₁
  have hx₂_lim : Tendsto (fun n : ℕ ↦ x₂ n / s₂ n) atTop (𝓝 1) := by
    simpa [baFrobCoeff_zero, s₂] using tendsto_of_hasAllOrders_invNat hexp₂
  have hpow0 : Tendsto (fun n : ℕ ↦ (n : ℂ) ^ (α₁ - α₂)) atTop (𝓝 0) :=
    tendsto_rpow_zero_of_re_neg (by rw [Complex.sub_re]; linarith)
  have hdiv_zero : Tendsto (fun n ↦ x₁ n / x₂ n) atTop (𝓝 0) := by
    have hmul := (hx₁_lim.div hx₂_lim one_ne_zero).mul hpow0
    rw [div_one, one_mul] at hmul
    refine hmul.congr' ((eventually_ge_atTop (max N 1)).mono fun n hn ↦ ?_)
    have h1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hs1 : s₁ n ≠ 0 := frobScale_ne_zero hr α₁ h1
    have hs2 : s₂ n ≠ 0 := frobScale_ne_zero hr α₂ h1
    have hx2n : x₂ n ≠ 0 := (hnz n (le_trans (le_max_left _ _) hn)).2.1
    simp only [Pi.div_apply]
    rw [← frobScale_div_frobScale hr α₁ α₂ h1]
    change (x₁ n / s₁ n) / (x₂ n / s₂ n) * (s₁ n / s₂ n) = x₁ n / x₂ n
    field_simp [hs1, hs2, hx2n]
  exact ⟨hdiv_zero, isMinimalSol_of_tendsto_div_zero hx₁ hx₂ ⟨N, (hnz N le_rfl).1⟩
    ((eventually_ge_atTop N).mono fun n hn ↦ (hnz n hn).2.1) hdiv_zero⟩

end NonresonantFrobenius

/-! ### 3. Regime 4: Resonant Integer-Difference Logarithmic Frobenius Realizations -/

section ResonantLogFrobenius

private lemma baFrobLogAnsatzPos_div_tendsto_one {a b : ℕ → ℂ} {r αp αm : ℂ} {k : ℕ}
    (hr : r ≠ 0) (hk : 1 ≤ k) (hdiff : αp - αm = (k : ℂ)) :
    Tendsto (fun n : ℕ ↦ baFrobLogAnsatzPos a b r αp αm k n / (r ^ n * (n : ℂ) ^ αp))
      atTop (𝓝 1) := by
  let s₁ : ℕ → ℂ := fun n ↦ r ^ n * (n : ℂ) ^ αm
  let s₂ : ℕ → ℂ := fun n ↦ r ^ n * (n : ℂ) ^ αp
  let cLog : ℂ := baFrobLogConst a b r αp αm k
  have hs_div_inv : ∀ {n : ℕ}, 1 ≤ n → s₁ n / s₂ n = ((n : ℂ)⁻¹) ^ k := fun {n} hn ↦ by
    rw [frobScale_div_frobScale hr αm αp hn,
      show αm - αp = -(k : ℂ) by linear_combination -hdiff,
      Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
  have hf_lim : Tendsto (borelRittNat (baFrobCoeff a b r αm)) atTop (𝓝 1) := by
    simpa [baFrobCoeff_zero] using tendsto_borelRittNat_atTop (baFrobCoeff a b r αm)
  have hd_lim : Tendsto (borelRittNat (baFrobLogShiftCoeff a b r αp αm k)) atTop (𝓝 1) := by
    simpa [baFrobLogShiftCoeff_zero] using
      tendsto_borelRittNat_atTop (baFrobLogShiftCoeff a b r αp αm k)
  have hlog0 := (hf_lim.const_mul cLog).mul (tendsto_inv_pow_mul_log_zero hk)
  rw [mul_zero] at hlog0
  have hsum := hd_lim.add hlog0
  rw [add_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hs2 : s₂ n ≠ 0 := frobScale_ne_zero hr αp hn
  have hsd := hs_div_inv hn
  dsimp only [baFrobLogAnsatzPos_apply, baFrobAnsatz_apply]
  change borelRittNat (baFrobLogShiftCoeff a b r αp αm k) n +
      cLog * borelRittNat (baFrobCoeff a b r αm) n * (((n : ℂ)⁻¹) ^ k * Complex.log (n : ℂ)) =
    (s₂ n * borelRittNat (baFrobLogShiftCoeff a b r αp αm k) n +
      cLog * (s₁ n * borelRittNat (baFrobCoeff a b r αm) n) * Complex.log (n : ℂ)) / s₂ n
  rw [add_div, mul_div_cancel_left₀ _ hs2, ← hsd]
  ring

private lemma hasAllOrders_frob_log_shift_of_superpoly {a b xMinus xPlus : ℕ → ℂ}
    {r αp αm : ℂ} {k : ℕ} (hr : r ≠ 0) (hk : 1 ≤ k) (hdiff : αp - αm = (k : ℂ))
    (he₁ : ∀ M : ℕ, (fun n : ℕ ↦ (xMinus n - baFrobAnsatz a b r αm n) /
      (r ^ n * (n : ℂ) ^ αm)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M))
    (he₂ : ∀ M : ℕ, (fun n : ℕ ↦ (xPlus n - baFrobLogAnsatzPos a b r αp αm k n) /
      (r ^ n * (n : ℂ) ^ αp)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) :
    HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (xPlus n - baFrobLogConst a b r αp αm k * xMinus n * Complex.log (n : ℂ)) /
        (r ^ n * (n : ℂ) ^ αp)) (baFrobLogShiftCoeff a b r αp αm k) := by
  let s₁ : ℕ → ℂ := fun n ↦ r ^ n * (n : ℂ) ^ αm
  let s₂ : ℕ → ℂ := fun n ↦ r ^ n * (n : ℂ) ^ αp
  let cLog : ℂ := baFrobLogConst a b r αp αm k
  have hre_neg : (αm - αp).re < 0 := by
    rw [show αm - αp = -(k : ℂ) by linear_combination -hdiff, Complex.neg_re,
      Complex.natCast_re]
    exact neg_neg_of_pos (by exact_mod_cast hk)
  have hs₁₂_one : (fun n : ℕ ↦ cLog * (s₁ n / s₂ n)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hp : Tendsto (fun n : ℕ ↦ cLog * (n : ℂ) ^ (αm - αp)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_zero_of_re_neg hre_neg).const_mul cLog
    exact (hp.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      dsimp only [s₁, s₂]; rw [frobScale_div_frobScale hr αm αp hn])).isBigO_one ℝ
  have hrem : ∀ M : ℕ, (fun n : ℕ ↦ (xPlus n - cLog * xMinus n * Complex.log (n : ℂ)) / s₂ n -
      borelRittNat (baFrobLogShiftCoeff a b r αp αm k) n) =O[atTop]
        (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := fun M ↦ by
    have hsub := isBigO_superpoly_mul_log (isBigO_superpoly_mul_one he₁ hs₁₂_one) M
    refine ((he₂ M).sub hsub).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      EventuallyEq.rfl
    have hs1 : s₁ n ≠ 0 := frobScale_ne_zero hr αm hn
    have hs2 : s₂ n ≠ 0 := frobScale_ne_zero hr αp hn
    dsimp only [Pi.sub_apply, cLog]
    rw [baFrobLogAnsatzPos_apply]
    change (xPlus n - (s₂ n * borelRittNat (baFrobLogShiftCoeff a b r αp αm k) n +
        baFrobLogConst a b r αp αm k * baFrobAnsatz a b r αm n * Complex.log (n : ℂ))) / s₂ n -
      (xMinus n - baFrobAnsatz a b r αm n) / s₁ n *
        (baFrobLogConst a b r αp αm k * (s₁ n / s₂ n)) * Complex.log (n : ℂ) =
      (xPlus n - baFrobLogConst a b r αp αm k * xMinus n * Complex.log (n : ℂ)) / s₂ n -
        borelRittNat (baFrobLogShiftCoeff a b r αp αm k) n
    field_simp [hs1, hs2]
    ring
  exact hasAllOrders_add_superpoly_invNat
    (hasAllOrdersPoincareExpansion_borelRittNat (baFrobLogShiftCoeff a b r αp αm k)) hrem

/-- **Birkhoff–Adams theorem, resonant integer-difference logarithmic Frobenius regime (tail
basis)**: when $a_0 = -2 r$, $b_0 = r^2$ ($r \neq 0$), $a_1 r + b_1 = 0$, and the indicial roots
satisfy $\alpha_+ - \alpha_- = k$ for an integer $k \ge 1$, there exist a tail index $N$ and tail
solutions $x_-, x_+$ such that $x_-(n) / (r^n n^{\alpha_-})$ expands to all orders as
`baFrobCoeff a b r αm`, $(x_+(n) - c\,x_-(n)\log n) / (r^n n^{\alpha_+})$ expands to all orders as
`baFrobLogShiftCoeff a b r αp αm k` with $c = \mathrm{baFrobLogConst}$, $x_-(n) / x_+(n) \to 0$,
and $n\,W(x_-, x_+)(n + 1) / (x_-(n + 1)\,r^{n+1} (n + 1)^{\alpha_+}) \to r k$. -/
theorem exists_birkhoff_adams_frob_log_res {A B a b : ℕ → ℂ} {r αp αm : ℂ} {k : ℕ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b)
    (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hαp : baIndicial a b r αp = 0) (hαm : baIndicial a b r αm = 0)
    (hk : 1 ≤ k) (hdiff : αp - αm = (k : ℂ)) :
    ∃ (N : ℕ) (xMinus xPlus : ℕ → ℂ),
      IsOrderTwoSolFrom (-A) (-B) N xMinus ∧
      IsOrderTwoSolFrom (-A) (-B) N xPlus ∧
      (∀ n ≥ N, xMinus n ≠ 0 ∧ xPlus n ≠ 0 ∧ casoratian xMinus xPlus n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ xMinus n / (r ^ n * (n : ℂ) ^ αm)) (baFrobCoeff a b r αm) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ (xPlus n - baFrobLogConst a b r αp αm k * xMinus n * Complex.log (n : ℂ)) /
          (r ^ n * (n : ℂ) ^ αp)) (baFrobLogShiftCoeff a b r αp αm k) ∧
      Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
          (xMinus (n + 1) * (r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ αp)))
        atTop (𝓝 (r * (k : ℂ))) ∧
      Tendsto (fun n ↦ xMinus n / xPlus n) atTop (𝓝 0) := by
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hne : αp ≠ αm := fun heq ↦ hk_ne (by rw [← hdiff, heq, sub_self])
  have hfac := baIndicial_eq_mul_of_roots hαp hαm hne
  have hnr_m : ∀ m : ℕ, baIndicial a b r (αm - ((m + 1 : ℕ) : ℂ)) ≠ 0 := fun m ↦ by
    rw [hfac, show αm - ((m + 1 : ℕ) : ℂ) - αp = -(((k + m + 1 : ℕ) : ℂ)) by
        push_cast; linear_combination -hdiff,
      show αm - ((m + 1 : ℕ) : ℂ) - αm = -((m + 1 : ℕ) : ℂ) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr)
      (neg_ne_zero.mpr (nat_succ_ne_zero_complex (k + m))))
      (neg_ne_zero.mpr (nat_succ_ne_zero_complex m))
  let s₁ : ℕ → ℂ := fun n ↦ r ^ n * (n : ℂ) ^ αm
  let s₂ : ℕ → ℂ := fun n ↦ r ^ n * (n : ℂ) ^ αp
  let y₁ : ℕ → ℂ := baFrobAnsatz a b r αm
  let y₂ : ℕ → ℂ := baFrobLogAnsatzPos a b r αp αm k
  have hy₁_lim : Tendsto (fun n : ℕ ↦ y₁ n / s₁ n) atTop (𝓝 1) :=
    baFrobAnsatz_div_tendsto_one hr a b αm
  have hy₂_lim : Tendsto (fun n : ℕ ↦ y₂ n / s₂ n) atTop (𝓝 1) :=
    baFrobLogAnsatzPos_div_tendsto_one hr hk hdiff
  have hy₁_one := hy₁_lim.isBigO_one ℝ
  have hy₂_one := hy₂_lim.isBigO_one ℝ
  obtain ⟨D, hs₁₂, hs₂₁⟩ := frobScale_ratio_pow_bound hr αm αp
  have hW_y_raw := baFrobLogAnsatz_casoratian_tendsto (a := a) (b := b) hr hk hdiff
  have hW_y : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian y₁ y₂ (n + 1) /
      (s₁ (n + 1) * s₂ (n + 1))) atTop (𝓝 (r * (k : ℂ))) := by
    have hmul := hW_y_raw.mul (hy₁_lim.comp (tendsto_add_atTop_nat 1))
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (hy₁_lim.eventually_ne one_ne_zero),
      eventually_ge_atTop 1] with n h1 _
    have hs1 : s₁ (n + 1) ≠ 0 := frobScale_ne_zero hr αm (by omega)
    have hs2 : s₂ (n + 1) ≠ 0 := frobScale_ne_zero hr αp (by omega)
    have hy1n : baFrobAnsatz a b r αm (n + 1) ≠ 0 := fun h0 ↦
      h1 (by change baFrobAnsatz a b r αm (n + 1) / s₁ (n + 1) = 0; rw [h0, zero_div])
    dsimp only [Function.comp_def, y₁, y₂]
    change (n : ℂ) * casoratian (baFrobAnsatz a b r αm) (baFrobLogAnsatzPos a b r αp αm k)
          (n + 1) / (baFrobAnsatz a b r αm (n + 1) * s₂ (n + 1)) *
        (baFrobAnsatz a b r αm (n + 1) / s₁ (n + 1)) =
      (n : ℂ) * casoratian (baFrobAnsatz a b r αm) (baFrobLogAnsatzPos a b r αp αm k) (n + 1) /
        (s₁ (n + 1) * s₂ (n + 1))
    field_simp [hs1, hs2, hy1n]
  have hL : r * (k : ℂ) ≠ 0 := mul_ne_zero hr hk_ne
  obtain ⟨N₀, xMinus, xPlus, hsol₁, hsol₂, he₁, he₂⟩ := exists_frob_variation_pair
    (frobScale_eventually_ne_zero hr αm) (frobScale_eventually_ne_zero hr αp)
    (frobScale_div_succ_isBigO hr αm) (frobScale_div_succ_isBigO hr αp) hs₁₂ hs₂₁
    (isBigO_pow_mono (Nat.zero_le D) (by simpa only [pow_zero] using hy₁_one))
    (isBigO_pow_mono (Nat.zero_le D) (by simpa only [pow_zero] using hy₂_one)) hW_y hL
    (baFrobAnsatz_residual_isBigO ha0 hb0 hr hb1 hαm hnr_m hA hB)
    (baFrobLogAnsatzPos_residual_isBigO ha0 hb0 hr hb1 hfac hk hdiff hA hB)
  have hexp₁ := hasAllOrders_of_baFrobAnsatz_superpoly hr he₁
  have hexp₂ := hasAllOrders_frob_log_shift_of_superpoly hr hk hdiff he₁ he₂
  have hx₁_lim : Tendsto (fun n : ℕ ↦ xMinus n / s₁ n) atTop (𝓝 1) := by
    simpa [baFrobCoeff_zero] using tendsto_of_hasAllOrders_invNat hexp₁
  have hx₂_lim : Tendsto (fun n : ℕ ↦ xPlus n / s₂ n) atTop (𝓝 1) := by
    have he₂_zero : Tendsto (fun n : ℕ ↦ (xPlus n - y₂ n) / s₂ n) atTop (𝓝 0) :=
      (he₂ 1).trans_tendsto (by
        simpa only [Function.comp_def, pow_one] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hsum := hy₂_lim.add he₂_zero
    rw [add_zero] at hsum
    exact hsum.congr fun n ↦ by dsimp only [s₂]; ring
  have hW_x_scale : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
      (s₁ (n + 1) * s₂ (n + 1))) atTop (𝓝 (r * (k : ℂ))) :=
    casoratian_perturb_tendsto (D := 1) hW_y
      (isBigO_iff.mpr ⟨1, Eventually.of_forall fun _ ↦ by simp⟩)
      (frobScale_eventually_ne_zero hr αm) (frobScale_eventually_ne_zero hr αp)
      hy₁_one hy₂_one (frobScale_succ_div_isBigO hr αm) (frobScale_succ_div_isBigO hr αp) he₁ he₂
  have hW_x : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
      (xMinus (n + 1) * s₂ (n + 1))) atTop (𝓝 (r * (k : ℂ))) := by
    have hdiv := hW_x_scale.div (hx₁_lim.comp (tendsto_add_atTop_nat 1)) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (hx₁_lim.eventually_ne one_ne_zero),
      eventually_ge_atTop 1] with n h1 _
    have hs1 : s₁ (n + 1) ≠ 0 := frobScale_ne_zero hr αm (by omega)
    have hs2 : s₂ (n + 1) ≠ 0 := frobScale_ne_zero hr αp (by omega)
    have hx1n : xMinus (n + 1) ≠ 0 := fun h0 ↦ h1 (by simp [h0])
    simp only [Pi.div_apply, Function.comp_def]
    field_simp [hs1, hs2, hx1n]
  have hratio_zero : Tendsto (fun n ↦ xMinus n / xPlus n) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ (n : ℂ) ^ (αm - αp)) atTop (𝓝 0) :=
      tendsto_rpow_zero_of_re_neg (by
        rw [show αm - αp = -(k : ℂ) by linear_combination -hdiff, Complex.neg_re,
          Complex.natCast_re]
        exact neg_neg_of_pos (by exact_mod_cast hk))
    have hmul := (hx₁_lim.div hx₂_lim one_ne_zero).mul hpow0
    rw [div_one, one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hx₂_lim.eventually_ne one_ne_zero, eventually_ge_atTop 1] with n h2 hn
    have hs1 : s₁ n ≠ 0 := frobScale_ne_zero hr αm hn
    have hs2 : s₂ n ≠ 0 := frobScale_ne_zero hr αp hn
    have hx2n : xPlus n ≠ 0 := fun h0 ↦ h2 (by simp [h0])
    simp only [Pi.div_apply]
    rw [← frobScale_div_frobScale hr αm αp hn]
    change (xMinus n / s₁ n) / (xPlus n / s₂ n) * (s₁ n / s₂ n) = xMinus n / xPlus n
    field_simp [hs1, hs2, hx2n]
  obtain ⟨N, hsol₁', hsol₂', hnz⟩ := tail_nonvanishing_threshold hsol₁ hsol₂
    ((hx₁_lim.eventually_ne one_ne_zero).mono fun _ hn h0 ↦ hn (by simp [h0]))
    ((hx₂_lim.eventually_ne one_ne_zero).mono fun _ hn h0 ↦ hn (by simp [h0]))
    ((hW_x.eventually_ne hL).mono fun _ hn h0 ↦ hn (by simp [h0]))
  exact ⟨N, xMinus, xPlus, hsol₁', hsol₂', hnz, hexp₁, hexp₂, hW_x, hratio_zero⟩

/-- **Birkhoff–Adams theorem, resonant integer-difference logarithmic Frobenius regime (global
basis and unconditional minimality)**: under $B(n) \neq 0$ for all $n \in \mathbb{N}$, the
resonant Frobenius basis extends to global linearly independent solutions $x_-, x_+$ with
$W(x_-, x_+)(0) \neq 0$, and $x_-$ is unconditionally a minimal solution. -/
theorem exists_birkhoff_adams_frob_log_res_global {A B a b : ℕ → ℂ} {r αp αm : ℂ} {k : ℕ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b)
    (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hαp : baIndicial a b r αp = 0) (hαm : baIndicial a b r αm = 0)
    (hk : 1 ≤ k) (hdiff : αp - αm = (k : ℂ))
    (hB_nz : ∀ n : ℕ, B n ≠ 0) :
    ∃ (N : ℕ) (xMinus xPlus : ℕ → ℂ),
      IsOrderTwoSol (-A) (-B) xMinus ∧
      IsOrderTwoSol (-A) (-B) xPlus ∧
      casoratian xMinus xPlus 0 ≠ 0 ∧
      (∀ n ≥ N, xMinus n ≠ 0 ∧ xPlus n ≠ 0 ∧ casoratian xMinus xPlus n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ xMinus n / (r ^ n * (n : ℂ) ^ αm)) (baFrobCoeff a b r αm) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ (xPlus n - baFrobLogConst a b r αp αm k * xMinus n * Complex.log (n : ℂ)) /
          (r ^ n * (n : ℂ) ^ αp)) (baFrobLogShiftCoeff a b r αp αm k) ∧
      Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
          (xMinus (n + 1) * (r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ αp)))
        atTop (𝓝 (r * (k : ℂ))) ∧
      Tendsto (fun n ↦ xMinus n / xPlus n) atTop (𝓝 0) ∧
      IsMinimalSol (fun n ↦ -A n) (fun n ↦ -B n) xMinus := by
  obtain ⟨N, xM₀, xP₀, hsol₁₀, hsol₂₀, hnz₀, hexp₁₀, hexp₂₀, hW₀, hrat₀⟩ :=
    exists_birkhoff_adams_frob_log_res hA hB ha0 hb0 hr hb1 hαp hαm hk hdiff
  obtain ⟨xMinus, xPlus, hx₁, hx₂, hW0, hnz, hev₁, hev₂⟩ :=
    extend_frob_pair_global hB_nz hsol₁₀ hsol₂₀ hnz₀
  have hexp₁ : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ xMinus n / (r ^ n * (n : ℂ) ^ αm)) (baFrobCoeff a b r αm) :=
    hexp₁₀.congr_left (hev₁.symm.mono fun _ hn ↦ by dsimp only; rw [hn])
  have hexp₂ : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (xPlus n - baFrobLogConst a b r αp αm k * xMinus n * Complex.log (n : ℂ)) /
        (r ^ n * (n : ℂ) ^ αp)) (baFrobLogShiftCoeff a b r αp αm k) :=
    hexp₂₀.congr_left ((hev₁.symm.and hev₂.symm).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
  have hW : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
      (xMinus (n + 1) * (r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ αp))) atTop (𝓝 (r * (k : ℂ))) := by
    refine hW₀.congr' ?_
    filter_upwards [(casoratian_succ_eventuallyEq hev₁ hev₂).symm,
      (tendsto_add_atTop_nat 1).eventually hev₁.symm] with n hWn h1
    change casoratian xM₀ xP₀ (n + 1) = casoratian xMinus xPlus (n + 1) at hWn
    change xM₀ (n + 1) = xMinus (n + 1) at h1
    rw [hWn, h1]
  have hrat : Tendsto (fun n ↦ xMinus n / xPlus n) atTop (𝓝 0) :=
    hrat₀.congr' ((hev₁.symm.and hev₂.symm).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
  exact ⟨N, xMinus, xPlus, hx₁, hx₂, hW0, hnz, hexp₁, hexp₂, hW, hrat,
    isMinimalSol_of_tendsto_div_zero hx₁ hx₂ ⟨N, (hnz N le_rfl).1⟩
      ((eventually_ge_atTop N).mono fun n hn ↦ (hnz n hn).2.1) hrat⟩

end ResonantLogFrobenius

/-! ### 4. Regime 5: Equal Indicial-Root Logarithmic Frobenius Realizations -/

section EqualRootLogFrobenius

private lemma casoratian_frob_equal_tendsto {a b xMinus xPlus : ℕ → ℂ} {r α : ℂ} (hr : r ≠ 0)
    (hW_y : Tendsto (fun n : ℕ ↦ (n : ℂ) *
      casoratian (baFrobAnsatz a b r α) (baFrobEqualAnsatzPos a b r α) (n + 1) /
        ((r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ α) * (r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ α)))
      atTop (𝓝 r))
    (hx₁_lim : Tendsto (fun n : ℕ ↦ xMinus n / (r ^ n * (n : ℂ) ^ α)) atTop (𝓝 1))
    (he₁ : ∀ M : ℕ, (fun n : ℕ ↦ (xMinus n - baFrobAnsatz a b r α n) /
      (r ^ n * (n : ℂ) ^ α)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M))
    (he₂ : ∀ M : ℕ, (fun n : ℕ ↦ (xPlus n - baFrobEqualAnsatzPos a b r α n) /
      (r ^ n * (n : ℂ) ^ α)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M)) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
      (xMinus (n + 1) * xMinus (n + 1))) atTop (𝓝 r) := by
  let s : ℕ → ℂ := fun n ↦ r ^ n * (n : ℂ) ^ α
  let y₁ : ℕ → ℂ := baFrobAnsatz a b r α
  let y₂ : ℕ → ℂ := baFrobEqualAnsatzPos a b r α
  let s₂ : ℕ → ℂ := fun m ↦ s m * (m : ℂ)
  have hf_lim : Tendsto (borelRittNat (baFrobCoeff a b r α)) atTop (𝓝 1) := by
    simpa [baFrobCoeff_zero] using tendsto_borelRittNat_atTop (baFrobCoeff a b r α)
  have hg_lim : Tendsto (borelRittNat (baFrobEqualCoeff a b r α)) atTop (𝓝 0) := by
    simpa [baFrobEqualCoeff_zero] using tendsto_borelRittNat_atTop (baFrobEqualCoeff a b r α)
  have hy₁_one := (baFrobAnsatz_div_tendsto_one hr a b α).isBigO_one ℝ
  have hs₂_ev : ∀ᶠ m in atTop, s₂ m ≠ 0 :=
    (eventually_ge_atTop 1).mono fun m hm ↦ mul_ne_zero (frobScale_ne_zero hr α hm)
      (nat_ne_zero_complex hm)
  have hinv_one : (fun m : ℕ ↦ (m : ℂ)⁻¹) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun m hm ↦ by
      rw [norm_inv, Complex.norm_natCast, Real.norm_of_nonneg zero_le_one, mul_one]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hm)⟩
  have hy₂_s₂_one : (fun m : ℕ ↦ y₂ m / s₂ m) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have h1 := ((hf_lim.isBigO_one ℝ).mul isBigO_log_div_nat_one).congr_right fun _ ↦ one_mul _
    have h2 := ((hg_lim.isBigO_one ℝ).mul hinv_one).congr_right fun _ ↦ one_mul _
    refine (h1.add h2).congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_) EventuallyEq.rfl
    have hs : s m ≠ 0 := frobScale_ne_zero hr α hm
    have hmc := nat_ne_zero_complex hm
    dsimp only [Pi.add_apply, y₂, s₂]
    rw [baFrobEqualAnsatzPos_apply, baFrobAnsatz_apply]
    change borelRittNat (baFrobCoeff a b r α) m * (Complex.log (m : ℂ) / (m : ℂ)) +
        borelRittNat (baFrobEqualCoeff a b r α) m * (m : ℂ)⁻¹ =
      (s m * borelRittNat (baFrobCoeff a b r α) m * Complex.log (m : ℂ) +
        s m * borelRittNat (baFrobEqualCoeff a b r α) m) / (s m * (m : ℂ))
    field_simp [hs, hmc]
  have hs₂_succ_one : (fun m : ℕ ↦ s₂ (m + 1) / s₂ m) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hnat_rat : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) / (m : ℂ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      isBigO_iff.mpr ⟨2, (eventually_ge_atTop 1).mono fun m hm ↦ by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hm0 : (0 : ℝ) < (m : ℝ) := nat_pos_real hm
        rw [norm_div, Complex.norm_natCast, Complex.norm_natCast,
          Real.norm_of_nonneg zero_le_one, mul_one, div_le_iff₀ hm0]
        push_cast; linarith⟩
    refine ((frobScale_succ_div_isBigO hr α).mul hnat_rat |>.congr_right fun _ ↦ one_mul _).congr'
      ((eventually_ge_atTop 1).mono fun m hm ↦ ?_) EventuallyEq.rfl
    have hs : s m ≠ 0 := frobScale_ne_zero hr α hm
    have hmc := nat_ne_zero_complex hm
    dsimp only [s₂]
    change (s (m + 1) / s m) * (((m + 1 : ℕ) : ℂ) / (m : ℂ)) =
      (s (m + 1) * ((m + 1 : ℕ) : ℂ)) / (s m * (m : ℂ))
    field_simp [hs, hmc]
  have he₂_s₂ : ∀ M : ℕ, (fun m : ℕ ↦ (xPlus m - y₂ m) / s₂ m) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ)⁻¹) ^ M) := fun M ↦
    (isBigO_superpoly_mul_one he₂ hinv_one M).congr_left fun m ↦ by
      change (xPlus m - y₂ m) / s m * (m : ℂ)⁻¹ = (xPlus m - y₂ m) / (s m * (m : ℂ))
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv (s m) (m : ℂ), mul_assoc]
  let w : ℕ → ℂ := fun n ↦ (n : ℂ) * ((n + 1 : ℕ) : ℂ)
  have hw_pow2 : w =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
    isBigO_iff.mpr ⟨2, (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < (n : ℝ) := nat_pos_real hn
      simp only [w, norm_mul, Complex.norm_natCast, Real.norm_of_nonneg (pow_nonneg hn0.le 2)]
      push_cast; nlinarith⟩
  have hW_y_s₂ : Tendsto (fun n : ℕ ↦ w n * casoratian y₁ y₂ (n + 1) / (s (n + 1) * s₂ (n + 1)))
      atTop (𝓝 r) :=
    hW_y.congr fun n ↦ by
      have hn1 := nat_succ_ne_zero_complex n
      dsimp only [w, s₂, s, y₁, y₂]; field_simp [hn1]
  have hW_x_scale : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
      (s (n + 1) * s (n + 1))) atTop (𝓝 r) := by
    have hp := casoratian_perturb_tendsto hW_y_s₂ hw_pow2 (frobScale_eventually_ne_zero hr α)
      hs₂_ev hy₁_one hy₂_s₂_one (frobScale_succ_div_isBigO hr α) hs₂_succ_one he₁ he₂_s₂
    exact hp.congr fun n ↦ by
      have hn1 := nat_succ_ne_zero_complex n
      dsimp only [w, s₂]; field_simp [hn1]
  have hdiv := hW_x_scale.div ((hx₁_lim.comp (tendsto_add_atTop_nat 1)).mul
    (hx₁_lim.comp (tendsto_add_atTop_nat 1))) (by norm_num : (1 : ℂ) * 1 ≠ 0)
  rw [mul_one, div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hx₁_lim.eventually_ne one_ne_zero),
    eventually_ge_atTop 1] with n h1 _
  have hs1 : r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ α ≠ 0 := frobScale_ne_zero hr α (by omega)
  have hx1n : xMinus (n + 1) ≠ 0 := fun h0 ↦ h1 (by simp [h0])
  simp only [Pi.div_apply, Function.comp_def, s]
  field_simp [hs1, hx1n]

/-- **Birkhoff–Adams theorem, equal indicial-root logarithmic Frobenius regime (tail basis)**:
when $a_0 = -2 r$, $b_0 = r^2$ ($r \neq 0$), $a_1 r + b_1 = 0$, and the indicial quadratic factors
as `baIndicial a b r β = r ^ 2 * (β - α) ^ 2`, there exist a tail index $N$ and tail solutions
$x_-, x_+$ such that $x_-(n) / (r^n n^\alpha)$ expands to all orders as `baFrobCoeff a b r α`,
$(x_+(n) - x_-(n)\log n) / (r^n n^\alpha)$ expands to all orders as `baFrobEqualCoeff a b r α`,
$x_+(n) / (x_-(n)\log n) \to 1$, $x_-(n) / x_+(n) \to 0$, and
$n\,W(x_-, x_+)(n + 1) / x_-(n + 1)^2 \to r$. -/
theorem exists_birkhoff_adams_frob_equal {A B a b : ℕ → ℂ} {r α : ℂ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b)
    (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hfac : ∀ β : ℂ, baIndicial a b r β = r ^ 2 * (β - α) ^ 2) :
    ∃ (N : ℕ) (xMinus xPlus : ℕ → ℂ),
      IsOrderTwoSolFrom (-A) (-B) N xMinus ∧
      IsOrderTwoSolFrom (-A) (-B) N xPlus ∧
      (∀ n ≥ N, xMinus n ≠ 0 ∧ xPlus n ≠ 0 ∧ casoratian xMinus xPlus n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ xMinus n / (r ^ n * (n : ℂ) ^ α)) (baFrobCoeff a b r α) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ (xPlus n - xMinus n * Complex.log (n : ℂ)) / (r ^ n * (n : ℂ) ^ α))
          (baFrobEqualCoeff a b r α) ∧
      Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
          (xMinus (n + 1) * xMinus (n + 1))) atTop (𝓝 r) ∧
      Tendsto (fun n ↦ xPlus n / (xMinus n * Complex.log (n : ℂ))) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ xMinus n / xPlus n) atTop (𝓝 0) := by
  have hα : baIndicial a b r α = 0 := by simpa using hfac α
  have hnr : ∀ m : ℕ, baIndicial a b r (α - ((m + 1 : ℕ) : ℂ)) ≠ 0 := fun m ↦ by
    rw [hfac, show α - ((m + 1 : ℕ) : ℂ) - α = -((m + 1 : ℕ) : ℂ) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hr)
      (pow_ne_zero 2 (neg_ne_zero.mpr (nat_succ_ne_zero_complex m)))
  let s : ℕ → ℂ := fun n ↦ r ^ n * (n : ℂ) ^ α
  let y₁ : ℕ → ℂ := baFrobAnsatz a b r α
  let y₂ : ℕ → ℂ := baFrobEqualAnsatzPos a b r α
  have hf_lim : Tendsto (borelRittNat (baFrobCoeff a b r α)) atTop (𝓝 1) := by
    simpa [baFrobCoeff_zero] using tendsto_borelRittNat_atTop (baFrobCoeff a b r α)
  have hg_lim : Tendsto (borelRittNat (baFrobEqualCoeff a b r α)) atTop (𝓝 0) := by
    simpa [baFrobEqualCoeff_zero] using tendsto_borelRittNat_atTop (baFrobEqualCoeff a b r α)
  have hy₁_lim : Tendsto (fun n : ℕ ↦ y₁ n / s n) atTop (𝓝 1) :=
    baFrobAnsatz_div_tendsto_one hr a b α
  have hy₁_one := hy₁_lim.isBigO_one ℝ
  have hy₂_pow1 : (fun n : ℕ ↦ y₂ n / s n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 1) := by
    have h1 := ((hf_lim.isBigO_one ℝ).mul isBigO_log_nat_pow_one).congr_right fun _ ↦ one_mul _
    have h2 := isBigO_pow_mono (Nat.zero_le 1)
      (by simpa only [pow_zero] using hg_lim.isBigO_one ℝ)
    refine (h1.add h2).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) EventuallyEq.rfl
    have hs : s n ≠ 0 := frobScale_ne_zero hr α hn
    dsimp only [Pi.add_apply, y₂]
    rw [baFrobEqualAnsatzPos_apply, baFrobAnsatz_apply]
    change borelRittNat (baFrobCoeff a b r α) n * Complex.log (n : ℂ) +
        borelRittNat (baFrobEqualCoeff a b r α) n =
      (s n * borelRittNat (baFrobCoeff a b r α) n * Complex.log (n : ℂ) +
        s n * borelRittNat (baFrobEqualCoeff a b r α) n) / s n
    field_simp [hs]
  have hs_self_pow1 : (fun n : ℕ ↦ s n / s n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 1) :=
    isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hs : s n ≠ 0 := frobScale_ne_zero hr α hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_self hs, norm_one, pow_one, Real.norm_of_nonneg (nat_pos_real hn).le, one_mul]
      exact hn1⟩
  have hW_y_raw := baFrobEqualAnsatz_casoratian_tendsto (a := a) (b := b) (α := α) hr
  have hW_y : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian y₁ y₂ (n + 1) /
      (s (n + 1) * s (n + 1))) atTop (𝓝 r) := by
    have hmul := hW_y_raw.mul ((hy₁_lim.comp (tendsto_add_atTop_nat 1)).mul
      (hy₁_lim.comp (tendsto_add_atTop_nat 1)))
    rw [mul_one, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (hy₁_lim.eventually_ne one_ne_zero),
      eventually_ge_atTop 1] with n h1 _
    have hs1 : s (n + 1) ≠ 0 := frobScale_ne_zero hr α (by omega)
    have hy1n : baFrobAnsatz a b r α (n + 1) ≠ 0 := fun h0 ↦
      h1 (by change baFrobAnsatz a b r α (n + 1) / s (n + 1) = 0; rw [h0, zero_div])
    dsimp only [Function.comp_def, y₁, y₂]
    field_simp [hs1, hy1n]
  obtain ⟨N₀, xMinus, xPlus, hsol₁, hsol₂, he₁, he₂⟩ := exists_frob_variation_pair (D := 1)
    (frobScale_eventually_ne_zero hr α) (frobScale_eventually_ne_zero hr α)
    (frobScale_div_succ_isBigO hr α) (frobScale_div_succ_isBigO hr α) hs_self_pow1 hs_self_pow1
    (isBigO_pow_mono (Nat.zero_le 1) (by simpa only [pow_zero] using hy₁_one))
    hy₂_pow1 hW_y hr
    (baFrobAnsatz_residual_isBigO ha0 hb0 hr hb1 hα hnr hA hB)
    (baFrobEqualAnsatzPos_residual_isBigO ha0 hb0 hr hb1 hfac hA hB)
  have hexp₁ := hasAllOrders_of_baFrobAnsatz_superpoly hr he₁
  have hexp₂ : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (xPlus n - xMinus n * Complex.log (n : ℂ)) / s n)
      (baFrobEqualCoeff a b r α) := by
    have hrem : ∀ M : ℕ, (fun n : ℕ ↦ (xPlus n - xMinus n * Complex.log (n : ℂ)) / s n -
        borelRittNat (baFrobEqualCoeff a b r α) n) =O[atTop]
          (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := fun M ↦
      ((he₂ M).sub (isBigO_superpoly_mul_log he₁ M)).congr'
        ((eventually_ge_atTop 1).mono fun n hn ↦ by
          have hs : s n ≠ 0 := frobScale_ne_zero hr α hn
          dsimp only [Pi.sub_apply, y₂, y₁]
          rw [baFrobEqualAnsatzPos_apply]
          change (xPlus n - (baFrobAnsatz a b r α n * Complex.log (n : ℂ) +
              s n * borelRittNat (baFrobEqualCoeff a b r α) n)) / s n -
            (xMinus n - baFrobAnsatz a b r α n) / s n * Complex.log (n : ℂ) =
            (xPlus n - xMinus n * Complex.log (n : ℂ)) / s n -
              borelRittNat (baFrobEqualCoeff a b r α) n
          field_simp [hs]
          ring) EventuallyEq.rfl
    exact hasAllOrders_add_superpoly_invNat
      (hasAllOrdersPoincareExpansion_borelRittNat (baFrobEqualCoeff a b r α)) hrem
  have hx₁_lim : Tendsto (fun n : ℕ ↦ xMinus n / s n) atTop (𝓝 1) := by
    simpa [baFrobCoeff_zero] using tendsto_of_hasAllOrders_invNat hexp₁
  have hq₂_lim : Tendsto (fun n : ℕ ↦ (xPlus n - xMinus n * Complex.log (n : ℂ)) / s n)
      atTop (𝓝 0) := by
    simpa [baFrobEqualCoeff_zero] using tendsto_of_hasAllOrders_invNat hexp₂
  have hlog_ratio : Tendsto (fun n ↦ xPlus n / (xMinus n * Complex.log (n : ℂ))) atTop (𝓝 1) := by
    have htail : Tendsto (fun n : ℕ ↦ (1 : ℂ) +
        ((xPlus n - xMinus n * Complex.log (n : ℂ)) / s n) / (xMinus n / s n) *
          (Complex.log (n : ℂ))⁻¹) atTop (𝓝 1) := by
      simpa using ((hq₂_lim.div hx₁_lim one_ne_zero).mul tendsto_inv_log_nat_zero).const_add 1
    refine htail.congr' ?_
    filter_upwards [hx₁_lim.eventually_ne one_ne_zero, eventually_ge_atTop 2] with n h1 hn
    have hs : s n ≠ 0 := frobScale_ne_zero hr α (by omega)
    have hx1n : xMinus n ≠ 0 := fun h0 ↦ h1 (by simp [h0])
    have hlog_ne : Complex.log (n : ℂ) ≠ 0 := by
      rw [← Complex.natCast_log]
      exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
    field_simp [hs, hx1n, hlog_ne]
    ring
  have hratio_zero : Tendsto (fun n ↦ xMinus n / xPlus n) atTop (𝓝 0) := by
    have hmul := (hlog_ratio.inv₀ one_ne_zero).mul tendsto_inv_log_nat_zero
    rw [inv_one, one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hx₁_lim.eventually_ne one_ne_zero, hlog_ratio.eventually_ne one_ne_zero,
      eventually_ge_atTop 2] with n h1 hl hn
    have hx1n : xMinus n ≠ 0 := fun h0 ↦ h1 (by simp [h0])
    have hx2n : xPlus n ≠ 0 := fun h0 ↦ hl (by simp [h0])
    have hlog_ne : Complex.log (n : ℂ) ≠ 0 := by
      rw [← Complex.natCast_log]
      exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
    field_simp [hx1n, hx2n, hlog_ne]
  have hW_x := casoratian_frob_equal_tendsto hr hW_y hx₁_lim he₁ he₂
  obtain ⟨N, hsol₁', hsol₂', hnz⟩ := tail_nonvanishing_threshold hsol₁ hsol₂
    ((hx₁_lim.eventually_ne one_ne_zero).mono fun _ hn h0 ↦ hn (by simp [h0]))
    ((hlog_ratio.eventually_ne one_ne_zero).mono fun _ hn h0 ↦ hn (by simp [h0]))
    ((hW_x.eventually_ne hr).mono fun _ hn h0 ↦ hn (by simp [h0]))
  exact ⟨N, xMinus, xPlus, hsol₁', hsol₂', hnz, hexp₁, hexp₂, hW_x, hlog_ratio, hratio_zero⟩

/-- **Birkhoff–Adams theorem, equal indicial-root logarithmic Frobenius regime (global basis and
unconditional minimality)**: under $B(n) \neq 0$ for all $n \in \mathbb{N}$, the equal-root
Frobenius basis extends to global linearly independent solutions $x_-, x_+$ with
$W(x_-, x_+)(0) \neq 0$, and $x_-$ is unconditionally a minimal solution. -/
theorem exists_birkhoff_adams_frob_equal_global {A B a b : ℕ → ℂ} {r α : ℂ}
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b)
    (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hfac : ∀ β : ℂ, baIndicial a b r β = r ^ 2 * (β - α) ^ 2)
    (hB_nz : ∀ n : ℕ, B n ≠ 0) :
    ∃ (N : ℕ) (xMinus xPlus : ℕ → ℂ),
      IsOrderTwoSol (-A) (-B) xMinus ∧
      IsOrderTwoSol (-A) (-B) xPlus ∧
      casoratian xMinus xPlus 0 ≠ 0 ∧
      (∀ n ≥ N, xMinus n ≠ 0 ∧ xPlus n ≠ 0 ∧ casoratian xMinus xPlus n ≠ 0) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ xMinus n / (r ^ n * (n : ℂ) ^ α)) (baFrobCoeff a b r α) ∧
      HasAllOrdersPoincareExpansion atTop invNatScale
        (fun n ↦ (xPlus n - xMinus n * Complex.log (n : ℂ)) / (r ^ n * (n : ℂ) ^ α))
          (baFrobEqualCoeff a b r α) ∧
      Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
          (xMinus (n + 1) * xMinus (n + 1))) atTop (𝓝 r) ∧
      Tendsto (fun n ↦ xPlus n / (xMinus n * Complex.log (n : ℂ))) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ xMinus n / xPlus n) atTop (𝓝 0) ∧
      IsMinimalSol (fun n ↦ -A n) (fun n ↦ -B n) xMinus := by
  obtain ⟨N, xM₀, xP₀, hsol₁₀, hsol₂₀, hnz₀, hexp₁₀, hexp₂₀, hW₀, hlog₀, hrat₀⟩ :=
    exists_birkhoff_adams_frob_equal hA hB ha0 hb0 hr hb1 hfac
  obtain ⟨xMinus, xPlus, hx₁, hx₂, hW0, hnz, hev₁, hev₂⟩ :=
    extend_frob_pair_global hB_nz hsol₁₀ hsol₂₀ hnz₀
  have hexp₁ : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ xMinus n / (r ^ n * (n : ℂ) ^ α)) (baFrobCoeff a b r α) :=
    hexp₁₀.congr_left (hev₁.symm.mono fun _ hn ↦ by dsimp only; rw [hn])
  have hexp₂ : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n ↦ (xPlus n - xMinus n * Complex.log (n : ℂ)) / (r ^ n * (n : ℂ) ^ α))
        (baFrobEqualCoeff a b r α) :=
    hexp₂₀.congr_left ((hev₁.symm.and hev₂.symm).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
  have hW : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian xMinus xPlus (n + 1) /
      (xMinus (n + 1) * xMinus (n + 1))) atTop (𝓝 r) := by
    refine hW₀.congr' ?_
    filter_upwards [(casoratian_succ_eventuallyEq hev₁ hev₂).symm,
      (tendsto_add_atTop_nat 1).eventually hev₁.symm] with n hWn h1
    change casoratian xM₀ xP₀ (n + 1) = casoratian xMinus xPlus (n + 1) at hWn
    change xM₀ (n + 1) = xMinus (n + 1) at h1
    rw [hWn, h1]
  have hlog : Tendsto (fun n ↦ xPlus n / (xMinus n * Complex.log (n : ℂ))) atTop (𝓝 1) :=
    hlog₀.congr' ((hev₁.symm.and hev₂.symm).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
  have hrat : Tendsto (fun n ↦ xMinus n / xPlus n) atTop (𝓝 0) :=
    hrat₀.congr' ((hev₁.symm.and hev₂.symm).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
  exact ⟨N, xMinus, xPlus, hx₁, hx₂, hW0, hnz, hexp₁, hexp₂, hW, hlog, hrat,
    isMinimalSol_of_tendsto_div_zero hx₁ hx₂ ⟨N, (hnz N le_rfl).1⟩
      ((eventually_ge_atTop N).mono fun n hn ↦ (hnz n hn).2.1) hrat⟩

end EqualRootLogFrobenius

/-! ### 5. Non-Degenerate Rational-Coefficient Frobenius Witnesses -/

section ActiveWitnesses

private lemma tendsto_inv_nat_complex_zero : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private lemma hasAllOrdersPoincareExpansion_congr_coeff {f c₁ c₂ : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invNatScale f c₁) (hc : ∀ k, c₁ k = c₂ k) :
    HasAllOrdersPoincareExpansion atTop invNatScale f c₂ :=
  hasAllOrdersPoincareExpansion_iff.mpr fun N ↦
    (hasAllOrdersPoincareExpansion_iff.mp hf N).congr_coeff fun k _ ↦ hc k

private lemma hasAllOrdersPoincareExpansion_const_invNat (c : ℂ) :
    HasAllOrdersPoincareExpansion atTop invNatScale (fun _ : ℕ ↦ c)
      (fun k ↦ if k = 0 then c else 0) :=
  hasAllOrdersPoincareExpansion_iff.mpr fun N ↦ hasPoincareExpansion_iff.mpr <| by
    rcases N with _ | N
    · exact isBigO_iff.mpr ⟨‖c‖, Eventually.of_forall fun _ ↦ by simp [invNatScale_apply]⟩
    · refine (isBigO_zero (invNatScale (N + 1)) atTop).congr_left fun _ ↦ ?_
      rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp [invNatScale_apply]

private lemma hasAllOrdersPoincareExpansion_inv_nat_add (d : ℂ) :
    HasAllOrdersPoincareExpansion atTop invNatScale (fun n : ℕ ↦ ((n : ℂ) + d)⁻¹)
      (fun | 0 => 0 | k + 1 => (-d) ^ k) := by
  have hgeom : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n : ℕ ↦ (1 - (-d * (n : ℂ)⁻¹))⁻¹) (fun k ↦ (-d) ^ k) := by
    refine hasAllOrdersPoincareExpansion_iff.mpr fun N ↦ hasPoincareExpansion_iff.mpr ?_
    have hcomp : Tendsto (fun n : ℕ ↦ -d * (n : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_nat_complex_zero.const_mul (-d)
    have h0 := (hasPoincareExpansion_iff.mp
      (hasAllOrdersPoincareExpansion_iff.mp (hasAllOrdersPoincareExpansion_inv_one_sub (𝕜 := ℂ))
        N)).comp_tendsto hcomp
    have hrhs : (fun n : ℕ ↦ (-d * (n : ℂ)⁻¹) ^ N) =O[atTop] invNatScale N := by
      simpa only [Function.comp_def, mul_pow, invNatScale_apply] using
        (isBigO_refl (invNatScale N) atTop).const_mul_left ((-d) ^ N)
    refine (h0.trans hrhs).congr_left fun _ ↦ congrArg (_ - ·) <| sum_congr rfl fun k _ ↦ ?_
    simp only [invNatScale_apply, mul_pow, smul_eq_mul, mul_one, mul_comm ((-d) ^ k)]
  have hinv1 : HasAllOrdersPoincareExpansion atTop invNatScale (fun n : ℕ ↦ (n : ℂ)⁻¹)
      (fun k ↦ if k = 1 then 1 else 0) :=
    hasAllOrdersPoincareExpansion_iff.mpr fun N ↦ hasPoincareExpansion_iff.mpr <| by
      by_cases h1 : 1 < N
      · refine (isBigO_zero (invNatScale N) atTop).congr_left fun _ ↦ ?_
        rw [Finset.sum_eq_single 1 (fun k _ hk ↦ by simp [hk])
          (fun h ↦ absurd (mem_range.mpr h1) h)]
        simp [invNatScale_apply]
      · refine (isAsymptoticScale_invNatScale.isBigO_of_le (show N ≤ 1 by omega)).congr_left
          fun _ ↦ ?_
        rw [Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ 1 by have := mem_range.mp hk; omega]]
        simp [invNatScale_apply]
  have hmul : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n : ℕ ↦ (n : ℂ)⁻¹ * (1 - (-d * (n : ℂ)⁻¹))⁻¹)
      (fun s ↦ ∑ ij ∈ antidiagonal s, (if ij.1 = 1 then 1 else 0) * (-d) ^ ij.2) := by
    simpa only [invNatScale_def] using hinv1.mul_pow
      ((isLittleO_one_iff (F := ℂ)).mpr tendsto_inv_nat_complex_zero) hgeom
  refine hasAllOrdersPoincareExpansion_congr_coeff (hmul.congr_left ?_) ?_
  · obtain ⟨M, hM⟩ := exists_nat_gt ‖d‖
    filter_upwards [eventually_ge_atTop (max M 1)] with n hn
    have h1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnc := nat_ne_zero_complex h1
    have hnd : (n : ℂ) + d ≠ 0 := fun h0 ↦ by
      have hnorm : ‖(n : ℂ)‖ = ‖d‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
      rw [Complex.norm_natCast] at hnorm
      have hle : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
      linarith
    have h1d : 1 - (-d * (n : ℂ)⁻¹) ≠ 0 := fun h0 ↦
      hnd (by
        have := congrArg ((n : ℂ) * ·) h0
        simp only [mul_zero] at this
        rw [← this]; field_simp [hnc]; ring)
    change (n : ℂ)⁻¹ * (1 - (-d * (n : ℂ)⁻¹))⁻¹ = ((n : ℂ) + d)⁻¹
    field_simp [hnc, hnd, h1d]
    ring
  · intro s
    rcases s with _ | k
    · simp
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_eq_single 1 (fun i _ hi ↦ by simp [hi]) (by simp)]
      simp

/-- **Concrete equal-root Frobenius witness**: the rational-coefficient difference equation with
$A(n) = -(2 n + 3) / (n + 2)$ and $B(n) = (n + 1) / (n + 2)$ ($r = 1$, double indicial root
$\alpha = 0$) admits global linearly independent solutions $x_-, x_+$ such that $x_-$ is minimal
and $x_+(n) / (x_-(n)\log n) \to 1$. -/
theorem exists_frob_equal_harmonic_witness :
    let A : ℕ → ℂ := fun n ↦ -(2 * (n : ℂ) + 3) / ((n : ℂ) + 2)
    let B : ℕ → ℂ := fun n ↦ ((n : ℂ) + 1) / ((n : ℂ) + 2)
    ∃ (xMinus xPlus : ℕ → ℂ),
      IsOrderTwoSol (-A) (-B) xMinus ∧
      IsOrderTwoSol (-A) (-B) xPlus ∧
      casoratian xMinus xPlus 0 ≠ 0 ∧
      Tendsto (fun n ↦ xPlus n / (xMinus n * Complex.log (n : ℂ))) atTop (𝓝 1) ∧
      IsMinimalSol (fun n ↦ -A n) (fun n ↦ -B n) xMinus := by
  intro A B
  let a : ℕ → ℂ := fun | 0 => -2 | k + 1 => (-2 : ℂ) ^ k
  let b : ℕ → ℂ := fun | 0 => 1 | k + 1 => -((-2 : ℂ) ^ k)
  have hn2 : ∀ n : ℕ, (n : ℂ) + 2 ≠ 0 := fun n ↦ by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hA : HasAllOrdersPoincareExpansion atTop invNatScale A a :=
    hasAllOrdersPoincareExpansion_congr_coeff
      (((hasAllOrdersPoincareExpansion_const_invNat (-2)).add
        (hasAllOrdersPoincareExpansion_inv_nat_add 2)).congr_left
        (Eventually.of_forall fun n ↦ by dsimp only [Pi.add_apply, A]; field_simp [hn2 n]; ring))
      fun k ↦ by rcases k with _ | k <;> simp [a]
  have hB : HasAllOrdersPoincareExpansion atTop invNatScale B b :=
    hasAllOrdersPoincareExpansion_congr_coeff
      (((hasAllOrdersPoincareExpansion_const_invNat 1).sub
        (hasAllOrdersPoincareExpansion_inv_nat_add 2)).congr_left
        (Eventually.of_forall fun n ↦ by dsimp only [Pi.sub_apply, B]; field_simp [hn2 n]; ring))
      fun k ↦ by rcases k with _ | k <;> simp [b]
  have hfac : ∀ β : ℂ, baIndicial a b 1 β = (1 : ℂ) ^ 2 * (β - 0) ^ 2 := fun β ↦ by
    simp only [baIndicial_def, a, b]; ring
  have hB_nz : ∀ n : ℕ, B n ≠ 0 := fun n ↦
    div_ne_zero (by exact_mod_cast (by omega : n + 1 ≠ 0)) (hn2 n)
  obtain ⟨_, xMinus, xPlus, hx₁, hx₂, hW0, _, _, _, _, hlog, _, hmin⟩ :=
    exists_birkhoff_adams_frob_equal_global hA hB (by simp [a]) (by simp [b]) one_ne_zero
      (by simp [a, b]) hfac hB_nz
  exact ⟨xMinus, xPlus, hx₁, hx₂, hW0, hlog, hmin⟩

/-- **Concrete nonresonant Frobenius witness**: the rational-coefficient difference equation with
$A(n) = -2 + \frac{1}{2(n + 2)}$ and $B(n) = 1 - \frac{1}{2(n + 2)}$ ($r = 1$, indicial roots
$\alpha_1 = 0$ and $\alpha_2 = 1 / 2$) admits global linearly independent solutions $x_1, x_2$
with $x_1(n) \to 1$, $x_2(n) / n^{1/2} \to 1$, and $x_1$ minimal. -/
theorem exists_frob_nonres_half_witness :
    let A : ℕ → ℂ := fun n ↦ -2 + (2⁻¹ : ℂ) * ((n : ℂ) + 2)⁻¹
    let B : ℕ → ℂ := fun n ↦ 1 - (2⁻¹ : ℂ) * ((n : ℂ) + 2)⁻¹
    ∃ (x₁ x₂ : ℕ → ℂ),
      IsOrderTwoSol (-A) (-B) x₁ ∧
      IsOrderTwoSol (-A) (-B) x₂ ∧
      casoratian x₁ x₂ 0 ≠ 0 ∧
      Tendsto x₁ atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ x₂ n / (n : ℂ) ^ (2⁻¹ : ℂ)) atTop (𝓝 1) ∧
      IsMinimalSol (fun n ↦ -A n) (fun n ↦ -B n) x₁ := by
  intro A B
  let a : ℕ → ℂ := fun | 0 => -2 | k + 1 => (2⁻¹ : ℂ) * (-2 : ℂ) ^ k
  let b : ℕ → ℂ := fun | 0 => 1 | k + 1 => -((2⁻¹ : ℂ) * (-2 : ℂ) ^ k)
  have hn2 : ∀ n : ℕ, (n : ℂ) + 2 ≠ 0 := fun n ↦ by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hA : HasAllOrdersPoincareExpansion atTop invNatScale A a :=
    hasAllOrdersPoincareExpansion_congr_coeff
      ((hasAllOrdersPoincareExpansion_const_invNat (-2)).add
        ((hasAllOrdersPoincareExpansion_inv_nat_add 2).const_smul (2⁻¹ : ℂ)))
      fun k ↦ by rcases k with _ | k <;> simp [a, smul_eq_mul]
  have hB : HasAllOrdersPoincareExpansion atTop invNatScale B b :=
    hasAllOrdersPoincareExpansion_congr_coeff
      ((hasAllOrdersPoincareExpansion_const_invNat 1).sub
        ((hasAllOrdersPoincareExpansion_inv_nat_add 2).const_smul (2⁻¹ : ℂ)))
      fun k ↦ by rcases k with _ | k <;> simp [b, smul_eq_mul]
  have hα₁ : baIndicial a b 1 0 = 0 := by simp [baIndicial_def, a, b]
  have hα₂ : baIndicial a b 1 (2⁻¹ : ℂ) = 0 := by simp [baIndicial_def, a, b]; norm_num
  have hne : (0 : ℂ) ≠ (2⁻¹ : ℂ) := by norm_num
  have hnr₁ : ∀ m : ℕ, (0 : ℂ) - (2⁻¹ : ℂ) ≠ ((m + 1 : ℕ) : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.zero_re, Complex.inv_re, Complex.re_ofNat,
      Complex.normSq_ofNat, Complex.natCast_re] at hre
    linarith
  have hnr₂ : ∀ m : ℕ, (2⁻¹ : ℂ) - (0 : ℂ) ≠ ((m + 1 : ℕ) : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.zero_re, Complex.inv_re, Complex.re_ofNat,
      Complex.normSq_ofNat, Complex.natCast_re] at hre
    norm_num at hre
    linarith
  have hB_nz : ∀ n : ℕ, B n ≠ 0 := fun n ↦ by
    have hEq : B n = (2 * (n : ℂ) + 3) / (2 * ((n : ℂ) + 2)) := by
      dsimp only [B]; field_simp [hn2 n]; ring
    rw [hEq]
    exact div_ne_zero (by exact_mod_cast (by omega : 2 * n + 3 ≠ 0))
      (mul_ne_zero two_ne_zero (hn2 n))
  obtain ⟨_, x₁, x₂, hx₁, hx₂, hW0, _, hexp₁, hexp₂, _, hdom⟩ :=
    exists_birkhoff_adams_frob_nonres_global hA hB (by simp [a]) (by simp [b]) one_ne_zero
      (by simp [a, b]) hα₁ hα₂ hne hnr₁ hnr₂ hB_nz
  have hx₁_lim : Tendsto x₁ atTop (𝓝 1) := by
    have h := tendsto_of_hasAllOrders_invNat hexp₁
    simpa [baFrobCoeff_zero] using h
  have hx₂_lim : Tendsto (fun n : ℕ ↦ x₂ n / (n : ℂ) ^ (2⁻¹ : ℂ)) atTop (𝓝 1) := by
    have h := tendsto_of_hasAllOrders_invNat hexp₂
    simpa [baFrobCoeff_zero] using h
  have hre : (0 : ℂ).re < (2⁻¹ : ℂ).re := by norm_num
  exact ⟨x₁, x₂, hx₁, hx₂, hW0, hx₁_lim, hx₂_lim, (hdom hre).2⟩

/-- **Concrete resonant logarithmic Frobenius witness**: the rational-coefficient difference
equation with $A(n) = -2 + (n + 2)^{-1} - (n + 3)^{-1}$ and
$B(n) = 1 - (n + 2)^{-1} + (n + 3)^{-1}$ ($r = 1$, resonant indicial roots $\alpha_- = 0$ and
$\alpha_+ = 1$, $k = 1$, with nonzero logarithmic coupling `baFrobLogConst = 1`) admits global
linearly independent solutions $x_-, x_+$ with $x_-$ minimal and
$(x_+(n) - x_-(n)\log n) / n \to 1$. -/
theorem exists_frob_log_res_witness :
    let A : ℕ → ℂ := fun n ↦ -2 + ((n : ℂ) + 2)⁻¹ - ((n : ℂ) + 3)⁻¹
    let B : ℕ → ℂ := fun n ↦ 1 - ((n : ℂ) + 2)⁻¹ + ((n : ℂ) + 3)⁻¹
    ∃ (xMinus xPlus : ℕ → ℂ),
      IsOrderTwoSol (-A) (-B) xMinus ∧
      IsOrderTwoSol (-A) (-B) xPlus ∧
      casoratian xMinus xPlus 0 ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (xPlus n - xMinus n * Complex.log (n : ℂ)) / (n : ℂ)) atTop (𝓝 1) ∧
      IsMinimalSol (fun n ↦ -A n) (fun n ↦ -B n) xMinus := by
  intro A B
  let a : ℕ → ℂ := fun | 0 => -2 | k + 1 => (-2 : ℂ) ^ k - (-3 : ℂ) ^ k
  let b : ℕ → ℂ := fun | 0 => 1 | k + 1 => -((-2 : ℂ) ^ k) + (-3 : ℂ) ^ k
  have hn2 : ∀ n : ℕ, (n : ℂ) + 2 ≠ 0 := fun n ↦ by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hn3 : ∀ n : ℕ, (n : ℂ) + 3 ≠ 0 := fun n ↦ by exact_mod_cast (by omega : n + 3 ≠ 0)
  have hA : HasAllOrdersPoincareExpansion atTop invNatScale A a :=
    hasAllOrdersPoincareExpansion_congr_coeff
      (((hasAllOrdersPoincareExpansion_const_invNat (-2)).add
        (hasAllOrdersPoincareExpansion_inv_nat_add 2)).sub
        (hasAllOrdersPoincareExpansion_inv_nat_add 3))
      fun k ↦ by rcases k with _ | k <;> simp [a]
  have hB : HasAllOrdersPoincareExpansion atTop invNatScale B b :=
    hasAllOrdersPoincareExpansion_congr_coeff
      (((hasAllOrdersPoincareExpansion_const_invNat 1).sub
        (hasAllOrdersPoincareExpansion_inv_nat_add 2)).add
        (hasAllOrdersPoincareExpansion_inv_nat_add 3))
      fun k ↦ by rcases k with _ | k <;> simp [b]
  have hαp : baIndicial a b 1 1 = 0 := by simp [baIndicial_def, a, b]; norm_num
  have hαm : baIndicial a b 1 0 = 0 := by simp [baIndicial_def, a, b]; norm_num
  have hB_nz : ∀ n : ℕ, B n ≠ 0 := fun n ↦ by
    have hEq : B n = (((n : ℂ) + 2) * ((n : ℂ) + 3) - 1) / (((n : ℂ) + 2) * ((n : ℂ) + 3)) := by
      dsimp only [B]; field_simp [hn2 n, hn3 n]; ring
    rw [hEq]
    refine div_ne_zero ?_ (mul_ne_zero (hn2 n) (hn3 n))
    exact sub_ne_zero.mpr (by exact_mod_cast (by nlinarith : (n + 2) * (n + 3) ≠ 1))
  have hcLog : baFrobLogConst a b 1 1 0 1 = 1 := by
    simp [baFrobLogConst_def, baOpCoeff_def, sum_range_succ, genBinom_def, prod_range_succ,
      Nat.factorial, a, b]
    norm_num
  obtain ⟨_, xMinus, xPlus, hx₁, hx₂, hW0, _, _, hexp₂, _, _, hmin⟩ :=
    exists_birkhoff_adams_frob_log_res_global hA hB (by simp [a]) (by simp [b]) one_ne_zero
      (by simp [a, b]) hαp hαm (le_refl 1) (by norm_num) hB_nz
  have hlim₂ : Tendsto (fun n : ℕ ↦ (xPlus n - xMinus n * Complex.log (n : ℂ)) / (n : ℂ))
      atTop (𝓝 1) := by
    have h := tendsto_of_hasAllOrders_invNat hexp₂
    rw [hcLog, baFrobLogShiftCoeff_zero] at h
    exact h.congr fun _ ↦ by simp
  exact ⟨xMinus, xPlus, hx₁, hx₂, hW0, hlim₂, hmin⟩

end ActiveWitnesses

end DifferenceEquation
