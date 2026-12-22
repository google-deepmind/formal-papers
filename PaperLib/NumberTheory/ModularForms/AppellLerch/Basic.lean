module

public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta

/-!
# Kac–Wakimoto Level-$m$ Theta Series and Rank-$1$ Appell–Lerch Functions

Analytic foundations of Kac–Wakimoto level-$m$ theta series and rank-$1$ Appell–Lerch / mock
theta functions $\Phi_1^{(\sigma)[m,s]}$, $\Phi_2^{(\sigma)[m,s]}$, $\Phi^{(\sigma)[m,s]}$,
and $\Phi^{(\sigma)[m,s]\ast}$ on the Poincaré upper half-plane $\mathbb{H}$.

## Main declarations
- `PaperLib.UpperHalfPlane.kacWakimotoTheta`, `PaperLib.UpperHalfPlane.kacWakimotoAltTheta`:
  Kac–Wakimoto level-$m$ theta series with `_def`, summability (`0 < m`), `HasSum`, entire
  differentiability, and shift/reflection laws (`kacWakimotoTheta_add_two_mul`,
  `kacWakimotoAltTheta_add_two_mul`).
- `PaperLib.UpperHalfPlane.appellPhi1`, `PaperLib.UpperHalfPlane.appellPhi2`,
`PaperLib.UpperHalfPlane.appellPhi`, `PaperLib.UpperHalfPlane.appellPhiStar`: rank-$1$ Appell–Lerch
series with `_def`, $t$-factorization, swap symmetry (`appellPhi2_eq_appellPhi1_neg_swap`),
diagonal vanishing (`appellPhi_neg_self`, `appellPhi_one_zero_neg_self`), summability/`HasSum` (`0
< m`), denominator nonvanishing (`one_sub_exp_add_int_mul_ne_zero`), holomorphy off $\mathbb{Z}\tau
+ \mathbb{Z}$, and simple-pole limits (`appellPhi1_sub_pole_differentiableAt_zero`,
`tendsto_mul_appellPhi1_one_zero_nhdsNE_zero`,
`tendsto_jacobiOddTheta_mul_appellPhi1_one_zero_nhdsNE_zero`).
- `PaperLib.UpperHalfPlane.appellPhi_one_zero_add_one`,
  `PaperLib.UpperHalfPlane.appellPhi_one_zero_add_tau`,
  `PaperLib.UpperHalfPlane.appellPhi1_one_zero_add_half`,
  `PaperLib.UpperHalfPlane.appellPhi1_one_zero_sub_half`,
  `PaperLib.UpperHalfPlane.two_mul_appellPhiStar_neg_half_half`: periodicity, quasi-periodicity,
  half-period doubling, and $\tau / 2$ reduction identities.

## References
* Minoru Wakimoto, *A note on Appell's functions related to the denominators of affine Lie
  superalgebras $\widehat{sl}(2|1)$ and $\widehat{osp}(3|2)$*, arXiv:2305.08618 (2023) (source
  licensed under CC0 1.0). -/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Real UpperHalfPlane

namespace PaperLib.UpperHalfPlane

open _root_.UpperHalfPlane

/-! ### 1. Kac–Wakimoto Level-$m$ Theta Series -/

private def kacWakimotoTerm (σ : ℂ) (k m : ℝ) (τ : ℍ) (z : ℂ) (j : ℤ) : ℂ :=
  σ ^ j * cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) * z +
    2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ))

/-- The Kac–Wakimoto level-$m$ theta series $\theta_{k, m}(\tau, z)$. -/
@[expose] def kacWakimotoTheta (k m : ℝ) (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) * z +
    2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ))

/-- Definitional formula for `PaperLib.UpperHalfPlane.kacWakimotoTheta`. -/
theorem kacWakimotoTheta_def (k m : ℝ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta k m τ z =
      ∑' j : ℤ, cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) * z +
        2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) := rfl

/-- The alternating Kac–Wakimoto level-$m$ theta series $\theta_{k, m}^{(-)}(\tau, z)$. -/
@[expose] def kacWakimotoAltTheta (k m : ℝ) (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) * z +
      2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ))

/-- Definitional formula for `PaperLib.UpperHalfPlane.kacWakimotoAltTheta`. -/
theorem kacWakimotoAltTheta_def (k m : ℝ) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta k m τ z = ∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) * z +
        2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) := rfl

private lemma norm_exp_two_pi_I_mul_real (r : ℝ) (w : ℂ) :
    ‖cexp (2 * π * Complex.I * (r : ℂ) * w)‖ = Real.exp (-2 * π * r * w.im) := by
  rw [Complex.norm_exp, show 2 * π * Complex.I * (r : ℂ) * w =
    ((2 * π * r : ℝ) : ℂ) * (Complex.I * w) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.I_mul_re]; ring_nf

private lemma abs_mul_le_of_abs_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    -(a * b) ≤ A * B :=
  (le_abs_self _).trans <| by
    rw [abs_neg, abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)

private lemma exists_summable_bound_kacWakimotoTerm (σ : ℂ) (hσ : ‖σ‖ = 1) (k : ℝ) {m : ℝ}
    (hm : 0 < m) (τ : ℍ) (S : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ z : ℂ, |z.im| ≤ S → ∀ j : ℤ, ‖kacWakimotoTerm σ k m τ z j‖ ≤ u j := by
  set c := k / (2 * m); set T := 2 * m * τ.im
  set S' := m * (2 * |c| * τ.im + S); set C := Real.exp (2 * π * m * |c| * S)
  refine ⟨fun j ↦ C * Real.exp (-π * (T * (j : ℝ) ^ 2 - 2 * S' * |(j : ℝ)|)),
    by simpa only [pow_zero, one_mul, Int.cast_abs] using (summable_pow_mul_jacobiTheta₂_term_bound
      S' (mul_pos (mul_pos two_pos hm) τ.im_pos) 0).mul_left C, fun z hz j ↦ ?_⟩
  dsimp only [kacWakimotoTerm, C]
  rw [norm_mul, norm_zpow, hσ, one_zpow, one_mul,
    show 2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) * z +
        2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ) =
      2 * π * Complex.I * (((m * ((j : ℝ) + c) : ℝ) : ℂ)) * z +
        2 * π * Complex.I * (((m * ((j : ℝ) + c) ^ 2 : ℝ) : ℂ)) * (τ : ℂ) by push_cast [c]; ring,
    Complex.exp_add, norm_mul, norm_exp_two_pi_I_mul_real, norm_exp_two_pi_I_mul_real,
    ← Real.exp_add, ← Real.exp_add, coe_im]
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ 2 * π * m * (c ^ 2 * τ.im) := by positivity [Real.pi_pos, hm, τ.im_pos]
  have habs : |2 * c * τ.im + z.im| ≤ 2 * |c| * τ.im + S := (abs_add_le _ _).trans
    (add_le_add (by rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos τ.im_pos]) hz)
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add (abs_mul_le_of_abs_le (le_rfl : |c| ≤ _) hz)
    (abs_mul_le_of_abs_le habs (le_rfl : |(j : ℝ)| ≤ _))) (by positivity : 0 ≤ 2 * π * m)
  dsimp only [T, S']; linarith

private lemma summable_kacWakimotoTerm {σ : ℂ} (hσ : ‖σ‖ = 1) (k : ℝ) {m : ℝ} (hm : 0 < m)
    (τ : ℍ) (z : ℂ) : Summable (kacWakimotoTerm σ k m τ z) :=
  (exists_summable_bound_kacWakimotoTerm σ hσ k hm τ |z.im|).choose_spec.1.of_norm_bounded
    ((exists_summable_bound_kacWakimotoTerm σ hσ k hm τ |z.im|).choose_spec.2 z le_rfl)

private lemma differentiable_kacWakimotoTerm {σ : ℂ} (hσ : ‖σ‖ = 1) (k : ℝ) {m : ℝ} (hm : 0 < m)
    (τ : ℍ) : Differentiable ℂ (fun z ↦ ∑' j : ℤ, kacWakimotoTerm σ k m τ z j) := by
  intro z₀; set S := |z₀.im| + 1
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_kacWakimotoTerm σ hσ k hm τ S
  have hU : IsOpen {z : ℂ | |z.im| < S} :=
    (continuous_abs.comp Complex.continuous_im).isOpen_preimage _ isOpen_Iio
  exact (Complex.differentiableOn_tsum_of_summable_norm hu (fun j ↦ (by
    dsimp only [kacWakimotoTerm]; fun_prop :
      Differentiable ℂ (fun z ↦ kacWakimotoTerm σ k m τ z j)).differentiableOn)
    hU fun j z hz ↦ hle z (le_of_lt hz) j).differentiableAt
    (hU.mem_nhds (by simp only [mem_ofPred_eq, S]; linarith))

/-- Summability of the Kac–Wakimoto level-$m$ theta series for $m > 0$. -/
theorem summable_kacWakimotoTheta (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    Summable fun j : ℤ ↦ cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) /
      (2 * (m : ℂ))) * z + 2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) /
      (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) :=
  (summable_kacWakimotoTerm norm_one k hm τ z).congr fun j ↦ by simp [kacWakimotoTerm]

/-- Series convergence of `PaperLib.UpperHalfPlane.kacWakimotoTheta` for $m > 0$. -/
theorem hasSum_kacWakimotoTheta (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    HasSum (fun j : ℤ ↦ cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) /
      (2 * (m : ℂ))) * z + 2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) /
      (2 * (m : ℂ))) ^ 2 * (τ : ℂ))) (kacWakimotoTheta k m τ z) :=
  (summable_kacWakimotoTheta k hm τ z).hasSum

/-- Summability of the alternating Kac–Wakimoto level-$m$ theta series for $m > 0$. -/
theorem summable_kacWakimotoAltTheta (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    Summable fun j : ℤ ↦ (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) +
      (k : ℂ) / (2 * (m : ℂ))) * z + 2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) /
      (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) := summable_kacWakimotoTerm (by simp) k hm τ z

/-- Series convergence of `PaperLib.UpperHalfPlane.kacWakimotoAltTheta` for $m > 0$. -/
theorem hasSum_kacWakimotoAltTheta (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    HasSum (fun j : ℤ ↦ (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) +
      (k : ℂ) / (2 * (m : ℂ))) * z + 2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) /
      (2 * (m : ℂ))) ^ 2 * (τ : ℂ))) (kacWakimotoAltTheta k m τ z) :=
  (summable_kacWakimotoAltTheta k hm τ z).hasSum

/-- For $m > 0$ and $\tau \in \mathbb{H}$, `z ↦ kacWakimotoTheta k m τ z` is entire. -/
theorem differentiable_kacWakimotoTheta (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) :
    Differentiable ℂ (kacWakimotoTheta k m τ) := by
  rw [show kacWakimotoTheta k m τ = fun z ↦ ∑' j : ℤ, kacWakimotoTerm 1 k m τ z j from
    funext fun z ↦ by rw [kacWakimotoTheta_def]; exact tsum_congr fun j ↦ by simp [kacWakimotoTerm]]
  exact differentiable_kacWakimotoTerm norm_one k hm τ

/-- For $m > 0$ and $\tau \in \mathbb{H}$, `z ↦ kacWakimotoAltTheta k m τ z` is entire. -/
theorem differentiable_kacWakimotoAltTheta (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) :
    Differentiable ℂ (kacWakimotoAltTheta k m τ) := differentiable_kacWakimotoTerm (by simp) k hm τ

private lemma kacWakimoto_shift (k : ℝ) {m : ℝ} (hm : m ≠ 0) (j : ℤ) :
    (j : ℂ) + ((k + 2 * m : ℝ) : ℂ) / (2 * (m : ℂ)) =
      (((j + 1 : ℤ) : ℂ)) + (k : ℂ) / (2 * (m : ℂ)) := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm; push_cast; field_simp [hmC]; ring

/-- Shifting $k$ by $2m$ leaves `kacWakimotoTheta` invariant. -/
@[simp, grind =]
theorem kacWakimotoTheta_add_two_mul (k : ℝ) {m : ℝ} (hm : m ≠ 0) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (k + 2 * m) m τ z = kacWakimotoTheta k m τ z := by
  rw [kacWakimotoTheta_def, kacWakimotoTheta_def]
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  exact tsum_congr fun j ↦ by simp only [Equiv.coe_addRight, kacWakimoto_shift k hm j]

/-- Shifting $k$ by $2m$ negates `kacWakimotoAltTheta`. -/
@[simp, grind =]
theorem kacWakimotoAltTheta_add_two_mul (k : ℝ) {m : ℝ} (hm : m ≠ 0) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta (k + 2 * m) m τ z = -kacWakimotoAltTheta k m τ z := by
  rw [kacWakimotoAltTheta_def, kacWakimotoAltTheta_def, ← tsum_neg]
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hsign : -((-1 : ℂ) ^ (j + 1)) = (-1 : ℂ) ^ j := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  simp only [Equiv.coe_addRight, kacWakimoto_shift k hm j, ← neg_mul, hsign]

/-- Reflection symmetry $\theta_{-k, m}(\tau, -z) = \theta_{k, m}(\tau, z)$. -/
@[simp, grind =]
theorem kacWakimotoTheta_neg_neg (k m : ℝ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (-k) m τ (-z) = kacWakimotoTheta k m τ z := by
  rw [kacWakimotoTheta_def, kacWakimotoTheta_def, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun j ↦ by
    simp only [Equiv.neg_apply, Int.cast_neg, Complex.ofReal_neg]; congr 1; ring

/-- Reflection symmetry $\theta_{-k, m}^{(-)}(\tau, -z) = \theta_{k, m}^{(-)}(\tau, z)$. -/
@[simp, grind =]
theorem kacWakimotoAltTheta_neg_neg (k m : ℝ) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta (-k) m τ (-z) = kacWakimotoAltTheta k m τ z := by
  rw [kacWakimotoAltTheta_def, kacWakimotoAltTheta_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun j ↦ ?_; simp only [Equiv.neg_apply, Int.cast_neg, Complex.ofReal_neg]
  congr 1 <;> [rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]; (congr 1; ring)]

/-! ### 2. Rank-$1$ Appell–Lerch / Mock Theta Functions -/

/-- The `j`-th summand of the first rank-$1$ Appell–Lerch series $\Phi_1^{(\sigma)[m,s]}$. -/
@[expose] def appellPhi1Term (σ : ℂ) (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) : ℂ :=
  σ ^ j * (cexp (2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
    2 * π * Complex.I * (s : ℂ) * z₁) *
    cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * τ)) /
    (1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * τ))

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhi1Term`. -/
theorem appellPhi1Term_def (σ : ℂ) (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellPhi1Term σ m s τ z₁ z₂ j =
      σ ^ j * (cexp (2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
        2 * π * Complex.I * (s : ℂ) * z₁) *
        cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * τ)) /
        (1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * τ)) := rfl

/-- The `j`-th summand of the second rank-$1$ Appell–Lerch series $\Phi_2^{(\sigma)[m,s]}$. -/
@[expose] def appellPhi2Term (σ : ℂ) (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) : ℂ :=
  σ ^ j * (cexp (-2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) -
    2 * π * Complex.I * (s : ℂ) * z₂) *
    cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * τ)) /
    (1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * τ))

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhi2Term`. -/
theorem appellPhi2Term_def (σ : ℂ) (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellPhi2Term σ m s τ z₁ z₂ j =
      σ ^ j * (cexp (-2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) -
        2 * π * Complex.I * (s : ℂ) * z₂) *
        cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * τ)) /
        (1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * τ)) := rfl

/-- Termwise swap identity
`appellPhi2Term σ m s τ z₁ z₂ j = appellPhi1Term σ m s τ (-z₂) (-z₁) j`. -/
theorem appellPhi2Term_eq_appellPhi1Term (σ : ℂ) (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellPhi2Term σ m s τ z₁ z₂ j = appellPhi1Term σ m s τ (-z₂) (-z₁) j := by
  dsimp only [appellPhi2Term, appellPhi1Term]
  rw [show -2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) - 2 * π * Complex.I * (s : ℂ) * z₂ =
      2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (-z₂ + -z₁) + 2 * π * Complex.I * (s : ℂ) * (-z₂)
      by ring, show -2 * π * Complex.I * z₂ = 2 * π * Complex.I * (-z₂) by ring]

/-- Complex-argument first component $\Phi_1^{(\sigma)[m,s]}(\tau, z_1, z_2, t)$. -/
@[expose] def appellPhi1Series (σ : ℂ) (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  cexp (-2 * π * Complex.I * (m : ℂ) * t) * ∑' j : ℤ, appellPhi1Term σ m s τ z₁ z₂ j

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhi1Series`. -/
theorem appellPhi1Series_def (σ : ℂ) (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi1Series σ m s τ z₁ z₂ t =
      cexp (-2 * π * Complex.I * (m : ℂ) * t) * ∑' j : ℤ, appellPhi1Term σ m s τ z₁ z₂ j := rfl

/-- Complex-argument second component $\Phi_2^{(\sigma)[m,s]}(\tau, z_1, z_2, t)$. -/
@[expose] def appellPhi2Series (σ : ℂ) (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  cexp (-2 * π * Complex.I * (m : ℂ) * t) * ∑' j : ℤ, appellPhi2Term σ m s τ z₁ z₂ j

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhi2Series`. -/
theorem appellPhi2Series_def (σ : ℂ) (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi2Series σ m s τ z₁ z₂ t =
      cexp (-2 * π * Complex.I * (m : ℂ) * t) * ∑' j : ℤ, appellPhi2Term σ m s τ z₁ z₂ j := rfl

/-- Complex-argument difference Appell–Lerch function $\Phi^{(\sigma)[m,s]} = \Phi_1 - \Phi_2$. -/
@[expose] def appellPhiSeries (σ : ℂ) (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  appellPhi1Series σ m s τ z₁ z₂ t - appellPhi2Series σ m s τ z₁ z₂ t

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhiSeries`. -/
theorem appellPhiSeries_def (σ : ℂ) (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhiSeries σ m s τ z₁ z₂ t =
      appellPhi1Series σ m s τ z₁ z₂ t - appellPhi2Series σ m s τ z₁ z₂ t := rfl

/-- First component $\Phi_1^{(\sigma)[m,s]}(\tau, z_1, z_2, t)$ of the rank-$1$ Appell–Lerch
sum. -/
@[expose] def appellPhi1 (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) : ℂ :=
  appellPhi1Series σ m s (τ : ℂ) z₁ z₂ t

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhi1`. -/
theorem appellPhi1_def (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi1 σ m s τ z₁ z₂ t = cexp (-2 * π * Complex.I * (m : ℂ) * t) *
      ∑' j : ℤ, σ ^ j * (cexp (2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
        2 * π * Complex.I * (s : ℂ) * z₁) *
        cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
        (1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := rfl

/-- Second component $\Phi_2^{(\sigma)[m,s]}(\tau, z_1, z_2, t)$ of the rank-$1$ Appell–Lerch
sum. -/
@[expose] def appellPhi2 (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) : ℂ :=
  appellPhi2Series σ m s (τ : ℂ) z₁ z₂ t

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhi2`. -/
theorem appellPhi2_def (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi2 σ m s τ z₁ z₂ t = cexp (-2 * π * Complex.I * (m : ℂ) * t) *
      ∑' j : ℤ, σ ^ j * (cexp (-2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) -
        2 * π * Complex.I * (s : ℂ) * z₂) *
        cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
        (1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := rfl

/-- Difference Appell–Lerch function $\Phi^{(\sigma)[m,s]} = \Phi_1 - \Phi_2$. -/
@[expose] def appellPhi (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) : ℂ :=
  appellPhi1 σ m s τ z₁ z₂ t - appellPhi2 σ m s τ z₁ z₂ t

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhi`. -/
theorem appellPhi_def (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi σ m s τ z₁ z₂ t = appellPhi1 σ m s τ z₁ z₂ t - appellPhi2 σ m s τ z₁ z₂ t := rfl

/-- Bridge from `appellPhi1` to `appellPhi1Series`. -/
theorem appellPhi1_eq_series (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi1 σ m s τ z₁ z₂ t = appellPhi1Series σ m s (τ : ℂ) z₁ z₂ t := rfl

/-- Bridge from `appellPhi2` to `appellPhi2Series`. -/
theorem appellPhi2_eq_series (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi2 σ m s τ z₁ z₂ t = appellPhi2Series σ m s (τ : ℂ) z₁ z₂ t := rfl

/-- Bridge from `appellPhi` to `appellPhiSeries`. -/
theorem appellPhi_eq_series (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi σ m s τ z₁ z₂ t = appellPhiSeries σ m s (τ : ℂ) z₁ z₂ t := rfl

/-- Sum Appell–Lerch function $\Phi^{(\sigma)[m,s]\ast} = \Phi_1 + \Phi_2$. -/
@[expose] def appellPhiStar (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) : ℂ :=
  appellPhi1 σ m s τ z₁ z₂ t + appellPhi2 σ m s τ z₁ z₂ t

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhiStar`. -/
theorem appellPhiStar_def (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhiStar σ m s τ z₁ z₂ t = appellPhi1 σ m s τ z₁ z₂ t + appellPhi2 σ m s τ z₁ z₂ t := rfl

/-- Variable-swap symmetry for `appellPhi2Series`. -/
theorem appellPhi2Series_eq_appellPhi1Series_neg_swap (σ : ℂ) (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi2Series σ m s τ z₁ z₂ t = appellPhi1Series σ m s τ (-z₂) (-z₁) t := by
  rw [appellPhi2Series_def, appellPhi1Series_def]
  exact congrArg _ (tsum_congr fun j ↦ appellPhi2Term_eq_appellPhi1Term σ m s τ z₁ z₂ j)

/-- Variable-swap symmetry $\Phi_2(\tau, z_1, z_2, t) = \Phi_1(\tau, -z_2, -z_1, t)$. -/
theorem appellPhi2_eq_appellPhi1_neg_swap (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi2 σ m s τ z₁ z₂ t = appellPhi1 σ m s τ (-z₂) (-z₁) t :=
  appellPhi2Series_eq_appellPhi1Series_neg_swap σ m s (τ : ℂ) z₁ z₂ t

/-- Factoring out the $t$-dependence from `appellPhi1Series`. -/
theorem appellPhi1Series_t (σ : ℂ) (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi1Series σ m s τ z₁ z₂ t =
      cexp (-2 * π * Complex.I * (m : ℂ) * t) * appellPhi1Series σ m s τ z₁ z₂ 0 := by
  simp [appellPhi1Series_def]

/-- Factoring out the $t$-dependence from `appellPhi2Series`. -/
theorem appellPhi2Series_t (σ : ℂ) (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi2Series σ m s τ z₁ z₂ t =
      cexp (-2 * π * Complex.I * (m : ℂ) * t) * appellPhi2Series σ m s τ z₁ z₂ 0 := by
  simp [appellPhi2Series_def]

/-- Factoring out the $t$-dependence from `appellPhiSeries`. -/
theorem appellPhiSeries_t (σ : ℂ) (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhiSeries σ m s τ z₁ z₂ t =
      cexp (-2 * π * Complex.I * (m : ℂ) * t) * appellPhiSeries σ m s τ z₁ z₂ 0 := by
  rw [appellPhiSeries_def, appellPhiSeries_def, appellPhi1Series_t, appellPhi2Series_t, mul_sub]

/-- Factoring out the $t$-dependence from `appellPhi1`. -/
theorem appellPhi1_t (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi1 σ m s τ z₁ z₂ t = cexp (-2 * π * Complex.I * (m : ℂ) * t) *
      appellPhi1 σ m s τ z₁ z₂ 0 := appellPhi1Series_t σ m s (τ : ℂ) z₁ z₂ t

/-- Factoring out the $t$-dependence from `appellPhi2`. -/
theorem appellPhi2_t (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi2 σ m s τ z₁ z₂ t = cexp (-2 * π * Complex.I * (m : ℂ) * t) *
      appellPhi2 σ m s τ z₁ z₂ 0 := appellPhi2Series_t σ m s (τ : ℂ) z₁ z₂ t

/-- Factoring out the $t$-dependence from `appellPhi`. -/
theorem appellPhi_t (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi σ m s τ z₁ z₂ t = cexp (-2 * π * Complex.I * (m : ℂ) * t) *
      appellPhi σ m s τ z₁ z₂ 0 := appellPhiSeries_t σ m s (τ : ℂ) z₁ z₂ t

/-- Factoring out the $t$-dependence from `appellPhiStar`. -/
theorem appellPhiStar_t (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhiStar σ m s τ z₁ z₂ t =
      cexp (-2 * π * Complex.I * (m : ℂ) * t) * appellPhiStar σ m s τ z₁ z₂ 0 := by
  rw [appellPhiStar_def, appellPhiStar_def, appellPhi1_t, appellPhi2_t, mul_add]

/-- Vanishing of `appellPhiSeries` along the anti-diagonal $z_1 = -z_2$. -/
@[simp, grind =]
theorem appellPhiSeries_neg_self (σ : ℂ) (m s : ℝ) (τ z₂ t : ℂ) :
    appellPhiSeries σ m s τ (-z₂) z₂ t = 0 := by
  rw [appellPhiSeries_def, appellPhi2Series_eq_appellPhi1Series_neg_swap, neg_neg, sub_self]

/-- Vanishing of `appellPhi` along the anti-diagonal $z_1 = -z_2$. -/
@[simp, grind =]
theorem appellPhi_neg_self (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₂ t : ℂ) :
    appellPhi σ m s τ (-z₂) z₂ t = 0 := appellPhiSeries_neg_self σ m s (τ : ℂ) z₂ t

/-- Vanishing of $\Phi^{[1,0]}(\tau, -z_2, z_2, 0)$. -/
theorem appellPhi_one_zero_neg_self (τ : ℍ) (z₂ : ℂ) : appellPhi 1 1 0 τ (-z₂) z₂ 0 = 0 :=
  appellPhi_neg_self 1 1 0 τ z₂ 0

/-! ### 3. Denominator Nonvanishing and Series Convergence -/

/-- Nonvanishing of all denominators $1 - e^{2\pi i (z + j \tau)}$ is equivalent to
$z \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∀ j : ℤ, cexp (2 * π * Complex.I * (z + j * τ)) ≠ 1) ↔
      z ∉ (_root_.UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  have h2 : (2 : ℂ) * π * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · intro hz hmem
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hmem
    simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hz
    refine hz (-m) ?_
    rw [show ((m : ℂ) * τ + n) + ((-m : ℤ) : ℂ) * τ = (n : ℂ) by push_cast; ring,
      mul_comm (2 * π * Complex.I) (n : ℂ), Complex.exp_int_mul_two_pi_mul_I]
  · intro hz j hj
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hj
    have hzk : z + j * τ = k := mul_left_cancel₀ h2 (by simpa [mul_comm] using hk)
    refine hz (PeriodPair.mem_lattice.mpr ⟨-j, k, ?_⟩)
    simp only [periodPair_ω₁, periodPair_ω₂, mul_one, Int.cast_neg]
    rw [← hzk]; ring

/-- Nonvanishing of all denominators $1 - e^{2\pi i (-z + j \tau)}$ is equivalent to
nonvanishing of all denominators $1 - e^{2\pi i (z + j \tau)}$. -/
theorem forall_exp_two_pi_I_neg_add_mul_ne_one_iff (τ z : ℂ) :
    (∀ j : ℤ, cexp (2 * π * Complex.I * (-z + j * τ)) ≠ 1) ↔
      (∀ j : ℤ, cexp (2 * π * Complex.I * (z + j * τ)) ≠ 1) := by
  have heq (j : ℤ) :
      cexp (2 * π * Complex.I * (-z + j * τ)) =
        (cexp (2 * π * Complex.I * (z + (-j : ℤ) * τ)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  constructor <;> intro h j <;> have hj := h (-j)
  · rwa [heq (-j), neg_neg, inv_ne_one] at hj
  · rwa [heq j, inv_ne_one]

/-- Nonvanishing of all denominators $1 - e^{2\pi i (-z + j \tau)}$ is equivalent to
$z \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) :
    (∀ j : ℤ, cexp (2 * π * Complex.I * (-z + j * τ)) ≠ 1) ↔
      z ∉ (_root_.UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
  (forall_exp_two_pi_I_neg_add_mul_ne_one_iff τ z).trans
    (forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice hτ z)

/-- Away from $\mathbb{Z}\tau + \mathbb{Z}$, the denominators $1 - e^{2\pi i z} e^{2\pi i j \tau}$
never vanish. -/
theorem one_sub_exp_add_int_mul_ne_zero {τ : ℍ} {z : ℂ} (hz : z ∉ τ.periodPair.lattice) (j : ℤ) :
    1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) ≠ 0 := by
  have h := (forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice τ.im_pos z).mpr hz j
  rw [show 2 * π * Complex.I * (z + (j : ℂ) * (τ : ℂ)) =
      2 * π * Complex.I * z + 2 * π * Complex.I * (j : ℂ) * (τ : ℂ) by ring, Complex.exp_add] at h
  exact sub_ne_zero.mpr h.symm

private lemma exp_two_pi_I_add_half (z : ℂ) :
    cexp (2 * π * Complex.I * (z + 1 / 2)) = -cexp (2 * π * Complex.I * z) := by
  rw [show 2 * π * Complex.I * (z + 1 / 2) = 2 * π * Complex.I * z + π * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma one_add_exp_add_int_mul_ne_zero {τ : ℍ} {z₁ : ℂ}
    (hz₁' : z₁ + 1 / 2 ∉ τ.periodPair.lattice) (j : ℤ) :
    1 + cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) ≠ 0 := by
  simpa only [exp_two_pi_I_add_half, neg_mul, sub_neg_eq_add] using
    one_sub_exp_add_int_mul_ne_zero hz₁' j

/-- Summability of the Gaussian comparison majorant for Appell–Lerch series when $m > 0$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_appellGaussianBound {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (C S : ℝ) :
    Summable fun j : ℤ ↦ C * Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 - 2 * S * |j|)) := by
  have hT : 0 < 2 * m * τ.im := by positivity
  simpa only [pow_zero, one_mul, Int.cast_abs] using
    (summable_pow_mul_jacobiTheta₂_term_bound S hT 0).mul_left C

private lemma natAbs_cast_eq_abs (j : ℤ) : (j.natAbs : ℝ) = |(j : ℝ)| := by
  cases j with
  | ofNat n => simp
  | negSucc n => rw [Int.natAbs_negSucc, Int.cast_negSucc, abs_neg, abs_of_pos (by positivity)]

private lemma norm_zpow_le_exp_log_abs (σ : ℂ) (j : ℤ) :
    ‖σ ^ j‖ ≤ Real.exp (Real.log (max ‖σ‖ ‖σ‖⁻¹ + 1) * |(j : ℝ)|) := by
  set M := max ‖σ‖ ‖σ‖⁻¹ + 1; have hMpos : 0 < M := by positivity [norm_nonneg σ]
  have hpow : ‖σ ^ j‖ ≤ M ^ j.natAbs := by
    cases j with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, norm_pow, Int.natAbs_natCast]
                 exact pow_le_pow_left₀ (norm_nonneg σ)
                   ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) n
    | negSucc n =>
      rw [Int.negSucc_eq, zpow_neg, norm_inv, ← Nat.cast_succ, zpow_natCast, norm_pow,
        ← inv_pow, Int.natAbs_neg, Int.natAbs_natCast]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg σ))
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (n + 1)
  refine hpow.trans ?_; conv_lhs => rw [← Real.exp_log hMpos, ← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (by rw [mul_comm, natAbs_cast_eq_abs])

private lemma norm_exp_appellNum_le {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (α β s : ℝ) (hα : |α| = m) (hβ : |β| = |s|)
    {R₁ R₂ Rz : ℝ} {z₁ z₂ z : ℂ} (hz₁ : |z₁.im| ≤ R₁) (hz₂ : |z₂.im| ≤ R₂) (hz : |z.im| ≤ Rz)
    (j : ℤ) :
    ‖cexp (2 * π * Complex.I * (α * j * (z₁ + z₂) + β * z) +
        2 * π * Complex.I * (m * (j : ℂ) ^ 2 + s * j) * τ)‖ ≤
      Real.exp (2 * π * |s| * Rz) *
        Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
          2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  have him : (2 * π * Complex.I * (α * j * (z₁ + z₂) + β * z) +
        2 * π * Complex.I * (m * (j : ℂ) ^ 2 + s * j) * τ).re =
      -2 * π * (m * (j : ℝ) ^ 2 * τ.im + (α * (z₁.im + z₂.im) + s * τ.im) * j + β * z.im) := by
    rw [show 2 * π * Complex.I * (α * j * (z₁ + z₂) + β * z) +
          2 * π * Complex.I * (m * (j : ℂ) ^ 2 + s * j) * τ =
        ((2 * π * (α * j) : ℝ) : ℂ) * (Complex.I * (z₁ + z₂)) +
          ((2 * π * β : ℝ) : ℂ) * (Complex.I * z) +
          ((2 * π * (m * (j : ℝ) ^ 2 + s * j) : ℝ) : ℂ) * (Complex.I * τ) by push_cast; ring]
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.add_im]; ring
  rw [Complex.norm_exp, him, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hbz : -(β * z.im) ≤ |s| * Rz :=
    (neg_le_abs _).trans <| by rw [abs_mul, hβ]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have hmid : -((α * (z₁.im + z₂.im) + s * τ.im) * (j : ℝ)) ≤
      (m * (R₁ + R₂) + |s| * τ.im) * |(j : ℝ)| := by
    refine (neg_le_abs _).trans ?_; rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · rw [abs_mul, hα]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hz₁ hz₂)) hm.le
    · rw [abs_mul, abs_of_pos hτ]
  have hpi : 0 ≤ 2 * π := by positivity
  have h1 : -(m * (j : ℝ) ^ 2 * τ.im + (α * (z₁.im + z₂.im) + s * τ.im) * (j : ℝ) + β * z.im) ≤
      -(m * (j : ℝ) ^ 2 * τ.im) + (m * (R₁ + R₂) + |s| * τ.im) * |(j : ℝ)| + |s| * Rz := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hpi
  simpa only [Int.cast_abs] using by linarith

private lemma exists_summable_bound_appellPhi1_numer (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (S₁ S₂ : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ z₁ z₂ : ℂ, |z₁.im| ≤ S₁ → |z₂.im| ≤ S₂ → ∀ j : ℤ,
        ‖σ ^ j * (cexp (2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
          2 * π * Complex.I * (s : ℂ) * z₁) *
          cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * τ))‖ ≤
          u j := by
  set M := max ‖σ‖ ‖σ‖⁻¹ + 1; set T := 2 * m * τ.im
  set S' := m * (S₁ + S₂) + |s| * τ.im + Real.log M / (2 * π); set C := Real.exp (2 * π * |s| * S₁)
  refine ⟨fun j ↦ C * Real.exp (-π * (T * (j : ℝ) ^ 2 - 2 * S' * |(j : ℝ)|)),
    by simpa only [T, Int.cast_abs] using summable_appellGaussianBound hm hτ C S',
    fun z₁ z₂ hz₁ hz₂ j ↦ ?_⟩
  rw [norm_mul, ← Complex.exp_add, show 2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
    2 * π * Complex.I * (s : ℂ) * z₁ = 2 * π * Complex.I * (m * j * (z₁ + z₂) + s * z₁) by ring]
  refine (mul_le_mul (norm_zpow_le_exp_log_abs σ j)
    (norm_exp_appellNum_le hm hτ m s s (abs_of_pos hm) rfl hz₁ hz₂ hz₁ j)
    (norm_nonneg _) (by positivity)).trans ?_
  dsimp only [C, T, S', M]; rw [← mul_assoc, mul_comm _ (Real.exp (2 * π * |s| * S₁)), mul_assoc,
    ← Real.exp_add (Real.log (max ‖σ‖ ‖σ‖⁻¹ + 1) * |(j : ℝ)|)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  rw [show -π * (2 * m * τ.im * (j : ℝ) ^ 2 - 2 * (m * (S₁ + S₂) + |s| * τ.im +
      Real.log (max ‖σ‖ ‖σ‖⁻¹ + 1) / (2 * π)) * |(j : ℝ)|) = Real.log (max ‖σ‖ ‖σ‖⁻¹ + 1) *
      |(j : ℝ)| + (-π * (2 * m * τ.im * (j : ℝ) ^ 2 - 2 * (m * (S₁ + S₂) + |s| * τ.im) *
      |(j : ℝ)|)) by field_simp [hpi]; ring]
  simp [Int.cast_abs]

private lemma eventually_cofinite_nat_le_abs (N : ℕ) : ∀ᶠ j : ℤ in cofinite, (N : ℝ) ≤ |(j : ℝ)| :=
  have hfin : Set.Finite {j : ℤ | |(j : ℝ)| < (N : ℝ)} :=
    (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun j hj ↦ by
      simp only [mem_ofPred_eq, mem_Icc] at hj ⊢; exact abs_le.mp (by exact_mod_cast hj.le)
  by simpa only [eventually_cofinite, not_le] using hfin

private lemma abs_im_le_add_one_of_mem_ball {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ 1) :
    |z.im| ≤ |z₀.im| + 1 := by
  have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
  have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hadd := abs_add_le (z.im - z₀.im) z₀.im; rw [sub_add_cancel] at hadd; linarith

private lemma norm_exp_two_pi_I_mul_add_int (τ z₁ : ℂ) (j : ℤ) :
    ‖cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * τ)‖ =
      Real.exp (-2 * π * z₁.im - 2 * π * (j : ℝ) * τ.im) := by
  rw [show 2 * π * Complex.I * z₁ = 2 * π * Complex.I * ((1 : ℝ) : ℂ) * z₁ by simp,
    show 2 * π * Complex.I * (j : ℂ) * τ = 2 * π * Complex.I * (((j : ℝ) : ℂ)) * τ by simp,
    norm_mul, norm_exp_two_pi_I_mul_real, norm_exp_two_pi_I_mul_real, ← Real.exp_add]
  congr 1; ring

private lemma sub_le_norm_one_sub_exp_of_abs_le {τ : ℂ} (hτ : 0 < τ.im) {z₁ : ℂ} {S₁ ε : ℝ}
    (hz₁ : |z₁.im| ≤ S₁) {j : ℤ} (hj : (S₁ + ε / (2 * π)) / τ.im ≤ |(j : ℝ)|) :
    min (1 - Real.exp (-ε)) (Real.exp ε - 1) ≤
      ‖1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * τ)‖ := by
  set w := cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * τ)
  have hnorm := norm_exp_two_pi_I_mul_add_int τ z₁ j
  have hjτ : S₁ + ε / (2 * π) ≤ |(j : ℝ)| * τ.im := (div_le_iff₀ hτ).mp hj
  have h2pi_mul : 2 * π * (S₁ + ε / (2 * π)) = 2 * π * S₁ + ε := by
    have h2pi_ne : (2 * π : ℝ) ≠ 0 := by positivity
    field_simp [h2pi_ne]
  rcases le_or_gt 0 (j : ℝ) with hj0 | hj0
  · rw [abs_of_nonneg hj0] at hjτ
    have hw : ‖w‖ ≤ Real.exp (-ε) := by
      rw [hnorm]; exact Real.exp_le_exp.mpr
        (by have := (neg_le_abs z₁.im).trans hz₁; nlinarith [Real.pi_pos, h2pi_mul])
    exact (min_le_left _ _).trans <| (by rw [norm_one]; linarith :
      1 - Real.exp (-ε) ≤ ‖(1 : ℂ)‖ - ‖w‖).trans (norm_sub_norm_le _ _)
  · rw [abs_of_neg hj0] at hjτ
    have hw : Real.exp ε ≤ ‖w‖ := by
      rw [hnorm]; exact Real.exp_le_exp.mpr
        (by have := (le_abs_self z₁.im).trans hz₁; nlinarith [Real.pi_pos, h2pi_mul])
    exact (min_le_right _ _).trans <| (by rw [norm_one]; linarith :
      Real.exp ε - 1 ≤ ‖w‖ - ‖(1 : ℂ)‖).trans <| (norm_sub_norm_le _ _).trans (norm_sub_rev _ _).le

private lemma half_le_norm_one_sub_exp_of_ge {τ : ℂ} (hτ : 0 < τ.im) {z₁ : ℂ} {S₁ : ℝ}
    (hz₁ : |z₁.im| ≤ S₁) {j : ℤ} (hj : (S₁ + 1) / τ.im ≤ |(j : ℝ)|) :
    1 / 2 ≤ ‖1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * τ)‖ := by
  have hexp : (2 : ℝ) < Real.exp (2 * π) := by
    have h2pi : (1 : ℝ) < 2 * π := by linarith [Real.two_le_pi]
    linarith [Real.add_one_lt_exp (by positivity : (2 * π : ℝ) ≠ 0)]
  have h1 : 1 / 2 ≤ 1 - Real.exp (-(2 * π)) := by
    rw [Real.exp_neg]; linarith [inv_anti₀ two_pos hexp.le]
  exact (le_min h1 (by linarith)).trans
    (sub_le_norm_one_sub_exp_of_abs_le hτ hz₁ (by simpa [Real.pi_ne_zero] using hj))

private lemma norm_inv_pow_one_sub_exp_le {τ : ℂ} (k : ℕ) {w : ℂ} {j : ℤ}
    (h : 1 / 2 ≤ ‖1 - cexp (2 * π * Complex.I * w) *
      cexp (2 * π * Complex.I * (j : ℂ) * τ)‖) :
    ‖((1 - cexp (2 * π * Complex.I * (w + j * τ))) ^ k)⁻¹‖ ≤ (2 : ℝ) ^ k := by
  rw [norm_inv, norm_pow, ← inv_pow, ← one_div,
    show 2 * π * Complex.I * (w + j * τ) =
      2 * π * Complex.I * w + 2 * π * Complex.I * (j : ℂ) * τ by ring, Complex.exp_add]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [one_div_le (by linarith) (by norm_num)]; linarith

/-- Uniform Gaussian tail bound for `k`-th order pole Appell–Lerch summands (`σ = 1`) on
horizontal strips $|\mathrm{Im}\,z_1| \le R_1$, $|\mathrm{Im}\,z_2| \le R_2$. -/
theorem exists_nat_norm_div_pow_one_sub_exp1_le {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) (R₁ R₂ : ℝ) (k : ℕ) :
    ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → ∀ z₁ z₂ : ℂ, |z₁.im| ≤ R₁ → |z₂.im| ≤ R₂ →
      ‖cexp (2 * π * Complex.I * (m * j * (z₁ + z₂) + s * z₁) +
          2 * π * Complex.I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * Complex.I * (z₁ + j * τ))) ^ k‖ ≤
        (2 : ℝ) ^ k * Real.exp (2 * π * |s| * R₁) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((R₁ + 1) / τ.im)
  refine ⟨N, fun j hj z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  have hN_le : (R₁ + 1) / τ.im ≤ |(j : ℝ)| := hN.trans <| by
    rw [← natAbs_cast_eq_abs]; exact_mod_cast hj.le
  have hden := norm_inv_pow_one_sub_exp_le k (half_le_norm_one_sub_exp_of_ge hτ hz₁ hN_le)
  have hnum := norm_exp_appellNum_le hm hτ m s s (abs_of_pos hm) rfl hz₁ hz₂ hz₁ j
  rw [div_eq_mul_inv, norm_mul]
  calc ‖cexp _‖ * ‖((1 - cexp _) ^ k)⁻¹‖
      ≤ _ * (2 : ℝ) ^ k := mul_le_mul hnum hden (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Uniform Gaussian tail bound for `k`-th order pole second-component Appell–Lerch summands
(`σ = 1`) on horizontal strips $|\mathrm{Im}\,z_1| \le R_1$, $|\mathrm{Im}\,z_2| \le R_2$. -/
theorem exists_nat_norm_div_pow_one_sub_exp2_le {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) (R₁ R₂ : ℝ) (k : ℕ) :
    ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → ∀ z₁ z₂ : ℂ, |z₁.im| ≤ R₁ → |z₂.im| ≤ R₂ →
      ‖cexp (2 * π * Complex.I * (-m * j * (z₁ + z₂) - s * z₂) +
          2 * π * Complex.I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * Complex.I * (-z₂ + j * τ))) ^ k‖ ≤
        (2 : ℝ) ^ k * Real.exp (2 * π * |s| * R₂) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((R₂ + 1) / τ.im)
  refine ⟨N, fun j hj z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  have hN_le : (R₂ + 1) / τ.im ≤ |(j : ℝ)| := hN.trans <| by
    rw [← natAbs_cast_eq_abs]; exact_mod_cast hj.le
  have hden := norm_inv_pow_one_sub_exp_le k
    (half_le_norm_one_sub_exp_of_ge hτ (z₁ := -z₂) (by simpa using hz₂) hN_le)
  have hnum : ‖cexp (2 * π * Complex.I * (-m * j * (z₁ + z₂) - s * z₂) +
        2 * π * Complex.I * (m * (j : ℂ) ^ 2 + s * j) * τ)‖ ≤
      Real.exp (2 * π * |s| * R₂) *
        Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
          2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
    convert norm_exp_appellNum_le hm hτ (-m) (-s) s (by rw [abs_neg, abs_of_pos hm])
      (abs_neg s) hz₁ hz₂ hz₂ j using 3; push_cast; ring
  rw [div_eq_mul_inv, norm_mul]
  calc ‖cexp _‖ * ‖((1 - cexp _) ^ k)⁻¹‖
      ≤ _ * (2 : ℝ) ^ k := mul_le_mul hnum hden (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Summability of the summands in `PaperLib.UpperHalfPlane.appellPhi1Series` for $m > 0$
and $\mathrm{Im}\,\tau > 0$. -/
theorem summable_appellPhi1Series_term (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ : ℂ) :
    Summable fun j : ℤ ↦ appellPhi1Term σ m s τ z₁ z₂ j := by
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_appellPhi1_numer σ hm s hτ |z₁.im| |z₂.im|
  obtain ⟨N, hN⟩ := exists_nat_ge ((|z₁.im| + 1) / τ.im)
  refine (hu.mul_left 2).of_norm_bounded_eventually ((eventually_cofinite_nat_le_abs N).mono
    fun j hj ↦ ?_)
  have hden := half_le_norm_one_sub_exp_of_ge hτ (z₁ := z₁) (S₁ := |z₁.im|) le_rfl (hN.trans hj)
  have hnum := hle z₁ z₂ le_rfl le_rfl j
  rw [appellPhi1Term_def, norm_div]
  calc ‖σ ^ j * (cexp _ * cexp _)‖ / ‖1 - cexp (2 * π * Complex.I * z₁) * _‖
      ≤ u j / (1 / 2) := div_le_div₀ ((norm_nonneg _).trans hnum) hnum (by positivity) hden
    _ = 2 * u j := by ring

/-- Absolute summability of `appellPhi1Term` for $m > 0$ and $\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_appellPhi1Series_term (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ : ℂ) :
    Summable fun j : ℤ ↦ ‖appellPhi1Term σ m s τ z₁ z₂ j‖ :=
  (summable_appellPhi1Series_term σ hm s hτ z₁ z₂).norm

/-- Summability of the summands in `PaperLib.UpperHalfPlane.appellPhi2Series` for $m > 0$
and $\mathrm{Im}\,\tau > 0$. -/
theorem summable_appellPhi2Series_term (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ : ℂ) :
    Summable fun j : ℤ ↦ appellPhi2Term σ m s τ z₁ z₂ j :=
  (summable_appellPhi1Series_term σ hm s hτ (-z₂) (-z₁)).congr fun j ↦
    (appellPhi2Term_eq_appellPhi1Term σ m s τ z₁ z₂ j).symm

/-- Absolute summability of `appellPhi2Term` for $m > 0$ and $\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_appellPhi2Series_term (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ : ℂ) :
    Summable fun j : ℤ ↦ ‖appellPhi2Term σ m s τ z₁ z₂ j‖ :=
  (summable_appellPhi2Series_term σ hm s hτ z₁ z₂).norm

/-- Summability of the summands in `PaperLib.UpperHalfPlane.appellPhi1` for $m > 0$. -/
theorem summable_appellPhi1_term (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₁ z₂ : ℂ) :
    Summable fun j : ℤ ↦ σ ^ j * (cexp (2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
      2 * π * Complex.I * (s : ℂ) * z₁) *
      cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
      (1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) :=
  summable_appellPhi1Series_term σ hm s τ.im_pos z₁ z₂

/-- Series convergence of `PaperLib.UpperHalfPlane.appellPhi1` for $m > 0$. -/
theorem hasSum_appellPhi1 (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    HasSum (fun j : ℤ ↦ cexp (-2 * π * Complex.I * (m : ℂ) * t) *
      (σ ^ j * (cexp (2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
        2 * π * Complex.I * (s : ℂ) * z₁) *
        cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
        (1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))))
      (appellPhi1 σ m s τ z₁ z₂ t) := (summable_appellPhi1_term σ hm s τ z₁ z₂).hasSum.mul_left _

/-- Summability of the summands in `PaperLib.UpperHalfPlane.appellPhi2` for $m > 0$. -/
theorem summable_appellPhi2_term (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₁ z₂ : ℂ) :
    Summable fun j : ℤ ↦ σ ^ j * (cexp (-2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) -
      2 * π * Complex.I * (s : ℂ) * z₂) *
      cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
      (1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) :=
  summable_appellPhi2Series_term σ hm s τ.im_pos z₁ z₂

/-- Series convergence of `PaperLib.UpperHalfPlane.appellPhi2` for $m > 0$. -/
theorem hasSum_appellPhi2 (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    HasSum (fun j : ℤ ↦ cexp (-2 * π * Complex.I * (m : ℂ) * t) *
      (σ ^ j * (cexp (-2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) -
        2 * π * Complex.I * (s : ℂ) * z₂) *
        cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
        (1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))))
      (appellPhi2 σ m s τ z₁ z₂ t) := (summable_appellPhi2_term σ hm s τ z₁ z₂).hasSum.mul_left _

/-! ### 4. Holomorphy and Simple-Pole Behavior at $z_1 = 0$ -/

/-- Holomorphy of `z₁ ↦ appellPhi1 σ m s τ z₁ z₂ t` away from $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem differentiableOn_appellPhi1 (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₂ t : ℂ) :
    DifferentiableOn ℂ (fun z₁ ↦ appellPhi1 σ m s τ z₁ z₂ t) (τ.periodPair.lattice : Set ℂ)ᶜ := by
  intro z₀ hz₀; set S₁ := |z₀.im| + 1
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_appellPhi1_numer σ hm s τ.im_pos S₁ |z₂.im|
  obtain ⟨N, hN⟩ := exists_nat_ge ((S₁ + 1) / τ.im); let F := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let d : ℤ → ℂ → ℂ := fun j z ↦
    1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))
  have hd_ev : ∀ᶠ z in 𝓝 z₀, ∀ j ∈ F, ‖d j z₀‖ / 2 ≤ ‖d j z‖ := by
    rw [Finset.eventually_all]; intro j _
    exact ((by dsimp only [d]; fun_prop : Continuous (d j)).norm.continuousAt.eventually
      (isOpen_Ioi.mem_nhds (half_lt_self
        (norm_pos_iff.mpr (one_sub_exp_add_int_mul_ne_zero hz₀ j))))).mono fun _ h ↦ h.le
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp (hd_ev.and (Metric.ball_mem_nhds z₀ one_pos))
  let c := min (1 / 2) (F.inf' ⟨0, by simp [F]⟩ fun j ↦ ‖d j z₀‖ / 2)
  have hc_pos : 0 < c := lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun j _ ↦
    half_pos (norm_pos_iff.mpr (one_sub_exp_add_int_mul_ne_zero hz₀ j)))
  have hden_ge : ∀ z ∈ Metric.ball z₀ δ, ∀ j : ℤ, c ≤ ‖d j z‖ := fun z hz j ↦ by
    have hzb := hδball hz
    by_cases hjF : j ∈ F
    · exact (min_le_right _ _).trans ((Finset.inf'_le _ hjF).trans (hzb.1 j hjF))
    · have hjN : (N : ℝ) ≤ |(j : ℝ)| := by
        simp only [F, Finset.mem_Icc, not_and, not_le] at hjF
        rcases lt_or_ge j (-(N : ℤ)) with hjlt | hjge
        · rw [abs_of_neg (by exact_mod_cast (by omega : j < 0))]
          exact (by exact_mod_cast (by omega : (N : ℤ) < -j) : (N : ℝ) < -j).le
        · exact (by exact_mod_cast (hjF hjge).le : (N : ℝ) ≤ j).trans (le_abs_self _)
      exact (min_le_left _ _).trans (half_le_norm_one_sub_exp_of_ge τ.im_pos
        (abs_im_le_add_one_of_mem_ball hzb.2) (hN.trans hjN))
  have htsum_diff :
      DifferentiableOn ℂ (fun z₁ ↦ ∑' j : ℤ, appellPhi1Term σ m s (τ : ℂ) z₁ z₂ j)
        (Metric.ball z₀ δ) := Complex.differentiableOn_tsum_of_summable_norm (hu.mul_left c⁻¹)
    (fun j ↦ DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz' ↦
      norm_pos_iff.mp (lt_of_lt_of_le hc_pos (hden_ge z hz' j))) Metric.isOpen_ball fun j z hz ↦ by
      rw [appellPhi1Term, norm_div, div_eq_inv_mul]
      exact mul_le_mul (inv_anti₀ hc_pos (hden_ge z hz j))
        (hle z z₂ (abs_im_le_add_one_of_mem_ball (hδball hz).2) le_rfl j)
        (norm_nonneg _) (inv_nonneg.mpr hc_pos.le)
  exact ((htsum_diff.differentiableAt (Metric.ball_mem_nhds z₀ hδpos)).const_mul
    _).differentiableWithinAt

/-- Entire holomorphy of `z₁ ↦ appellPhi2 σ m s τ z₁ z₂ t` on $\mathbb{C}$ for $m > 0$. -/
theorem differentiable_appellPhi2 (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₂ t : ℂ) :
    Differentiable ℂ (fun z₁ ↦ appellPhi2 σ m s τ z₁ z₂ t) := by
  intro z₀; set S₁ := |z₀.im| + 1; set S₂ := |z₂.im|
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_appellPhi1_numer σ hm s τ.im_pos S₂ S₁
  let d : ℤ → ℂ := fun j ↦
    1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))
  let w : ℤ → ℝ := fun j ↦ if d j = 0 then 0 else ‖d j‖⁻¹
  have hu_nn (j : ℤ) : 0 ≤ u j :=
    (norm_nonneg _).trans (hle (-z₂) (-z₀) (by simp [S₂]) (by simp [S₁]) j)
  have hw_summ : Summable fun j ↦ w j * u j := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((S₂ + 1) / τ.im)
    refine (hu.mul_left 2).of_norm_bounded_eventually ((eventually_cofinite_nat_le_abs N).mono
      fun j hj ↦ ?_)
    have hden : 1 / 2 ≤ ‖d j‖ := by
      simpa only [show 2 * π * Complex.I * -z₂ = -2 * π * Complex.I * z₂ by ring] using
        half_le_norm_one_sub_exp_of_ge τ.im_pos (z₁ := -z₂) (S₁ := S₂) (by simp [S₂]) (hN.trans hj)
    have hwj : w j ≤ 2 := by
      dsimp only [w]; split_ifs
      · norm_num
      · exact (inv_anti₀ (by positivity) hden).trans_eq (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (by dsimp only [w]; split_ifs <;> positivity) (hu_nn j))]
    exact mul_le_mul_of_nonneg_right hwj (hu_nn j)
  have htsum_diff :
      DifferentiableOn ℂ (fun z₁ ↦ ∑' j : ℤ, appellPhi2Term σ m s (τ : ℂ) z₁ z₂ j)
        (Metric.ball z₀ 1) := Complex.differentiableOn_tsum_of_summable_norm hw_summ
    (fun j ↦ (by dsimp only [appellPhi2Term]; fun_prop :
      Differentiable ℂ (fun z₁ ↦ appellPhi2Term σ m s (τ : ℂ) z₁ z₂ j)).differentiableOn)
    Metric.isOpen_ball fun j z hz ↦ by
      rw [appellPhi2Term_eq_appellPhi1Term]; dsimp only [appellPhi1Term]
      rw [show 2 * π * Complex.I * (-z₂) = -2 * π * Complex.I * z₂ by ring, norm_div]
      change ‖_‖ / ‖d j‖ ≤ w j * u j; by_cases hd0 : d j = 0
      · simp only [hd0, norm_zero, div_zero, w, ↓reduceIte, zero_mul, le_refl]
      · simp only [w, hd0, ↓reduceIte, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hle (-z₂) (-z) (by simp [S₂])
          (by rw [Complex.neg_im, abs_neg]; exact abs_im_le_add_one_of_mem_ball hz) j)
          (inv_nonneg.mpr (norm_nonneg _))
  exact (htsum_diff.differentiableAt (Metric.ball_mem_nhds z₀ one_pos)).const_mul _

/-- Holomorphy of `z₁ ↦ appellPhi σ m s τ z₁ z₂ t` away from $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem differentiableOn_appellPhi (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₂ t : ℂ) :
    DifferentiableOn ℂ (fun z₁ ↦ appellPhi σ m s τ z₁ z₂ t) (τ.periodPair.lattice : Set ℂ)ᶜ :=
  (differentiableOn_appellPhi1 σ hm s τ z₂ t).sub
    (differentiable_appellPhi2 σ hm s τ z₂ t).differentiableOn

/-- Holomorphy of `z₁ ↦ appellPhiStar σ m s τ z₁ z₂ t` away from $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem differentiableOn_appellPhiStar (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₂ t : ℂ) :
    DifferentiableOn ℂ (fun z₁ ↦ appellPhiStar σ m s τ z₁ z₂ t) (τ.periodPair.lattice : Set ℂ)ᶜ :=
  (differentiableOn_appellPhi1 σ hm s τ z₂ t).add
    (differentiable_appellPhi2 σ hm s τ z₂ t).differentiableOn

private lemma appellPhi1_one_zero_eq_tsum (τ : ℍ) (z₁ z₂ : ℂ) :
    appellPhi1 1 1 0 τ z₁ z₂ 0 = ∑' j : ℤ, appellPhi1Term 1 1 0 (τ : ℂ) z₁ z₂ j := by
  simp [appellPhi1_def, appellPhi1Term]

private lemma summable_appellPhi1_one_zero (τ : ℍ) (z₁ z₂ : ℂ) :
    Summable (appellPhi1Term 1 1 0 (τ : ℂ) z₁ z₂) :=
  summable_appellPhi1Series_term 1 one_pos 0 τ.im_pos z₁ z₂

/-- Subtracting $(1 - e^{2\pi i z_1})^{-1}$ from `appellPhi1 1 1 0 τ z₁ z₂ 0` removes the pole
at $z_1 = 0$. -/
theorem appellPhi1_sub_pole_differentiableAt_zero (τ : ℍ) (z₂ : ℂ) :
    DifferentiableAt ℂ
      (fun z₁ ↦ appellPhi1 1 1 0 τ z₁ z₂ 0 - (1 - cexp (2 * π * Complex.I * z₁))⁻¹) 0 := by
  let f : ℤ → ℂ → ℂ := fun j z₁ ↦ if j = 0 then 0 else appellPhi1Term 1 1 0 (τ : ℂ) z₁ z₂ j
  rw [show (fun z₁ ↦ appellPhi1 1 1 0 τ z₁ z₂ 0 - (1 - cexp (2 * π * Complex.I * z₁))⁻¹) =
      fun z₁ ↦ ∑' j : ℤ, f j z₁ from funext fun z₁ ↦ by
    have hj0 : appellPhi1Term 1 1 0 (τ : ℂ) z₁ z₂ 0 =
        (1 - cexp (2 * π * Complex.I * z₁))⁻¹ := by
      simp [appellPhi1Term, one_div]
    rw [appellPhi1_one_zero_eq_tsum, ← ((summable_appellPhi1_one_zero τ z₁ z₂).hasSum.sub
      (hasSum_ite_eq (0 : ℤ) (1 - cexp (2 * π * Complex.I * z₁))⁻¹)).tsum_eq]
    exact tsum_congr fun j ↦ by by_cases hj : j = 0 <;> simp [f, hj, hj0]]
  set r := τ.im / 4; have hr : 0 < r := by positivity [τ.im_pos]
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_appellPhi1_numer 1 one_pos 0 τ.im_pos r |z₂.im|
  set ε := 3 / 2 * π * τ.im; set c := min (1 - Real.exp (-ε)) (Real.exp ε - 1)
  have hε : 0 < ε := by positivity [Real.pi_pos, τ.im_pos]
  have hc_pos : 0 < c := lt_min (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
  have hden_ge : ∀ z₁ ∈ Metric.ball (0 : ℂ) r, ∀ {j : ℤ}, j ≠ 0 →
      c ≤ ‖1 - cexp (2 * π * Complex.I * z₁) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))‖ := fun z₁ hz₁ j hj ↦
    sub_le_norm_one_sub_exp_of_abs_le τ.im_pos ((Complex.abs_im_le_norm z₁).trans
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz₁ : ‖z₁‖ < r).le)
      (by have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
          have h1 : (r + ε / (2 * π)) / (τ : ℂ).im = 1 := by
            dsimp only [r, ε]; rw [coe_im]; field_simp [Real.pi_ne_zero, τ.im_ne_zero]; ring
          linarith)
  have hdiff_ball : DifferentiableOn ℂ (fun z₁ ↦ ∑' j : ℤ, f j z₁) (Metric.ball (0 : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm (hu.mul_left c⁻¹)
      (fun j ↦ by by_cases hj : j = 0 <;> simp only [f, hj, ↓reduceIte]
                  · exact differentiableOn_const _
                  · exact DifferentiableOn.div (by fun_prop) (by fun_prop)
                      fun z₁ hz₁' ↦ norm_pos_iff.mp (lt_of_lt_of_le hc_pos (hden_ge z₁ hz₁' hj)))
      Metric.isOpen_ball fun j z₁ hz₁ ↦ by
        by_cases hj : j = 0 <;> simp only [f, hj, ↓reduceIte]
        · rw [norm_zero]; exact mul_nonneg (inv_nonneg.mpr hc_pos.le)
            ((norm_nonneg _).trans (hle 0 z₂ (by simp [hr.le]) le_rfl 0))
        · rw [appellPhi1Term, norm_div, div_eq_inv_mul]
          exact mul_le_mul (inv_anti₀ hc_pos (hden_ge z₁ hz₁ hj)) (hle z₁ z₂
            ((Complex.abs_im_le_norm z₁).trans
              (by simpa [Metric.mem_ball, dist_eq_norm] using hz₁ : ‖z₁‖ < r).le) le_rfl j)
            (norm_nonneg _) (inv_nonneg.mpr hc_pos.le)
  exact hdiff_ball.differentiableAt (Metric.ball_mem_nhds 0 hr)

/-- Simple-pole residue limit $\lim_{z_1 \to 0} z_1 \Phi_1^{[1,0]}(\tau, z_1, z_2, 0) =
-(2\pi i)^{-1}$. -/
theorem tendsto_mul_appellPhi1_one_zero_nhdsNE_zero (τ : ℍ) (z₂ : ℂ) :
    Tendsto (fun z₁ ↦ z₁ * appellPhi1 1 1 0 τ z₁ z₂ 0) (𝓝[≠] 0) (𝓝 (-(2 * π * Complex.I)⁻¹)) := by
  let g : ℂ → ℂ := fun z₁ ↦ 1 - cexp (2 * π * Complex.I * z₁)
  have hg : HasDerivAt g (-2 * π * Complex.I) 0 := by
    simpa [g] using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * Complex.I)).cexp.const_sub 1
  have hslope : Tendsto (fun z₁ ↦ z₁ * (g z₁)⁻¹) (𝓝[≠] 0) (𝓝 (-(2 * π * Complex.I)⁻¹)) := by
    have hinv := (hg.tendsto_slope).inv₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    rw [show (-2 * π * Complex.I)⁻¹ = -(2 * π * Complex.I)⁻¹ by rw [neg_mul, neg_mul, inv_neg]]
      at hinv
    refine hinv.congr fun z₁ ↦ ?_
    simp only [slope, g, sub_zero, vsub_eq_sub, smul_eq_mul, mul_zero, Complex.exp_zero, sub_self,
      inv_mul_eq_div]; rw [div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
  have hR_lim : Tendsto (fun z₁ ↦ z₁ * (appellPhi1 1 1 0 τ z₁ z₂ 0 - (g z₁)⁻¹)) (𝓝[≠] 0)
      (𝓝 0) := by
    have ht : ContinuousAt (fun z₁ ↦ z₁ * (appellPhi1 1 1 0 τ z₁ z₂ 0 - (g z₁)⁻¹)) 0 :=
      continuousAt_id.mul (appellPhi1_sub_pole_differentiableAt_zero τ z₂).continuousAt
    simpa using ht.tendsto.mono_left nhdsWithin_le_nhds
  simpa [mul_sub] using hslope.add hR_lim

private lemma tendsto_jacobiOddTheta_mul_of_tendsto_mul {τ : ℍ} {f : ℂ → ℂ} {L : ℂ}
    (hf : Tendsto (fun z₁ ↦ z₁ * f z₁) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun z₁ ↦ τ.jacobiOddTheta z₁ * f z₁) (𝓝[≠] 0)
      (𝓝 (L * deriv (τ.jacobiOddTheta) 0)) := by
  refine (hf.mul (differentiable_jacobiOddTheta τ 0).hasDerivAt.tendsto_slope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z₁ hz₁
  have hz₁' : z₁ ≠ 0 := hz₁
  simp only [slope, vsub_eq_sub, sub_zero, jacobiOddTheta_zero, smul_eq_mul]; field_simp [hz₁']

/-- Removable-singularity limit $\lim_{z_1 \to 0} \vartheta(\tau, z_1)
\Phi_1^{[1,0]}(\tau, z_1, z_2, 0) = -(2\pi i)^{-1} \vartheta'(\tau, 0)$. -/
theorem tendsto_jacobiOddTheta_mul_appellPhi1_one_zero_nhdsNE_zero (τ : ℍ) (z₂ : ℂ) :
    Tendsto (fun z₁ ↦ τ.jacobiOddTheta z₁ * appellPhi1 1 1 0 τ z₁ z₂ 0) (𝓝[≠] 0)
      (𝓝 (-(2 * π * Complex.I)⁻¹ * deriv (τ.jacobiOddTheta) 0)) :=
  tendsto_jacobiOddTheta_mul_of_tendsto_mul (tendsto_mul_appellPhi1_one_zero_nhdsNE_zero τ z₂)

/-- Simple-pole residue limit $\lim_{z_1 \to 0} z_1 \Phi^{[1,0]}(\tau, z_1, z_2, 0) =
-(2\pi i)^{-1}$. -/
theorem tendsto_mul_appellPhi_one_zero_nhdsNE_zero (τ : ℍ) (z₂ : ℂ) :
    Tendsto (fun z₁ ↦ z₁ * appellPhi 1 1 0 τ z₁ z₂ 0) (𝓝[≠] 0) (𝓝 (-(2 * π * Complex.I)⁻¹)) := by
  have h2 : Tendsto (fun z₁ ↦ z₁ * appellPhi2 1 1 0 τ z₁ z₂ 0) (𝓝[≠] 0) (𝓝 0) := by
    have ht : ContinuousAt (fun z₁ ↦ z₁ * appellPhi2 1 1 0 τ z₁ z₂ 0) 0 :=
      continuousAt_id.mul (differentiable_appellPhi2 1 one_pos 0 τ z₂ 0 0).continuousAt
    simpa using ht.tendsto.mono_left nhdsWithin_le_nhds
  simpa [appellPhi_def, mul_sub] using (tendsto_mul_appellPhi1_one_zero_nhdsNE_zero τ z₂).sub h2

/-- Removable-singularity limit $\lim_{z_1 \to 0} \vartheta(\tau, z_1)
\Phi^{[1,0]}(\tau, z_1, z_2, 0) = -(2\pi i)^{-1} \vartheta'(\tau, 0)$. -/
theorem tendsto_jacobiOddTheta_mul_appellPhi_one_zero_nhdsNE_zero (τ : ℍ) (z₂ : ℂ) :
    Tendsto (fun z₁ ↦ τ.jacobiOddTheta z₁ * appellPhi 1 1 0 τ z₁ z₂ 0) (𝓝[≠] 0)
      (𝓝 (-(2 * π * Complex.I)⁻¹ * deriv (τ.jacobiOddTheta) 0)) :=
  tendsto_jacobiOddTheta_mul_of_tendsto_mul (tendsto_mul_appellPhi_one_zero_nhdsNE_zero τ z₂)

/-! ### 5. Shift, Symmetry, Periodicity, and Quasi-Periodicity -/

private lemma div_one_sub_sub_mul_div {w a : ℂ} (hw : 1 - w ≠ 0) :
    a / (1 - w) - w * a / (1 - w) = a := by
  rw [← sub_div, show a - w * a = (1 - w) * a by ring, mul_div_cancel_left₀ _ hw]

private lemma exp_add_int_mul_two_pi_I (a : ℂ) (k : ℤ) :
    cexp (a + (k : ℂ) * (2 * π * Complex.I)) = cexp a := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma appell_diff_term {x y u v x' y' z : ℂ} (h1 : x' + y' = u + v + z) (h2 : x + y = z)
    (hne : cexp (u + v) ≠ 1) :
    cexp x * cexp y / (1 - cexp u * cexp v) -
      cexp x' * cexp y' / (1 - cexp u * cexp v) = cexp z := by
  rw [← Complex.exp_add u v, ← Complex.exp_add x y, ← Complex.exp_add x' y', h1, h2,
    show u + v + z = (u + v) + z by ring, Complex.exp_add (u + v) z]
  exact div_one_sub_sub_mul_div (sub_ne_zero.mpr hne.symm)

/-- Spectral step difference $\Phi^{[m,s]} - \Phi^{[m,s+1]}$ in terms of `kacWakimotoTheta`. -/
theorem appellPhiSeries_sub_add_one {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * Complex.I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * Complex.I * (-z₂ + j * τ)) ≠ 1) :
    appellPhiSeries 1 m s τ z₁ z₂ t - appellPhiSeries 1 m (s + 1) τ z₁ z₂ t =
      cexp (-2 * π * Complex.I * (m : ℂ) * t) *
        cexp (π * Complex.I * (s : ℂ) * (z₁ - z₂) -
          π * Complex.I * (s : ℂ) ^ 2 / (2 * (m : ℂ)) * τ) *
        (kacWakimotoTheta s m ⟨τ, hτ⟩ (z₁ + z₂) -
          kacWakimotoTheta (-s) m ⟨τ, hτ⟩ (z₁ + z₂)) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  rw [appellPhiSeries_t, appellPhiSeries_t 1 m (s + 1)]
  have hd₁ (j : ℤ) :
      appellPhi1Term 1 m s τ z₁ z₂ j - appellPhi1Term 1 m (s + 1) τ z₁ z₂ j =
        cexp (2 * π * Complex.I * (m * j * (z₁ + z₂) + s * z₁) +
          2 * π * Complex.I * (m * (j : ℂ) ^ 2 + s * j) * τ) := by
    simp only [appellPhi1Term_def, one_zpow, one_mul, Complex.ofReal_add, Complex.ofReal_one]
    exact appell_diff_term (by ring) (by ring) <| by
      simpa only [show 2 * π * Complex.I * z₁ + 2 * π * Complex.I * (j : ℂ) * τ =
        2 * π * Complex.I * (z₁ + j * τ) by ring] using hz₁ j
  have hd₂ (j : ℤ) :
      appellPhi2Term 1 m s τ z₁ z₂ j - appellPhi2Term 1 m (s + 1) τ z₁ z₂ j =
        cexp (2 * π * Complex.I * (-m * j * (z₁ + z₂) - s * z₂) +
          2 * π * Complex.I * (m * (j : ℂ) ^ 2 + s * j) * τ) := by
    simp only [appellPhi2Term_def, one_zpow, one_mul, Complex.ofReal_add, Complex.ofReal_one]
    exact appell_diff_term (by ring) (by ring) <| by
      simpa only [show -2 * π * Complex.I * z₂ + 2 * π * Complex.I * (j : ℂ) * τ =
        2 * π * Complex.I * (-z₂ + j * τ) by ring] using hz₂ j
  have hs₁ : appellPhi1Series 1 m s τ z₁ z₂ 0 - appellPhi1Series 1 m (s + 1) τ z₁ z₂ 0 =
      cexp (π * Complex.I * (s : ℂ) * (z₁ - z₂) -
          π * Complex.I * (s : ℂ) ^ 2 / (2 * (m : ℂ)) * τ) *
        kacWakimotoTheta s m ⟨τ, hτ⟩ (z₁ + z₂) := by
    simp only [appellPhi1Series_def, mul_zero, Complex.exp_zero, one_mul,
      ← (summable_appellPhi1Series_term 1 hm s hτ z₁ z₂).tsum_sub
        (summable_appellPhi1Series_term 1 hm (s + 1) hτ z₁ z₂), hd₁,
      kacWakimotoTheta_def, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [← Complex.exp_add]; congr 1; field_simp [hm0]; ring
  have hs₂ : appellPhi2Series 1 m s τ z₁ z₂ 0 - appellPhi2Series 1 m (s + 1) τ z₁ z₂ 0 =
      cexp (π * Complex.I * (s : ℂ) * (z₁ - z₂) -
          π * Complex.I * (s : ℂ) ^ 2 / (2 * (m : ℂ)) * τ) *
        kacWakimotoTheta (-s) m ⟨τ, hτ⟩ (z₁ + z₂) := by
    simp only [appellPhi2Series_def, mul_zero, Complex.exp_zero, one_mul,
      ← (summable_appellPhi2Series_term 1 hm s hτ z₁ z₂).tsum_sub
        (summable_appellPhi2Series_term 1 hm (s + 1) hτ z₁ z₂), hd₂,
      kacWakimotoTheta_def, ← tsum_mul_left]
    rw [← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun j ↦ by
      simp only [Equiv.neg_apply, Int.cast_neg, Complex.ofReal_neg]
      rw [← Complex.exp_add]; congr 1; field_simp [hm0]; ring
  rw [appellPhiSeries_def, appellPhiSeries_def]
  linear_combination cexp (-2 * π * Complex.I * (m : ℂ) * t) * (hs₁ - hs₂)

/-- Unit shift invariance in $s \in \mathbb{Z}$ for `appellPhiSeries 1 1`. -/
theorem appellPhiSeries_one_add_one {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * Complex.I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * Complex.I * (-z₂ + j * τ)) ≠ 1) :
    appellPhiSeries 1 1 ((n : ℝ) + 1) τ z₁ z₂ t = appellPhiSeries 1 1 n τ z₁ z₂ t := by
  have hsub := appellPhiSeries_sub_add_one one_pos (n : ℝ) hτ z₁ z₂ t hz₁ hz₂
  have hθ : kacWakimotoTheta (n : ℝ) 1 ⟨τ, hτ⟩ (z₁ + z₂) =
      kacWakimotoTheta (-(n : ℝ)) 1 ⟨τ, hτ⟩ (z₁ + z₂) := by
    rw [kacWakimotoTheta_def, kacWakimotoTheta_def]
    conv_rhs => rw [← (Equiv.addRight n).tsum_eq]
    refine tsum_congr fun j ↦ ?_; simp only [Equiv.coe_addRight]
    congr 2; · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hθ, sub_self, mul_zero] at hsub
  exact (sub_eq_zero.mp hsub).symm

/-- Integer shift invariance in $s \in \mathbb{Z}$ for `appellPhiSeries 1 1`. -/
theorem appellPhiSeries_one_int {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * Complex.I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * Complex.I * (-z₂ + j * τ)) ≠ 1) :
    appellPhiSeries 1 1 (n : ℝ) τ z₁ z₂ t = appellPhiSeries 1 1 0 τ z₁ z₂ t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => simpa using (appellPhiSeries_one_add_one hτ k z₁ z₂ t hz₁ hz₂).trans ih
  | pred k ih =>
    have hstep := appellPhiSeries_one_add_one hτ (-(k : ℤ) - 1) z₁ z₂ t hz₁ hz₂
    rw [show (((-(k : ℤ) - 1 : ℤ) : ℝ) + 1) = ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring] at hstep
    exact hstep.symm.trans (by simpa using ih)

/-- Periodicity of `appellPhi1Series` under $z_1 \mapsto z_1 + 1$ at $(m, s) = (1, 0)$. -/
@[simp, grind =]
theorem appellPhi1Series_one_zero_add_one_left (σ : ℂ) (τ z₁ z₂ t : ℂ) :
    appellPhi1Series σ 1 0 τ (z₁ + 1) z₂ t = appellPhi1Series σ 1 0 τ z₁ z₂ t := by
  rw [appellPhi1Series_def, appellPhi1Series_def]; congr 1; refine tsum_congr fun j ↦ ?_
  simp only [appellPhi1Term_def, Complex.ofReal_one, one_mul, mul_one, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero]
  rw [show 2 * π * Complex.I * (j : ℂ) * (z₁ + 1 + z₂) = 2 * π * Complex.I * (j : ℂ) * (z₁ + z₂) +
      (j : ℂ) * (2 * π * Complex.I) by ring, show 2 * π * Complex.I * (z₁ + 1) =
      2 * π * Complex.I * z₁ + ((1 : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    exp_add_int_mul_two_pi_I, exp_add_int_mul_two_pi_I]

/-- Periodicity of `appellPhi1Series` under $z_2 \mapsto z_2 + 1$ at $(m, s) = (1, 0)$. -/
@[simp, grind =]
theorem appellPhi1Series_one_zero_add_one_right (σ : ℂ) (τ z₁ z₂ t : ℂ) :
    appellPhi1Series σ 1 0 τ z₁ (z₂ + 1) t = appellPhi1Series σ 1 0 τ z₁ z₂ t := by
  rw [appellPhi1Series_def, appellPhi1Series_def]; congr 1; refine tsum_congr fun j ↦ ?_
  simp only [appellPhi1Term_def, Complex.ofReal_one, one_mul, mul_one, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero]
  rw [show 2 * π * Complex.I * (j : ℂ) * (z₁ + (z₂ + 1)) = 2 * π * Complex.I * (j : ℂ) * (z₁ + z₂) +
      (j : ℂ) * (2 * π * Complex.I) by ring, exp_add_int_mul_two_pi_I]

/-- Periodicity of `appellPhi2Series` under $z_1 \mapsto z_1 + 1$ at $(m, s) = (1, 0)$. -/
@[simp, grind =]
theorem appellPhi2Series_one_zero_add_one_left (σ : ℂ) (τ z₁ z₂ t : ℂ) :
    appellPhi2Series σ 1 0 τ (z₁ + 1) z₂ t = appellPhi2Series σ 1 0 τ z₁ z₂ t := by
  rw [appellPhi2Series_eq_appellPhi1Series_neg_swap, appellPhi2Series_eq_appellPhi1Series_neg_swap,
    show -(z₁ + 1) = -z₁ - 1 by ring]
  simpa only [sub_add_cancel] using
    (appellPhi1Series_one_zero_add_one_right σ τ (-z₂) (-z₁ - 1) t).symm

/-- Periodicity of `appellPhi2Series` under $z_2 \mapsto z_2 + 1$ at $(m, s) = (1, 0)$. -/
@[simp, grind =]
theorem appellPhi2Series_one_zero_add_one_right (σ : ℂ) (τ z₁ z₂ t : ℂ) :
    appellPhi2Series σ 1 0 τ z₁ (z₂ + 1) t = appellPhi2Series σ 1 0 τ z₁ z₂ t := by
  rw [appellPhi2Series_eq_appellPhi1Series_neg_swap, appellPhi2Series_eq_appellPhi1Series_neg_swap,
    show -(z₂ + 1) = -z₂ - 1 by ring]
  simpa only [sub_add_cancel] using
    (appellPhi1Series_one_zero_add_one_left σ τ (-z₂ - 1) (-z₁) t).symm

/-- Periodicity of `appellPhiSeries` under $z_1 \mapsto z_1 + 1$ at $(m, s) = (1, 0)$. -/
@[simp, grind =]
theorem appellPhiSeries_one_zero_add_one_left (σ : ℂ) (τ z₁ z₂ t : ℂ) :
    appellPhiSeries σ 1 0 τ (z₁ + 1) z₂ t = appellPhiSeries σ 1 0 τ z₁ z₂ t := by
  rw [appellPhiSeries_def, appellPhiSeries_def,
    appellPhi1Series_one_zero_add_one_left, appellPhi2Series_one_zero_add_one_left]

/-- Periodicity of `appellPhiSeries` under $z_2 \mapsto z_2 + 1$ at $(m, s) = (1, 0)$. -/
@[simp, grind =]
theorem appellPhiSeries_one_zero_add_one_right (σ : ℂ) (τ z₁ z₂ t : ℂ) :
    appellPhiSeries σ 1 0 τ z₁ (z₂ + 1) t = appellPhiSeries σ 1 0 τ z₁ z₂ t := by
  rw [appellPhiSeries_def, appellPhiSeries_def,
    appellPhi1Series_one_zero_add_one_right, appellPhi2Series_one_zero_add_one_right]

/-- Periodicity of `appellPhi1` under $z_1 \mapsto z_1 + 1$ at $(m, s) = (1, 0)$. -/
@[simp, grind =]
theorem appellPhi1_one_zero_add_one (σ : ℂ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi1 σ 1 0 τ (z₁ + 1) z₂ t = appellPhi1 σ 1 0 τ z₁ z₂ t :=
  appellPhi1Series_one_zero_add_one_left σ (τ : ℂ) z₁ z₂ t

/-- Periodicity of `appellPhi2` under $z_1 \mapsto z_1 + 1$ at $(m, s) = (1, 0)$. -/
@[simp, grind =]
theorem appellPhi2_one_zero_add_one (σ : ℂ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi2 σ 1 0 τ (z₁ + 1) z₂ t = appellPhi2 σ 1 0 τ z₁ z₂ t :=
  appellPhi2Series_one_zero_add_one_left σ (τ : ℂ) z₁ z₂ t

/-- Periodicity of $\Phi^{[1,0]}(\tau, z_1, z_2, 0)$ under $z_1 \mapsto z_1 + 1$. -/
@[simp, grind =]
theorem appellPhi_one_zero_add_one (τ : ℍ) (z₁ z₂ : ℂ) :
    appellPhi 1 1 0 τ (z₁ + 1) z₂ 0 = appellPhi 1 1 0 τ z₁ z₂ 0 :=
  appellPhiSeries_one_zero_add_one_left 1 (τ : ℂ) z₁ z₂ 0

/-- Swap symmetry of `appellPhiSeries 1 m 0` in $(z_1, z_2)$ away from poles. -/
theorem appellPhiSeries_zero_swap {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * Complex.I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * Complex.I * (-z₂ + j * τ)) ≠ 1) :
    appellPhiSeries 1 m 0 τ z₂ z₁ t = appellPhiSeries 1 m 0 τ z₁ z₂ t := by
  have hz₂' : ∀ j : ℤ, cexp (2 * π * Complex.I * (z₂ + j * τ)) ≠ 1 :=
    (forall_exp_two_pi_I_neg_add_mul_ne_one_iff τ z₂).mp hz₂
  rw [appellPhiSeries_t, appellPhiSeries_t 1 m 0 τ z₁]; congr 1
  have hsum_pair (a b : ℂ) (ha : ∀ j : ℤ, cexp (2 * π * Complex.I * (a + j * τ)) ≠ 1) :
      appellPhi1Series 1 m 0 τ a b 0 + appellPhi2Series 1 m 0 τ b a 0 =
        ∑' j : ℤ, cexp (2 * π * Complex.I * (m * j * (a + b)) +
          2 * π * Complex.I * (m * (j : ℂ) ^ 2) * τ) := by
    simp only [appellPhi1Series_def, appellPhi2Series_def, mul_zero, Complex.exp_zero, one_mul]
    rw [← (Equiv.neg ℤ).tsum_eq (fun j ↦ appellPhi2Term 1 m 0 τ b a j)]
    have hs2 : Summable fun j : ℤ ↦ appellPhi2Term 1 m 0 τ b a ((Equiv.neg ℤ) j) :=
      (Equiv.neg ℤ).summable_iff.mpr (summable_appellPhi2Series_term 1 hm 0 hτ b a)
    rw [← (summable_appellPhi1Series_term 1 hm 0 hτ a b).tsum_add hs2]
    refine tsum_congr fun j ↦ ?_
    simp only [Equiv.neg_apply, appellPhi1Term_def, appellPhi2Term_def, one_zpow, one_mul,
      Complex.ofReal_zero, mul_zero, zero_mul, add_zero, sub_zero, Int.cast_neg, neg_mul, neg_sq,
      ← Complex.exp_add]
    set w := cexp (2 * π * Complex.I * (a + j * τ))
    have hw0 : w ≠ 0 := Complex.exp_ne_zero _
    have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr (ha j).symm
    have hw_eq : cexp (2 * π * Complex.I * a + 2 * π * Complex.I * (j : ℂ) * τ) = w := by
      dsimp only [w]; congr 1; ring
    have hwinv : cexp (-(2 * π * Complex.I * a) + 2 * π * Complex.I * -(j : ℂ) * τ) = w⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hw_eq, hwinv,
      show 2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (a + b) +
        2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2) * τ =
        2 * π * Complex.I * (m * j * (a + b)) + 2 * π * Complex.I * (m * (j : ℂ) ^ 2) * τ by ring,
      show -(2 * π * Complex.I * (m : ℂ) * -(j : ℂ) * (b + a)) +
        2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2) * τ =
        2 * π * Complex.I * (m * j * (a + b)) + 2 * π * Complex.I * (m * (j : ℂ) ^ 2) * τ by ring,
      show 1 - w⁻¹ = -(1 - w) * w⁻¹ by field_simp [hw0]; ring]
    field_simp [hw0, hw1]; ring
  have h1 := hsum_pair z₁ z₂ hz₁; have h2 := hsum_pair z₂ z₁ hz₂'
  have hsym : (∑' j : ℤ, cexp (2 * π * Complex.I * (m * j * (z₂ + z₁)) +
        2 * π * Complex.I * (m * (j : ℂ) ^ 2) * τ)) =
      ∑' j : ℤ, cexp (2 * π * Complex.I * (m * j * (z₁ + z₂)) +
        2 * π * Complex.I * (m * (j : ℂ) ^ 2) * τ) := tsum_congr fun j ↦ by congr 2; ring
  rw [hsym] at h2; rw [appellPhiSeries_def, appellPhiSeries_def]; linear_combination h2 - h1

/-- Negation identity for `appellPhi1Series` at `s = 0`. -/
theorem appellPhi1Series_zero_neg_pair (σ : ℂ) (m : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi1Series σ m 0 τ (-z₁) (-z₂) t = appellPhi2Series σ m 0 τ z₂ z₁ t := by
  rw [appellPhi1Series_def, appellPhi2Series_def]; congr 1; refine tsum_congr fun j ↦ ?_
  simp only [appellPhi1Term_def, appellPhi2Term_def, Complex.ofReal_zero, mul_zero, zero_mul,
    add_zero, sub_zero]
  congr 1; · congr 1; · congr 1; congr 1; ring
  · congr 1; congr 1; ring

/-- Negation identity for `appellPhi2Series` at `s = 0`. -/
theorem appellPhi2Series_zero_neg_pair (σ : ℂ) (m : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi2Series σ m 0 τ (-z₁) (-z₂) t = appellPhi1Series σ m 0 τ z₂ z₁ t := by
  rw [appellPhi2Series_eq_appellPhi1Series_neg_swap, neg_neg, neg_neg]

/-- Negation oddness of `appellPhiSeries 1 m 0` away from poles. -/
theorem appellPhiSeries_zero_neg_pair {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * Complex.I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * Complex.I * (-z₂ + j * τ)) ≠ 1) :
    appellPhiSeries 1 m 0 τ (-z₁) (-z₂) t = -appellPhiSeries 1 m 0 τ z₁ z₂ t := by
  rw [appellPhiSeries_def, appellPhi1Series_zero_neg_pair, appellPhi2Series_zero_neg_pair,
    ← neg_sub, ← appellPhiSeries_def, appellPhiSeries_zero_swap hm hτ z₁ z₂ t hz₁ hz₂]

private lemma sub_cexp_tau_step {a u v d z : ℂ} (huv : cexp (u + v) ≠ 1)
    (hd : d = a - (u + v)) (hz : a - (u + v) = z) :
    cexp a / (1 - cexp (u + v)) - cexp d / (1 - cexp (u + v)) = -cexp z := by
  have h1 : cexp d = cexp a * (cexp (u + v))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add, hd, sub_eq_add_neg]
  rw [h1, ← sub_div, show cexp a - cexp a * (cexp (u + v))⁻¹ =
      -(cexp (u + v))⁻¹ * cexp a * (1 - cexp (u + v)) by
      field_simp [Complex.exp_ne_zero]; ring,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr huv.symm), ← Complex.exp_neg, neg_mul,
    ← Complex.exp_add, add_comm, ← sub_eq_add_neg, hz]

private lemma appellPhi1Term_one_zero (τ z₁ z₂ : ℂ) (j : ℤ) : appellPhi1Term 1 1 0 τ z₁ z₂ j =
    cexp (2 * π * Complex.I * (j : ℂ) * (z₁ + z₂) + 2 * π * Complex.I * (j : ℂ) ^ 2 * τ) /
      (1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * τ)) := by
  simp [appellPhi1Term, ← Complex.exp_add]

private lemma appellPhi2Term_one_zero (τ z₁ z₂ : ℂ) (j : ℤ) : appellPhi2Term 1 1 0 τ z₁ z₂ j =
    cexp (-2 * π * Complex.I * (j : ℂ) * (z₁ + z₂) + 2 * π * Complex.I * (j : ℂ) ^ 2 * τ) /
      (1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * τ)) := by
  simp [appellPhi2Term, ← Complex.exp_add]

/-- Elliptic quasi-periodicity of `appellPhiSeries 1 1 0` under $z_1 \mapsto z_1 + \tau$. -/
theorem appellPhiSeries_one_zero_add_tau_left {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * Complex.I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * Complex.I * (-z₂ + j * τ)) ≠ 1) :
    appellPhiSeries 1 1 0 τ (z₁ + τ) z₂ t =
      cexp (-2 * π * Complex.I * z₂) * appellPhiSeries 1 1 0 τ z₁ z₂ t := by
  rw [appellPhiSeries_t, appellPhiSeries_t 1 1 0 τ z₁, mul_left_comm]; congr 1
  have hs1a := summable_appellPhi1Series_term 1 one_pos 0 hτ z₁ z₂
  have hs1b := summable_appellPhi1Series_term 1 one_pos 0 hτ (z₁ + τ) z₂
  have hs2a := summable_appellPhi2Series_term 1 one_pos 0 hτ z₁ z₂
  have hs2b := summable_appellPhi2Series_term 1 one_pos 0 hτ (z₁ + τ) z₂
  have hphi1 : appellPhi1Series 1 1 0 τ z₁ z₂ 0 -
        cexp (2 * π * Complex.I * z₂) * appellPhi1Series 1 1 0 τ (z₁ + τ) z₂ 0 =
      ∑' k : ℤ, -cexp (2 * π * Complex.I * (((k : ℂ) - 1) * z₁ + (k : ℂ) * z₂ +
        ((k : ℂ) ^ 2 - (k : ℂ)) * τ)) := by
    have hshift : Summable fun k : ℤ ↦ cexp (2 * π * Complex.I * z₂) *
        appellPhi1Term 1 1 0 τ (z₁ + τ) z₂ (k - 1) :=
      ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hs1b).mul_left _
    rw [show appellPhi1Series 1 1 0 τ z₁ z₂ 0 = ∑' j : ℤ, appellPhi1Term 1 1 0 τ z₁ z₂ j by
        simp [appellPhi1Series_def],
      show cexp (2 * π * Complex.I * z₂) * appellPhi1Series 1 1 0 τ (z₁ + τ) z₂ 0 =
        ∑' k : ℤ, cexp (2 * π * Complex.I * z₂) * appellPhi1Term 1 1 0 τ (z₁ + τ) z₂ (k - 1) by
        rw [appellPhi1Series_def, mul_zero, Complex.exp_zero, one_mul,
          ← (Equiv.subRight (1 : ℤ)).tsum_eq, ← tsum_mul_left]; rfl,
      ← hs1a.tsum_sub hshift]
    refine tsum_congr fun k ↦ ?_
    simp only [appellPhi1Term_one_zero, ← mul_div_assoc, ← Complex.exp_add]
    rw [show 2 * π * Complex.I * (z₁ + τ) + 2 * π * Complex.I * ((k - 1 : ℤ) : ℂ) * τ =
        2 * π * Complex.I * z₁ + 2 * π * Complex.I * (k : ℂ) * τ by push_cast; ring]
    exact sub_cexp_tau_step (by simpa only [show 2 * π * Complex.I * z₁ +
        2 * π * Complex.I * (k : ℂ) * τ = 2 * π * Complex.I * (z₁ + k * τ) by ring] using hz₁ k)
      (by push_cast; ring) (by ring)
  have hphi2 : appellPhi2Series 1 1 0 τ z₁ z₂ 0 -
        cexp (2 * π * Complex.I * z₂) * appellPhi2Series 1 1 0 τ (z₁ + τ) z₂ 0 =
      ∑' k : ℤ, -cexp (2 * π * Complex.I * (((k : ℂ) - 1) * z₁ + (k : ℂ) * z₂ +
        ((k : ℂ) ^ 2 - (k : ℂ)) * τ)) := by
    rw [show appellPhi2Series 1 1 0 τ z₁ z₂ 0 = ∑' j : ℤ, appellPhi2Term 1 1 0 τ z₁ z₂ j by
        simp [appellPhi2Series_def],
      show cexp (2 * π * Complex.I * z₂) * appellPhi2Series 1 1 0 τ (z₁ + τ) z₂ 0 =
        ∑' j : ℤ, cexp (2 * π * Complex.I * z₂) * appellPhi2Term 1 1 0 τ (z₁ + τ) z₂ j by
        simp [appellPhi2Series_def, tsum_mul_left],
      ← hs2a.tsum_sub (hs2b.mul_left _)]
    let e : ℤ ≃ ℤ :=
      ⟨fun k ↦ 1 - k, fun j ↦ 1 - j, fun _ ↦ by dsimp; omega, fun _ ↦ by dsimp; omega⟩
    rw [← e.tsum_eq]; refine tsum_congr fun k ↦ ?_; set j : ℤ := e k
    simp only [appellPhi2Term_one_zero, ← mul_div_assoc, ← Complex.exp_add]
    have hj : (j : ℂ) = 1 - (k : ℂ) := by change ((1 - k : ℤ) : ℂ) = _; push_cast; ring
    exact sub_cexp_tau_step (by simpa only [show -2 * π * Complex.I * z₂ +
        2 * π * Complex.I * (j : ℂ) * τ = 2 * π * Complex.I * (-z₂ + j * τ) by ring] using hz₂ j)
      (by ring) (by rw [hj]; ring)
  have hmul : cexp (2 * π * Complex.I * z₂) * appellPhiSeries 1 1 0 τ (z₁ + τ) z₂ 0 =
      appellPhiSeries 1 1 0 τ z₁ z₂ 0 := by
    rw [appellPhiSeries_def, appellPhiSeries_def]; linear_combination hphi2 - hphi1
  rw [← hmul, ← mul_assoc, ← Complex.exp_add, show -2 * π * Complex.I * z₂ +
      2 * π * Complex.I * z₂ = 0 by ring, Complex.exp_zero, one_mul]

/-- Elliptic quasi-periodicity of `appellPhiSeries 1 1 0` under $z_2 \mapsto z_2 + \tau$. -/
theorem appellPhiSeries_one_zero_add_tau_right {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * Complex.I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * Complex.I * (-z₂ + j * τ)) ≠ 1) :
    appellPhiSeries 1 1 0 τ z₁ (z₂ + τ) t =
      cexp (-2 * π * Complex.I * z₁) * appellPhiSeries 1 1 0 τ z₁ z₂ t := by
  have hz₂' := (forall_exp_two_pi_I_neg_add_mul_ne_one_iff τ z₂).mp hz₂
  have hz₁' := (forall_exp_two_pi_I_neg_add_mul_ne_one_iff τ z₁).mpr hz₁
  have hz₂τ : ∀ j : ℤ, cexp (2 * π * Complex.I * (-(z₂ + τ) + j * τ)) ≠ 1 := fun j ↦ by
    convert hz₂ (j - 1) using 2; push_cast; ring
  rw [← appellPhiSeries_zero_swap one_pos hτ z₁ (z₂ + τ) t hz₁ hz₂τ,
    appellPhiSeries_one_zero_add_tau_left hτ z₂ z₁ t hz₂' hz₁',
    appellPhiSeries_zero_swap one_pos hτ z₁ z₂ t hz₁ hz₂]

/-- Quasi-periodicity $e^{2\pi i z_2} \Phi^{[1,0]}(\tau, z_1 + \tau, z_2, 0) =
\Phi^{[1,0]}(\tau, z_1, z_2, 0)$ for $z_1, z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem appellPhi_one_zero_add_tau (τ : ℍ) {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ τ.periodPair.lattice)
    (hz₂ : z₂ ∉ τ.periodPair.lattice) :
    cexp (2 * π * Complex.I * z₂) * appellPhi 1 1 0 τ (z₁ + (τ : ℂ)) z₂ 0 =
      appellPhi 1 1 0 τ z₁ z₂ 0 := by
  rw [appellPhi_eq_series, appellPhi_eq_series, appellPhiSeries_one_zero_add_tau_left τ.im_pos z₁
    z₂ 0 ((forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice τ.im_pos z₁).mpr hz₁)
    ((forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice τ.im_pos z₂).mpr hz₂),
    ← mul_assoc, ← Complex.exp_add,
    show 2 * π * Complex.I * z₂ + -2 * π * Complex.I * z₂ = 0 by ring,
    Complex.exp_zero, one_mul]

/-! ### 6. Half-Period Doubling and $\tau / 2$ Reduction Identities -/

private lemma appellPhi1_one_zero_half_pair (τ : ℍ) {z₁ : ℂ} (hz₁ : z₁ ∉ τ.periodPair.lattice)
    (hz₁' : z₁ + 1 / 2 ∉ τ.periodPair.lattice) (z₂ : ℂ) :
    (appellPhi1 1 1 0 τ z₁ z₂ 0 + appellPhi1 1 1 0 τ (z₁ + 1 / 2) (z₂ - 1 / 2) 0 =
      2 * appellPhi1 1 (1 / 2) 0 (⟨2 * (τ : ℂ), by simpa using mul_pos two_pos τ.im_pos⟩ : ℍ)
        (2 * z₁) (2 * z₂) 0) ∧
    (appellPhi1 1 1 0 τ z₁ z₂ 0 - appellPhi1 1 1 0 τ (z₁ + 1 / 2) (z₂ - 1 / 2) 0 =
      2 * appellPhi1 1 (1 / 2) (1 / 2)
        (⟨2 * (τ : ℂ), by simpa using mul_pos two_pos τ.im_pos⟩ : ℍ) (2 * z₁) (2 * z₂) 0) := by
  let τ₂ : ℍ := ⟨2 * (τ : ℂ), by simpa using mul_pos two_pos τ.im_pos⟩
  have hτ₂ : (τ₂ : ℂ) = 2 * (τ : ℂ) := rfl
  have hterm (j : ℤ) :
      (appellPhi1Term 1 1 0 (τ : ℂ) z₁ z₂ j +
          appellPhi1Term 1 1 0 (τ : ℂ) (z₁ + 1 / 2) (z₂ - 1 / 2) j =
        2 * appellPhi1Term 1 (1 / 2) 0 (τ₂ : ℂ) (2 * z₁) (2 * z₂) j) ∧
      (appellPhi1Term 1 1 0 (τ : ℂ) z₁ z₂ j -
          appellPhi1Term 1 1 0 (τ : ℂ) (z₁ + 1 / 2) (z₂ - 1 / 2) j =
        2 * appellPhi1Term 1 (1 / 2) (1 / 2) (τ₂ : ℂ) (2 * z₁) (2 * z₂) j) := by
    set x := cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))
    have hx_sub := one_sub_exp_add_int_mul_ne_zero hz₁ j
    have hx_add := one_add_exp_add_int_mul_ne_zero hz₁' j
    have hx_sq : 1 - x ^ 2 ≠ 0 :=
      (show 1 - x ^ 2 = (1 - x) * (1 + x) by ring) ▸ mul_ne_zero hx_sub hx_add
    set E := cexp (2 * π * Complex.I * (j : ℂ) * (z₁ + z₂) +
      2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ))
    rw [appellPhi1Term_one_zero, appellPhi1Term_one_zero, appellPhi1Term, appellPhi1Term,
      one_zpow, one_mul, show 1 - cexp (2 * π * Complex.I * (z₁ + 1 / 2)) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) = 1 + x by
        rw [exp_two_pi_I_add_half, neg_mul, sub_neg_eq_add],
      show 1 - cexp (2 * π * Complex.I * (2 * z₁)) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ₂ : ℂ)) = 1 - x ^ 2 by
        dsimp only [x]; rw [mul_pow, ← exp_natCast_mul, ← exp_natCast_mul, hτ₂]
        congr 2 <;> (congr 1; ring),
      show cexp (2 * π * Complex.I * (j : ℂ) * ((z₁ + 1 / 2) + (z₂ - 1 / 2)) +
        2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) = E by dsimp only [E]; congr 2; ring,
      show cexp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (j : ℂ) * (2 * z₁ + 2 * z₂) +
          2 * π * Complex.I * (0 : ℝ) * (2 * z₁)) *
        cexp (2 * π * Complex.I * (((1 / 2 : ℝ) : ℂ) * (j : ℂ) ^ 2 + (0 : ℝ) * (j : ℂ)) *
          (τ₂ : ℂ)) = E by dsimp only [E]; rw [← Complex.exp_add]; congr 1; simp [hτ₂]; ring,
      show cexp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (j : ℂ) * (2 * z₁ + 2 * z₂) +
          2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (2 * z₁)) *
        cexp (2 * π * Complex.I * (((1 / 2 : ℝ) : ℂ) * (j : ℂ) ^ 2 +
          ((1 / 2 : ℝ) : ℂ) * (j : ℂ)) * (τ₂ : ℂ)) = E * x by
        dsimp only [E, x]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; rw [hτ₂]; push_cast; ring]
    change 1 - x ≠ 0 at hx_sub; change 1 + x ≠ 0 at hx_add
    change E / (1 - x) + E / (1 + x) = _ ∧ E / (1 - x) - E / (1 + x) = _
    exact ⟨by field_simp [hx_sub, hx_add, hx_sq]; ring,
      by field_simp [hx_sub, hx_add, hx_sq]; ring⟩
  have hs1 := summable_appellPhi1_one_zero τ z₁ z₂
  have hs2 := summable_appellPhi1_one_zero τ (z₁ + 1 / 2) (z₂ - 1 / 2)
  have h2m (s : ℝ) : 2 * appellPhi1 1 (1 / 2) s τ₂ (2 * z₁) (2 * z₂) 0 =
      ∑' j : ℤ, 2 * appellPhi1Term 1 (1 / 2) s (τ₂ : ℂ) (2 * z₁) (2 * z₂) j := by
    simp [appellPhi1_def, appellPhi1Term, tsum_mul_left]
  refine ⟨?_, ?_⟩
  · rw [appellPhi1_one_zero_eq_tsum, appellPhi1_one_zero_eq_tsum, ← hs1.tsum_add hs2, h2m]
    exact tsum_congr fun j ↦ (hterm j).1
  · rw [appellPhi1_one_zero_eq_tsum, appellPhi1_one_zero_eq_tsum, ← hs1.tsum_sub hs2, h2m]
    exact tsum_congr fun j ↦ (hterm j).2

/-- Half-period sum doubling identity for $\Phi_1^{[1,0]}$. -/
theorem appellPhi1_one_zero_add_half (τ : ℍ) {z₁ : ℂ} (hz₁ : z₁ ∉ τ.periodPair.lattice)
    (hz₁' : z₁ + 1 / 2 ∉ τ.periodPair.lattice) (z₂ : ℂ) :
    appellPhi1 1 1 0 τ z₁ z₂ 0 + appellPhi1 1 1 0 τ (z₁ + 1 / 2) (z₂ - 1 / 2) 0 =
      2 * appellPhi1 1 (1 / 2) 0 (⟨2 * (τ : ℂ), by simpa using mul_pos two_pos τ.im_pos⟩ : ℍ)
        (2 * z₁) (2 * z₂) 0 := (appellPhi1_one_zero_half_pair τ hz₁ hz₁' z₂).1

/-- Half-period difference doubling identity for $\Phi_1^{[1,0]}$. -/
theorem appellPhi1_one_zero_sub_half (τ : ℍ) {z₁ : ℂ} (hz₁ : z₁ ∉ τ.periodPair.lattice)
    (hz₁' : z₁ + 1 / 2 ∉ τ.periodPair.lattice) (z₂ : ℂ) :
    appellPhi1 1 1 0 τ z₁ z₂ 0 - appellPhi1 1 1 0 τ (z₁ + 1 / 2) (z₂ - 1 / 2) 0 =
      2 * appellPhi1 1 (1 / 2) (1 / 2)
        (⟨2 * (τ : ℂ), by simpa using mul_pos two_pos τ.im_pos⟩ : ℍ) (2 * z₁) (2 * z₂) 0 :=
  (appellPhi1_one_zero_half_pair τ hz₁ hz₁' z₂).2

private lemma two_mul_appellPhi1_neg_half_half (τ : ℍ) {z₁ : ℂ}
    (hz₁ : z₁ ∉ τ.periodPair.lattice) (z₂ : ℂ) :
    2 * appellPhi1 (-1) (1 / 2) (1 / 2) τ z₁ z₂ 0 =
      appellPhi1 1 1 0 (⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩ : ℍ)
        (z₁ / 2) ((z₂ + 1) / 2) 0 -
      appellPhi1 1 1 0 (⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩ : ℍ)
        ((z₁ + 1) / 2) (z₂ / 2) 0 := by
  let τ' : ℍ := ⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩; have hτ' : (τ' : ℂ) = τ / 2 := rfl
  have hs1 := summable_appellPhi1_one_zero τ' (z₁ / 2) ((z₂ + 1) / 2)
  have hs2 := summable_appellPhi1_one_zero τ' ((z₁ + 1) / 2) (z₂ / 2)
  rw [show 2 * appellPhi1 (-1) (1 / 2) (1 / 2) τ z₁ z₂ 0 =
        ∑' j : ℤ, 2 * appellPhi1Term (-1) (1 / 2) (1 / 2) (τ : ℂ) z₁ z₂ j by
        simp [appellPhi1_def, appellPhi1Term, tsum_mul_left],
    appellPhi1_one_zero_eq_tsum, appellPhi1_one_zero_eq_tsum, ← hs1.tsum_sub hs2]
  refine tsum_congr fun j ↦ ?_
  set y := cexp (π * Complex.I * z₁) * cexp (π * Complex.I * (j : ℂ) * (τ : ℂ))
  have hy2 : y ^ 2 = cexp (2 * π * Complex.I * z₁) *
      cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) := by
    dsimp only [y]; rw [mul_pow, ← exp_natCast_mul, ← exp_natCast_mul]
    congr 1 <;> (congr 1; push_cast; ring)
  have hy_sq : 1 - y ^ 2 ≠ 0 := by rw [hy2]; exact one_sub_exp_add_int_mul_ne_zero hz₁ j
  have hy_sa : (1 - y) * (1 + y) ≠ 0 := by rwa [show (1 - y) * (1 + y) = 1 - y ^ 2 by ring]
  have hy_sub := (mul_ne_zero_iff.mp hy_sa).1; have hy_add := (mul_ne_zero_iff.mp hy_sa).2
  have hsign : cexp (π * Complex.I * (j : ℂ)) = (-1 : ℂ) ^ j := by
    rw [mul_comm (π * Complex.I) (j : ℂ), exp_intCast_mul, Complex.exp_pi_mul_I]
  set E := cexp (π * Complex.I * (j : ℂ) * (z₁ + z₂) + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ))
  rw [appellPhi1Term, appellPhi1Term_one_zero, appellPhi1Term_one_zero, ← hy2,
    show 1 - cexp (2 * π * Complex.I * (z₁ / 2)) * cexp (2 * π * Complex.I * (j : ℂ) * (τ' : ℂ)) =
      1 - y by dsimp only [y]; rw [hτ']; congr 2 <;> (congr 1; ring),
    show 1 - cexp (2 * π * Complex.I * ((z₁ + 1) / 2)) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ' : ℂ)) = 1 + y by
      dsimp only [y]; rw [show (z₁ + 1) / 2 = z₁ / 2 + 1 / 2 by ring, exp_two_pi_I_add_half,
        show 2 * π * Complex.I * (z₁ / 2) = π * Complex.I * z₁ by ring,
        show 2 * π * Complex.I * (j : ℂ) * (τ' : ℂ) = π * Complex.I * (j : ℂ) * (τ : ℂ) by
          rw [hτ']; ring, neg_mul, sub_neg_eq_add],
    show cexp (2 * π * Complex.I * (j : ℂ) * (z₁ / 2 + (z₂ + 1) / 2) +
      2 * π * Complex.I * (j : ℂ) ^ 2 * (τ' : ℂ)) = (-1 : ℂ) ^ j * E by
      rw [← hsign, ← Complex.exp_add]; congr 1; rw [hτ']; ring,
    show cexp (2 * π * Complex.I * (j : ℂ) * ((z₁ + 1) / 2 + z₂ / 2) +
      2 * π * Complex.I * (j : ℂ) ^ 2 * (τ' : ℂ)) = (-1 : ℂ) ^ j * E by
      rw [← hsign, ← Complex.exp_add]; congr 1; rw [hτ']; ring,
    show cexp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (j : ℂ) * (z₁ + z₂) +
        2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * z₁) *
      cexp (2 * π * Complex.I * (((1 / 2 : ℝ) : ℂ) * (j : ℂ) ^ 2 +
        ((1 / 2 : ℝ) : ℂ) * (j : ℂ)) * (τ : ℂ)) = E * y by
      dsimp only [E, y]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring]
  field_simp [hy_sub, hy_add, hy_sq]; ring

/-- Reduction of $\Phi^{(-)[1/2,1/2]\ast}(\tau, z_1, z_2, 0)$ to $\Phi^{[1,0]}$ at $\tau / 2$
for $z_1, z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem two_mul_appellPhiStar_neg_half_half (τ : ℍ) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∉ τ.periodPair.lattice) (hz₂ : z₂ ∉ τ.periodPair.lattice) :
    2 * appellPhiStar (-1) (1 / 2) (1 / 2) τ z₁ z₂ 0 =
      appellPhi 1 1 0 (⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩ : ℍ)
        (z₁ / 2) ((z₂ + 1) / 2) 0 -
      appellPhi 1 1 0 (⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩ : ℍ)
        ((z₁ + 1) / 2) (z₂ / 2) 0 := by
  let τ' : ℍ := ⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩
  have hneg : -z₂ ∉ τ.periodPair.lattice :=
    fun h ↦ hz₂ (by simpa using τ.periodPair.lattice.neg_mem h)
  rw [appellPhiStar_def, mul_add, two_mul_appellPhi1_neg_half_half τ hz₁ z₂,
    appellPhi2_eq_appellPhi1_neg_swap (-1) (1 / 2) (1 / 2) τ,
    two_mul_appellPhi1_neg_half_half τ hneg (-z₁),
    ← show appellPhi2 1 1 0 τ' ((z₁ + 1) / 2) (z₂ / 2) 0 =
      appellPhi1 1 1 0 τ' (-z₂ / 2) ((-z₁ + 1) / 2) 0 by
      rw [appellPhi2_eq_appellPhi1_neg_swap 1 1 0 τ', show -(z₂ / 2) = -z₂ / 2 by ring,
        show (-z₁ + 1) / 2 = -((z₁ + 1) / 2) + 1 by ring, appellPhi1_eq_series,
        appellPhi1_eq_series, appellPhi1Series_one_zero_add_one_right],
    ← show appellPhi2 1 1 0 τ' (z₁ / 2) ((z₂ + 1) / 2) 0 =
      appellPhi1 1 1 0 τ' ((-z₂ + 1) / 2) (-z₁ / 2) 0 by
      rw [appellPhi2_eq_appellPhi1_neg_swap 1 1 0 τ', show (-z₂ + 1) / 2 = -((z₂ + 1) / 2) + 1 by
        ring, show -(z₁ / 2) = -z₁ / 2 by ring, appellPhi1_one_zero_add_one],
    appellPhi_def, appellPhi_def]; ring

/-! ### 7. Concrete Non-Vacuity Witness at $\tau = i$, $z_1 = 1/3$, $z_2 = 1/4$ -/

private lemma ofReal_notMem_I_lattice_of_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
  intro hmem; obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_I, mul_one] at hmn
  have hm0 : m = 0 := by exact_mod_cast (by simpa using congrArg Complex.im hmn)
  have hre : (n : ℝ) = x := by have := congrArg Complex.re hmn; simpa [hm0] using this
  have hn0 : 0 < n := by exact_mod_cast (hre.symm ▸ hx0 : (0 : ℝ) < n)
  have hn1 : n < 1 := by exact_mod_cast (hre.symm ▸ hx1 : (n : ℝ) < 1)
  omega

private lemma kacWakimotoTheta_I_zero_ne_zero :
    kacWakimotoTheta 0 1 _root_.UpperHalfPlane.I 0 ≠ 0 := by
  have hterm (j : ℤ) : (cexp (2 * π * Complex.I * (1 : ℝ) * ((j : ℂ) + (0 : ℝ) /
      (2 * (1 : ℝ))) * 0 + 2 * π * Complex.I * (1 : ℝ) * ((j : ℂ) + (0 : ℝ) /
      (2 * (1 : ℝ))) ^ 2 * (_root_.UpperHalfPlane.I : ℂ))).re =
      Real.exp (-2 * π * (j : ℝ) ^ 2) := by
    rw [show 2 * π * Complex.I * (1 : ℝ) * ((j : ℂ) + (0 : ℝ) / (2 * (1 : ℝ))) * 0 +
        2 * π * Complex.I * (1 : ℝ) * ((j : ℂ) + (0 : ℝ) / (2 * (1 : ℝ))) ^ 2 *
          (_root_.UpperHalfPlane.I : ℂ) = ((-2 * π * (j : ℝ) ^ 2 : ℝ) : ℂ) by
        simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_div, add_zero, mul_zero,
          zero_add, mul_one, coe_I]
        push_cast; rw [show 2 * ↑π * Complex.I * (j : ℂ) ^ 2 * Complex.I =
          2 * ↑π * (j : ℂ) ^ 2 * (Complex.I * Complex.I) by ring, Complex.I_mul_I]; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hre_sum := Complex.reCLM.hasSum (hasSum_kacWakimotoTheta 0 one_pos _root_.UpperHalfPlane.I 0)
  simp only [Complex.reCLM_apply, hterm] at hre_sum
  have hge : 1 ≤ (kacWakimotoTheta 0 1 _root_.UpperHalfPlane.I 0).re := by
    rw [← hre_sum.tsum_eq, show (1 : ℝ) = Real.exp (-2 * π * ((0 : ℤ) : ℝ) ^ 2) by simp]
    exact hre_sum.summable.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le
  intro h0; rw [h0, Complex.zero_re] at hge; linarith

/-- Non-vacuity witness at $\tau = i$, $z_1 = 1 / 3$, $z_2 = 1 / 4$. -/
private theorem appellPhi_I_nonvacuity :
    (1 / 3 : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice ∧
    (1 / 4 : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice ∧
    DifferentiableAt ℂ (fun z ↦ appellPhi 1 1 0 _root_.UpperHalfPlane.I z (1 / 4) 0) (1 / 3) ∧
    cexp (π * Complex.I / 2) *
        appellPhi 1 1 0 _root_.UpperHalfPlane.I (1 / 3 + Complex.I) (1 / 4) 0 =
      appellPhi 1 1 0 _root_.UpperHalfPlane.I (1 / 3) (1 / 4) 0 ∧
    kacWakimotoTheta 0 1 _root_.UpperHalfPlane.I 0 ≠ 0 ∧
    appellPhi1 1 1 0 _root_.UpperHalfPlane.I (1 / 3) (1 / 4) 0 +
      appellPhi1 1 1 0 _root_.UpperHalfPlane.I (1 / 3 + 1 / 2) (1 / 4 - 1 / 2) 0 =
      2 * appellPhi1 1 (1 / 2) 0 (⟨2 * Complex.I, by simp⟩ : ℍ) (2 * (1 / 3)) (2 * (1 / 4)) 0 ∧
    2 * appellPhiStar (-1) (1 / 2) (1 / 2) _root_.UpperHalfPlane.I (1 / 3) (1 / 4) 0 =
      appellPhi 1 1 0 (⟨Complex.I / 2, by simp⟩ : ℍ) ((1 / 3) / 2) (((1 / 4) + 1) / 2) 0 -
      appellPhi 1 1 0 (⟨Complex.I / 2, by simp⟩ : ℍ) (((1 / 3) + 1) / 2) ((1 / 4) / 2) 0 := by
  have hz1 : (1 / 3 : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
    simpa using ofReal_notMem_I_lattice_of_lt (x := 1 / 3) (by norm_num) (by norm_num)
  have hz2 : (1 / 4 : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
    simpa using ofReal_notMem_I_lattice_of_lt (x := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨hz1, hz2,
    (differentiableOn_appellPhi 1 one_pos 0 _root_.UpperHalfPlane.I (1 / 4) 0).differentiableAt
      (_root_.UpperHalfPlane.I.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hz1),
    by simpa only [coe_I, show 2 * π * Complex.I * (1 / 4 : ℂ) = π * Complex.I / 2 by ring] using
      appellPhi_one_zero_add_tau _root_.UpperHalfPlane.I hz1 hz2, kacWakimotoTheta_I_zero_ne_zero,
    by simpa only [coe_I] using appellPhi1_one_zero_add_half _root_.UpperHalfPlane.I hz1 (by
      simpa [show ((5 / 6 : ℝ) : ℂ) = 1 / 3 + 1 / 2 by push_cast; ring] using
        ofReal_notMem_I_lattice_of_lt (x := 5 / 6) (by norm_num) (by norm_num)) (1 / 4),
    by simpa only [coe_I] using two_mul_appellPhiStar_neg_half_half _root_.UpperHalfPlane.I hz1 hz2⟩

end PaperLib.UpperHalfPlane
end
