module

public import PaperLib.Geometry.GeometricFlow.HypersurfacePinching
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeDuality

/-!
# Normalized Symmetric Curvatures, Generalized Curvature Densities, and Shifted Gauss Speeds
Under standard Lean axioms, algebraic, combinatorial, and measure-theoretic infrastructure for
shifted curvature
functions, generalized principal curvature densities on $[0, \infty]^n$, modified quermassintegral
combinatorial identities, shifted Gauss curvature speeds, and power-monotonicity $L^1$ oscillation
bounds, built directly on `elemSymmCurv`, `TauCeti.PDE.newton_ineq_esymm`, `ℝ≥0∞`, and
`MeasureTheory.Measure`.

## Main declarations
- **Normalized symmetric curvatures**: `normElemSymm`, `normElemSymm_shift`,
  `normElemSymm_one_sq_sub_two`, `normElemSymm_two_le_sq_one`,
  `normElemSymm_two_eq_sq_one_iff`, `maclaurin_normElemSymm`,
  `normElemSymm_pow_le_pred`, `maclaurin_normElemSymm_one_eq_iff`.
- **Generalized curvature densities**: `curvSin`, `curvCos`, `curvJacobian`,
  `curvDensity`, `shiftedCurvDensity`, `curvDensity_of_ne_top`,
  `shiftedCurvDensity_of_ne_top`, `curvDensity_eq_zero_of_lt_topCard`,
  `shiftedCurvDensity_eq_zero_of_lt_topCard`, `curvDensity_eq_of_eq_topCard`,
  `shiftedCurvDensity_eq_of_eq_topCard`, `shiftedCurvDensity_pos_of_eq_topCard`,
  `shiftedCurvDensity_eq_sum`, `shiftedMinkowski_integrand_eq_sum`,
  `exists_curvDensity_singular_witness`, `exists_curvDensity_finite_witness`.
- **Modified quermassintegrals**: `modifiedQuermass`,
  `modifiedQuermass_linear_comb`, `modifiedQuermass_top_comb`.
- **Shifted Gauss speeds & Codazzi inequality**: `shiftedGaussSpeed`,
  `shiftedGaussSpeed_rpow_le_normElemSymm_one`, `shiftedGaussSpeed_euler_sum`,
  `shiftedGaussSpeed_trace_sum`, `shiftedGaussSpeed_quad_sum`,
  `shiftedGauss_grad_nonpos`, `shiftedGauss_codazzi_grad_nonpos`.
- **Power-monotonicity $L^1$ oscillation**: `powerMonotoneFarConst`,
  `powerMonotoneNearConst`, `abs_sub_le_power_monotone`,
  `integral_abs_sub_le_power_dissipation`.

## References

* Pavel Yaskov, *Marchenko-Pastur law for a random tensor model*, arXiv:2111.04296 (2021)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PaperLib.Geometry.GeometricFlow

/-! ### Normalized Elementary Symmetric Curvatures and Maclaurin's Inequality -/

section NormElemSymm
variable {n : ℕ}
private lemma card_powersetCard_superset {k : ℕ} (T : Finset (Fin n)) :
    ((Finset.univ.powersetCard k).filter (fun S ↦ T ⊆ S)).card =
      if T.card ≤ k then Nat.choose (n - T.card) (k - T.card) else 0 := by
  by_cases hTk : T.card ≤ k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hTk h]
    have hbij : (Finset.univ.powersetCard k).filter (fun S ↦ T ⊆ S) =
        (Tᶜ.powersetCard (k - T.card)).image (fun U ↦ T ∪ U) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_image]
      refine ⟨fun ⟨hSc, hTS⟩ ↦ ⟨S \ T, ⟨fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2,
        by rw [Finset.card_sdiff_of_subset hTS, hSc]⟩, Finset.union_sdiff_of_subset hTS⟩, ?_⟩
      rintro ⟨U, ⟨hUTc, hUc⟩, rfl⟩
      exact ⟨by rw [Finset.card_union_of_disjoint
        (disjoint_compl_right.mono_right hUTc), hUc]; omega, Finset.subset_union_left⟩
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
    · intro U₁ hU₁ U₂ hU₂ heq; dsimp only at heq
      rw [← Finset.union_sdiff_cancel_left
          (disjoint_compl_right.mono_right (Finset.mem_powersetCard.mp hU₁).1), heq,
        Finset.union_sdiff_cancel_left
          (disjoint_compl_right.mono_right (Finset.mem_powersetCard.mp hU₂).1)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun S hS hTS ↦ hTk ((Finset.card_le_card hTS).trans_eq (Finset.mem_powersetCard.mp hS).2)

private lemma inv_choose_sum_sub_prod {k : ℕ} (hk : k ≤ n) (a b : Fin n → ℝ) :
    (Nat.choose n k : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∏ i ∈ S, (a i - b i)) * (∏ i ∈ Sᶜ, b i) =
      ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) *
        ((Nat.choose n l : ℝ)⁻¹ * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard l,
          (∏ i ∈ T, a i) * (∏ i ∈ Tᶜ, b i)) := by
  let f : Finset (Fin n) → ℝ := fun T ↦
    (-1 : ℝ) ^ (k - T.card) * ((∏ i ∈ T, a i) * (∏ i ∈ Tᶜ, b i))
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∏ i ∈ S, (a i - b i)) * (∏ i ∈ Sᶜ, b i) = ∑ T ∈ S.powerset, f T := fun S hS ↦ by
    have hexp : ∏ i ∈ S, (a i - b i) =
        ∑ T ∈ S.powerset, (∏ i ∈ T, a i) * (∏ i ∈ S \ T, (-b i)) := by
      simpa only [sub_eq_add_neg] using Finset.prod_add a (fun i ↦ -b i) S
    rw [hexp, Finset.sum_mul]; refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hdisj : Disjoint (S \ T) Sᶜ := disjoint_compl_right.mono_left Finset.sdiff_subset
    have hunion : (S \ T) ∪ Sᶜ = Tᶜ := by
      ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 hiT ↦ h2 (hTS hiT)),
        fun hiT ↦ if hiS : i ∈ S then Or.inl ⟨hiS, hiT⟩ else Or.inr hiS⟩
    dsimp only [f]
    rw [Finset.prod_neg, Finset.card_sdiff_of_subset hTS, (Finset.mem_powersetCard.mp hS).2,
      mul_assoc, mul_assoc, ← Finset.prod_union hdisj, hunion]; ring
  have hswap : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ T ∈ S.powerset, f T =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
        (((Finset.univ.powersetCard k).filter (fun S ↦ T ⊆ S)).card : ℝ) * f T := by
    trans ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset, if T ⊆ S then f T else 0
    · exact Finset.sum_congr rfl fun S _ ↦ by
        rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext T; simp) fun _ _ ↦ rfl
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun T _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hgroup : ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
      (((Finset.univ.powersetCard k).filter (fun S ↦ T ⊆ S)).card : ℝ) * f T =
      ∑ l ∈ Finset.range (k + 1), (Nat.choose (n - l) (k - l) : ℝ) * (-1 : ℝ) ^ (k - l) *
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard l,
          (∏ i ∈ T, a i) * (∏ i ∈ Tᶜ, b i) := by
    rw [show ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
          (((Finset.univ.powersetCard k).filter (fun S ↦ T ⊆ S)).card : ℝ) * f T =
        ∑ T ∈ Finset.univ.powerset.filter (fun T : Finset (Fin n) ↦ T.card ≤ k),
          (((Finset.univ.powersetCard k).filter (fun S ↦ T ⊆ S)).card : ℝ) * f T by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun T _ ↦ by
          rw [card_powersetCard_superset T]; split_ifs <;> simp,
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1)) (g := Finset.card)
        (fun T hT ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2))]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [show (Finset.univ.powerset.filter (fun T : Finset (Fin n) ↦ T.card ≤ k)).filter
        (fun T ↦ T.card = l) = (Finset.univ : Finset (Fin n)).powersetCard l by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_powersetCard]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hlk, h⟩⟩, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [card_powersetCard_superset T, (Finset.mem_powersetCard.mp hT).2,
      ite_eq_left_iff.mpr fun h ↦ absurd hlk h]
    dsimp only [f]; rw [(Finset.mem_powersetCard.mp hT).2]; ring
  rw [Finset.sum_congr rfl hterm, hswap, hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hch : (Nat.choose n k : ℝ) * (Nat.choose k l : ℝ) =
      (Nat.choose n l : ℝ) * (Nat.choose (n - l) (k - l) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := n) hlk
  have hnk : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hnl : (Nat.choose n l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hlk.trans hk)).ne'
  have hrat : (Nat.choose n k : ℝ)⁻¹ * (Nat.choose (n - l) (k - l) : ℝ) =
      (Nat.choose k l : ℝ) * (Nat.choose n l : ℝ)⁻¹ := by field_simp [hnk, hnl]; linarith
  linear_combination (∑ T ∈ Finset.univ.powersetCard l, (∏ i ∈ T, a i) * (∏ i ∈ Tᶜ, b i)) *
    (-1 : ℝ) ^ (k - l) * hrat

/-- The $k$-th normalized elementary symmetric curvature $\binom{n}{k}^{-1}\sigma_k(\kappa)$. -/
def normElemSymm (k : ℕ) (κ : Fin n → ℝ) : ℝ := elemSymmCurv k κ / (Nat.choose n k : ℝ)

theorem normElemSymm_def (k : ℕ) (κ : Fin n → ℝ) :
    normElemSymm k κ = elemSymmCurv k κ / (Nat.choose n k : ℝ) := by rfl

@[simp, grind =] theorem normElemSymm_zero (κ : Fin n → ℝ) : normElemSymm 0 κ = 1 := by
  simp [normElemSymm]

@[simp, grind =] theorem normElemSymm_one (κ : Fin n → ℝ) :
    normElemSymm 1 κ = (∑ i : Fin n, κ i) / (n : ℝ) := by simp [normElemSymm]

@[simp, grind =] theorem normElemSymm_self (κ : Fin n → ℝ) :
    normElemSymm n κ = ∏ i : Fin n, κ i := by
  rw [normElemSymm_def, Nat.choose_self, Nat.cast_one, div_one, elemSymmCurv_def,
    show (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} by
      ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h), fun h ↦ by simp [h]⟩,
    Finset.sum_singleton]

/-- On constant principal curvatures $\kappa \equiv c$ and $k \le n$, $E_k(c, \dots, c) = c^k$. -/
theorem normElemSymm_const {k : ℕ} (hk : k ≤ n) (c : ℝ) :
    normElemSymm k (fun _ : Fin n ↦ c) = c ^ k := by
  rw [normElemSymm_def, elemSymmCurv_def, Finset.sum_congr rfl fun s hs ↦ by
      rw [Finset.prod_const, (Finset.mem_powersetCard.mp hs).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')]

/-- Nonnegativity of `normElemSymm k κ` for pointwise nonnegative principal curvatures. -/
theorem normElemSymm_nonneg (k : ℕ) {κ : Fin n → ℝ} (hκ : ∀ i, 0 ≤ κ i) :
    0 ≤ normElemSymm k κ := by
  rw [normElemSymm_def, elemSymmCurv_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hκ i)
    (Nat.cast_nonneg _)

/-- Strict positivity of `normElemSymm k κ` for $k \le n$ and strictly positive curvatures. -/
theorem normElemSymm_pos {k : ℕ} (hk : k ≤ n) {κ : Fin n → ℝ} (hκ : ∀ i, 0 < κ i) :
    0 < normElemSymm k κ := by
  rw [normElemSymm_def, elemSymmCurv_def]
  obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset (Fin n)).card by simpa using hk)
  exact div_pos ((Finset.prod_pos fun i _ ↦ hκ i).trans_le
    (Finset.single_le_sum (f := fun s ↦ ∏ i ∈ s, κ i)
      (fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ (hκ i).le)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩)))
    (Nat.cast_pos.mpr (Nat.choose_pos hk))

/-- Exact binomial shift expansion $E_k(\kappa - \mathbf{1}) = \sum_{l=0}^k (-1)^{k-l}\binom{k}{l}
E_l(\kappa)$ for $k \le n$. -/
theorem normElemSymm_shift {k : ℕ} (hk : k ≤ n) (κ : Fin n → ℝ) :
    normElemSymm k (fun i ↦ κ i - 1) =
      ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * normElemSymm l κ := by
  simpa only [Finset.prod_const_one, mul_one, normElemSymm_def, elemSymmCurv_def, div_eq_inv_mul]
    using inv_choose_sum_sub_prod hk κ (fun _ ↦ 1)

/-- Exact variance identity $E_1(\kappa)^2 - E_2(\kappa) = \frac{1}{2n^2(n-1)}\sum_{i,j}
(\kappa_i - \kappa_j)^2$ for $n \ge 2$. -/
theorem normElemSymm_one_sq_sub_two (hn : 2 ≤ n) (κ : Fin n → ℝ) :
    normElemSymm 1 κ ^ 2 - normElemSymm 2 κ =
      (∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2) / (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hch2 : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; norm_num
  have h2 := two_mul_elemSymmCurv_two κ; rw [elemSymmCurv_one] at h2
  have hvar : ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 =
      2 * (n : ℝ) * (∑ i : Fin n, κ i ^ 2) - 2 * (∑ i : Fin n, κ i) ^ 2 := by
    simp_rw [show ∀ i j : Fin n, (κ i - κ j) ^ 2 = κ i ^ 2 - 2 * (κ i * κ j) + κ j ^ 2 from
      fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [normElemSymm_one, normElemSymm_def, hch2, hvar,
    show elemSymmCurv 2 κ = ((∑ i : Fin n, κ i) ^ 2 - ∑ i : Fin n, κ i ^ 2) / 2 by linarith]
  field_simp [hn_pos.ne', hn1_pos.ne']; ring

/-- Quadratic Newton–Maclaurin inequality $E_2(\kappa) \le E_1(\kappa)^2$ for $n \ge 2$. -/
theorem normElemSymm_two_le_sq_one (hn : 2 ≤ n) (κ : Fin n → ℝ) :
    normElemSymm 2 κ ≤ normElemSymm 1 κ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  linarith [show 0 ≤ normElemSymm 1 κ ^ 2 - normElemSymm 2 κ by
    rw [normElemSymm_one_sq_sub_two hn κ]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity)]

/-- Equality characterization $E_2(\kappa) = E_1(\kappa)^2 \iff \forall i\,j, \kappa_i = \kappa_j$
for $n \ge 2$. -/
theorem normElemSymm_two_eq_sq_one_iff (hn : 2 ≤ n) (κ : Fin n → ℝ) :
    normElemSymm 2 κ = normElemSymm 1 κ ^ 2 ↔ ∀ i j : Fin n, κ i = κ j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hden : 0 < 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by positivity
  refine ⟨fun heq i j ↦ ?_, fun hall ↦ ?_⟩
  · have h0 : normElemSymm 1 κ ^ 2 - normElemSymm 2 κ = 0 := by linarith
    rw [normElemSymm_one_sq_sub_two hn κ, div_eq_zero_iff] at h0
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp (h0.resolve_right hden.ne')
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      sq_nonneg _).mp (houter i (Finset.mem_univ i)) j (Finset.mem_univ j)))
  · have hsum0 : ∑ i : Fin n, ∑ j : Fin n, (κ i - κ j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hall i j]
    linarith [show normElemSymm 1 κ ^ 2 - normElemSymm 2 κ = 0 by
      rw [normElemSymm_one_sq_sub_two hn κ, hsum0, zero_div]]

private lemma normElemSymm_pos_of_le_of_pos {r t : ℕ} (hrt : r ≤ t) (htn : t ≤ n)
    {κ : Fin n → ℝ} (hκ : ∀ i, 0 ≤ κ i) (ht_pos : 0 < normElemSymm t κ) :
    0 < normElemSymm r κ := by
  rw [normElemSymm_def, elemSymmCurv_def] at ht_pos ⊢
  have hsum_pos := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.choose_pos htn))).mp ht_pos
  have hex : ∃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard t, 0 < ∏ i ∈ T, κ i := by
    by_contra hno; push Not at hno; linarith [Finset.sum_nonpos hno]
  obtain ⟨T, hTmem, hTpos⟩ := hex
  obtain ⟨S, hST, hSc⟩ := Finset.exists_subset_card_eq ((Finset.mem_powersetCard.mp hTmem).2 ▸ hrt)
  exact div_pos ((Finset.prod_pos fun i hi ↦ lt_of_le_of_ne (hκ i) fun h0 ↦
    hTpos.ne' (Finset.prod_eq_zero (hST hi) h0.symm)).trans_le
      (Finset.single_le_sum (f := fun s ↦ ∏ i ∈ s, κ i)
        (fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hκ i)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩)))
    (Nat.cast_pos.mpr (Nat.choose_pos (hrt.trans htn)))

/-- **Maclaurin's inequality** for normalized elementary symmetric curvatures: for
$1 \le s \le t \le n$ and $\kappa_i \ge 0$, $E_t(\kappa)^{1/t} \le E_s(\kappa)^{1/s}$. -/
theorem maclaurin_normElemSymm {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (htn : t ≤ n)
    {κ : Fin n → ℝ} (hκ : ∀ i, 0 ≤ κ i) :
    normElemSymm t κ ^ (1 / (t : ℝ)) ≤ normElemSymm s κ ^ (1 / (s : ℝ)) := by
  by_cases ht0 : normElemSymm t κ = 0
  · rw [ht0, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
    exact Real.rpow_nonneg (normElemSymm_nonneg s hκ) _
  · have ht_pos : 0 < normElemSymm t κ := lt_of_le_of_ne (normElemSymm_nonneg t hκ) (Ne.symm ht0)
    let p : ℕ → ℝ := fun r ↦ normElemSymm r κ
    have hp_pos : ∀ r ≤ t, 0 < p r := fun r hrt ↦ normElemSymm_pos_of_le_of_pos hrt htn hκ ht_pos
    have hratio_anti : ∀ r : ℕ, 1 ≤ r → r < t → p (r + 1) / p r ≤ p r / p (r - 1) := by
      intro r hr1 hrt; rw [div_le_div_iff₀ (hp_pos r hrt.le) (hp_pos (r - 1) (by omega))]
      have hnewt : p (r - 1) * p (r + 1) ≤ p r ^ 2 := by
        simpa only [p, normElemSymm_def, elemSymmCurv_def] using
          TauCeti.PDE.newton_ineq_esymm hr1 (hrt.trans_le htn) κ
      linarith [sq (p r)]
    have hratio_le : ∀ a r : ℕ, 1 ≤ a → a ≤ r → r < t → p (r + 1) / p r ≤ p a / p (a - 1) := by
      intro a r ha har hrt; induction r with
      | zero => omega
      | succ r ih =>
        exact (eq_or_lt_of_le har).elim (fun h ↦ h ▸ hratio_anti (r + 1) (by omega) hrt)
          fun _ ↦ (hratio_anti (r + 1) (by omega) hrt).trans (ih (by omega) (by omega))
    have hstep : ∀ r : ℕ, 1 ≤ r → r < t →
        p (r + 1) ^ (1 / ((r + 1 : ℕ) : ℝ)) ≤ p r ^ (1 / (r : ℝ)) := by
      intro r hr1 hrt
      have hpow_le : (p (r + 1) / p r) ^ r ≤ p r := by
        suffices htele : ∀ m : ℕ, 1 ≤ m → m ≤ r → (p (r + 1) / p r) ^ m ≤ p m from
          htele r hr1 le_rfl
        intro m hm1 hmr; induction m with
        | zero => omega
        | succ m' ihm =>
          rcases Nat.eq_zero_or_pos m' with rfl | hm'1
          · simpa [p] using hratio_le 1 r le_rfl (by omega) hrt
          · rw [pow_succ]
            simpa [Nat.add_sub_cancel, mul_div_cancel₀ _ (hp_pos m' (by omega)).ne'] using
              mul_le_mul (ihm hm'1 (by omega)) (hratio_le (m' + 1) r (by omega) hmr hrt)
                (div_nonneg (hp_pos (r + 1) (by omega)).le (hp_pos r hrt.le).le)
                (hp_pos m' (by omega)).le
      have hpr_pos : 0 < p r := hp_pos r hrt.le
      have hpr1_pos : 0 < p (r + 1) := hp_pos (r + 1) (by omega)
      rw [div_pow, div_le_iff₀ (pow_pos hpr_pos r), ← pow_succ'] at hpow_le
      have hrpow := Real.rpow_le_rpow (pow_nonneg hpr1_pos.le r) hpow_le
        (show (0 : ℝ) ≤ 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) by positivity)
      rwa [← Real.rpow_natCast (p (r + 1)) r, ← Real.rpow_mul hpr1_pos.le,
        ← Real.rpow_natCast (p r) (r + 1), ← Real.rpow_mul hpr_pos.le,
        show (r : ℝ) * (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) = 1 / ((r + 1 : ℕ) : ℝ) by
          field_simp [Nat.cast_ne_zero.mpr (show r ≠ 0 by omega)],
        show ((r + 1 : ℕ) : ℝ) * (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) = 1 / (r : ℝ) by
          field_simp [Nat.cast_ne_zero.mpr (show r + 1 ≠ 0 by omega)]] at hrpow
    suffices hdesc : ∀ m : ℕ, s + m ≤ t →
        p (s + m) ^ (1 / ((s + m : ℕ) : ℝ)) ≤ p s ^ (1 / (s : ℝ)) by
      simpa only [Nat.add_sub_of_le hst] using hdesc (t - s) (by omega)
    intro m; induction m with
    | zero => intro _; simp
    | succ m ihm => intro hm; exact (hstep (s + m) (by omega) (by omega)).trans (ihm (by omega))

/-- Adjacent-degree Maclaurin inequality $E_k(\kappa)^{(k - 1)/k} \le E_{k-1}(\kappa)$. -/
theorem normElemSymm_pow_le_pred {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {κ : Fin n → ℝ} (hκ : ∀ i, 0 ≤ κ i) :
    normElemSymm k κ ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ normElemSymm (k - 1) κ := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp
  · have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (normElemSymm_nonneg k hκ) _)
      (maclaurin_normElemSymm (s := k - 1) (t := k) (by omega) (by omega) hkn hκ) hkm1_pos.le
    rwa [← Real.rpow_mul (normElemSymm_nonneg k hκ),
      ← Real.rpow_mul (normElemSymm_nonneg (k - 1) hκ), one_div_mul_cancel hkm1_pos.ne',
      Real.rpow_one, show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub hk1, Nat.cast_one],
      one_div_mul_eq_div] at hpow

/-- Equality characterization in Maclaurin's inequality against $E_1$: for $2 \le k \le n$ and
$\kappa_i \ge 0$, $E_k(\kappa)^{1/k} = E_1(\kappa)$ iff all principal curvatures coincide. -/
theorem maclaurin_normElemSymm_one_eq_iff {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {κ : Fin n → ℝ} (hκ : ∀ i, 0 ≤ κ i) :
    normElemSymm k κ ^ (1 / (k : ℝ)) = normElemSymm 1 κ ↔ ∀ i j : Fin n, κ i = κ j := by
  have hn2 : 2 ≤ n := hk2.trans hkn
  refine ⟨fun heq ↦ ?_, fun hall ↦ ?_⟩
  · have h1 := maclaurin_normElemSymm (s := 2) (t := k) (by omega) hk2 hkn hκ
    have h2 : normElemSymm 2 κ ^ (1 / (2 : ℝ)) ≤ normElemSymm 1 κ := by
      simpa using maclaurin_normElemSymm (s := 1) (t := 2) le_rfl (by omega) hn2 hκ
    have hsq : (normElemSymm 2 κ ^ (1 / (2 : ℝ))) ^ (2 : ℕ) = normElemSymm 1 κ ^ 2 := by
      rw [le_antisymm h2 (heq ▸ h1)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (normElemSymm_nonneg 2 hκ),
      show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
    exact (normElemSymm_two_eq_sq_one_iff hn2 κ).mp hsq
  · let i₀ : Fin n := ⟨0, by omega⟩
    rw [show κ = fun _ : Fin n ↦ κ i₀ from funext fun i ↦ hall i i₀,
      normElemSymm_const hkn, normElemSymm_const (by omega), pow_one,
      ← Real.rpow_natCast (κ i₀) k, ← Real.rpow_mul (hκ i₀),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

end NormElemSymm

/-! ### Generalized Principal Curvature Densities on $[0, \infty]^n$ -/

section GeneralizedCurvDensity
variable {n : ℕ}
/-- Compactified sine-like principal curvature coordinate $t / \sqrt{1 + t^2}$ on $[0, \infty]$. -/
def curvSin (t : ℝ≥0∞) : ℝ := if t = ⊤ then 1 else t.toReal / Real.sqrt (1 + t.toReal ^ 2)

/-- Compactified cosine-like coordinate $1 / \sqrt{1 + t^2}$ on $[0, \infty]$. -/
def curvCos (t : ℝ≥0∞) : ℝ := if t = ⊤ then 0 else 1 / Real.sqrt (1 + t.toReal ^ 2)

theorem curvSin_def (t : ℝ≥0∞) :
    curvSin t = if t = ⊤ then 1 else t.toReal / Real.sqrt (1 + t.toReal ^ 2) := by rfl

theorem curvCos_def (t : ℝ≥0∞) :
    curvCos t = if t = ⊤ then 0 else 1 / Real.sqrt (1 + t.toReal ^ 2) := by rfl

@[simp, grind =] theorem curvSin_top : curvSin ⊤ = 1 := by simp [curvSin]

@[simp, grind =] theorem curvCos_top : curvCos ⊤ = 0 := by simp [curvCos]

@[simp, grind =] theorem curvSin_coe (x : NNReal) :
    curvSin (x : ℝ≥0∞) = (x : ℝ) / Real.sqrt (1 + (x : ℝ) ^ 2) := by simp [curvSin]

@[simp, grind =] theorem curvCos_coe (x : NNReal) :
    curvCos (x : ℝ≥0∞) = 1 / Real.sqrt (1 + (x : ℝ) ^ 2) := by simp [curvCos]

/-- Nonnegativity of `curvSin` on $[0, \infty]$. -/
theorem curvSin_nonneg (t : ℝ≥0∞) : 0 ≤ curvSin t := by
  rw [curvSin_def]; split_ifs
  exacts [zero_le_one, div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)]

/-- Nonnegativity of `curvCos` on $[0, \infty]$. -/
theorem curvCos_nonneg (t : ℝ≥0∞) : 0 ≤ curvCos t := by
  rw [curvCos_def]; split_ifs; exacts [le_rfl, div_nonneg zero_le_one (Real.sqrt_nonneg _)]

/-- Positivity characterization: `curvCos t > 0` iff $t \neq \infty$. -/
theorem curvCos_pos_iff (t : ℝ≥0∞) : 0 < curvCos t ↔ t ≠ ⊤ := by
  rw [curvCos_def]; split_ifs with h
  · simp [h]
  · exact ⟨fun _ ↦ h, fun _ ↦ div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))⟩

/-- For $t \ge 1$ in $[0, \infty]$, `curvSin t - curvCos t` is nonnegative. -/
theorem curvSin_sub_curvCos_nonneg_of_one_le {t : ℝ≥0∞} (ht : 1 ≤ t) :
    0 ≤ curvSin t - curvCos t := by
  rw [curvSin_def, curvCos_def]; split_ifs with h
  · norm_num
  · rw [← sub_div]
    have h1 : (1 : ℝ) ≤ t.toReal := by simpa using ENNReal.toReal_mono h ht
    exact div_nonneg (by linarith) (Real.sqrt_nonneg _)

/-- Pythagorean identity $\sin^2\theta(t) + \cos^2\theta(t) = 1$ on $[0, \infty]$. -/
theorem curvSin_sq_add_curvCos_sq (t : ℝ≥0∞) : curvSin t ^ 2 + curvCos t ^ 2 = 1 := by
  rw [curvSin_def, curvCos_def]; split_ifs
  · norm_num
  · have hpos : (0 : ℝ) < 1 + t.toReal ^ 2 := by positivity
    rw [div_pow, div_pow, Real.sq_sqrt hpos.le, one_pow, ← add_div, add_comm, div_self hpos.ne']

/-- Measurability of `curvSin` on $\mathbb{R}_{\ge 0}^\infty$. -/
theorem measurable_curvSin : Measurable curvSin :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (ENNReal.measurable_toReal.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.add (ENNReal.measurable_toReal.pow_const 2))))

/-- Measurability of `curvCos` on $\mathbb{R}_{\ge 0}^\infty$. -/
theorem measurable_curvCos : Measurable curvCos :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (measurable_const.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.add (ENNReal.measurable_toReal.pow_const 2))))

/-- The Kohlmann Jacobian factor $g(\kappa) = \prod_{i=1}^n \cos\theta(\kappa_i)$. -/
def curvJacobian (κ : Fin n → ℝ≥0∞) : ℝ := ∏ i : Fin n, curvCos (κ i)

theorem curvJacobian_def (κ : Fin n → ℝ≥0∞) : curvJacobian κ = ∏ i : Fin n, curvCos (κ i) := by rfl

/-- Nonnegativity of `curvJacobian` on $[0, \infty]^n$. -/
theorem curvJacobian_nonneg (κ : Fin n → ℝ≥0∞) : 0 ≤ curvJacobian κ :=
  Finset.prod_nonneg fun i _ ↦ curvCos_nonneg (κ i)

/-- Positivity characterization: `curvJacobian κ > 0` iff every principal curvature is finite. -/
theorem curvJacobian_pos_iff (κ : Fin n → ℝ≥0∞) :
    0 < curvJacobian κ ↔ ∀ i : Fin n, κ i ≠ ⊤ := by
  rw [curvJacobian_def]
  refine ⟨fun hpos i hi ↦ ?_,
    fun hfin ↦ Finset.prod_pos fun i _ ↦ (curvCos_pos_iff (κ i)).mpr (hfin i)⟩
  exact absurd (Finset.prod_eq_zero (f := fun j ↦ curvCos (κ j)) (Finset.mem_univ i)
    (by rw [hi, curvCos_top])) hpos.ne'

/-- If at least one generalized principal curvature equals $\infty$, then `curvJacobian κ = 0`. -/
theorem curvJacobian_eq_zero_of_exists_top {κ : Fin n → ℝ≥0∞} (h : ∃ i : Fin n, κ i = ⊤) :
    curvJacobian κ = 0 := by
  obtain ⟨i, hi⟩ := h; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, curvCos_top])

/-- Measurability of `curvJacobian` on $(\mathbb{R}_{\ge 0}^\infty)^n$. -/
theorem measurable_curvJacobian : Measurable (curvJacobian (n := n)) :=
  Finset.measurable_prod Finset.univ fun i _ ↦ measurable_curvCos.comp (measurable_pi_apply i)

/-- Generalized $k$-th curvature density $g(\kappa) E_k(\kappa)$ on $[0, \infty]^n$. -/
def curvDensity (k : ℕ) (κ : Fin n → ℝ≥0∞) : ℝ :=
  (Nat.choose n k : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    (∏ i ∈ S, curvSin (κ i)) * (∏ i ∈ Sᶜ, curvCos (κ i))

/-- Generalized $k$-th shifted curvature density $g(\kappa) \tilde{E}_k(\kappa)$. -/
def shiftedCurvDensity (k : ℕ) (κ : Fin n → ℝ≥0∞) : ℝ :=
  (Nat.choose n k : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    (∏ i ∈ S, (curvSin (κ i) - curvCos (κ i))) * (∏ i ∈ Sᶜ, curvCos (κ i))

theorem curvDensity_def (k : ℕ) (κ : Fin n → ℝ≥0∞) : curvDensity k κ = (Nat.choose n k : ℝ)⁻¹ *
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∏ i ∈ S, curvSin (κ i)) * (∏ i ∈ Sᶜ, curvCos (κ i)) := by rfl

theorem shiftedCurvDensity_def (k : ℕ) (κ : Fin n → ℝ≥0∞) : shiftedCurvDensity k κ =
    (Nat.choose n k : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∏ i ∈ S, (curvSin (κ i) - curvCos (κ i))) * (∏ i ∈ Sᶜ, curvCos (κ i)) := by rfl

@[simp, grind =] theorem curvDensity_zero (κ : Fin n → ℝ≥0∞) :
    curvDensity 0 κ = curvJacobian κ := by simp [curvDensity, curvJacobian]

@[simp, grind =] theorem shiftedCurvDensity_zero (κ : Fin n → ℝ≥0∞) :
    shiftedCurvDensity 0 κ = curvJacobian κ := by simp [shiftedCurvDensity, curvJacobian]

/-- Nonnegativity of `curvDensity k κ` on $[0, \infty]^n$. -/
theorem curvDensity_nonneg (k : ℕ) (κ : Fin n → ℝ≥0∞) : 0 ≤ curvDensity k κ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ curvSin_nonneg (κ i))
      (Finset.prod_nonneg fun i _ ↦ curvCos_nonneg (κ i)))

/-- Nonnegativity of `shiftedCurvDensity k κ` whenever $\kappa_i \ge 1$ for all $i$. -/
theorem shiftedCurvDensity_nonneg_of_one_le (k : ℕ) {κ : Fin n → ℝ≥0∞} (hκ : ∀ i, 1 ≤ κ i) :
    0 ≤ shiftedCurvDensity k κ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (Finset.prod_nonneg fun i _ ↦ curvSin_sub_curvCos_nonneg_of_one_le (hκ i))
      (Finset.prod_nonneg fun i _ ↦ curvCos_nonneg (κ i)))

private lemma curvDensity_factor_aux (k : ℕ) (κ : Fin n → ℝ≥0∞) (f g : Fin n → ℝ)
    (hfg : ∀ i, f i = g i * curvCos (κ i)) :
    (Nat.choose n k : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∏ i ∈ S, f i) * (∏ i ∈ Sᶜ, curvCos (κ i)) =
      curvJacobian κ * normElemSymm k g := by
  rw [normElemSymm_def, elemSymmCurv_def, div_eq_inv_mul]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∏ i ∈ S, f i) * (∏ i ∈ Sᶜ, curvCos (κ i)) = curvJacobian κ * ∏ i ∈ S, g i := fun S _ ↦ by
    rw [show ∏ i ∈ S, f i = (∏ i ∈ S, g i) * ∏ i ∈ S, curvCos (κ i) by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ hfg i,
      mul_assoc, Finset.prod_mul_prod_compl S (fun i ↦ curvCos (κ i)), ← curvJacobian_def, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring

/-- On finite principal curvatures, `curvDensity k κ` factors as $g(\kappa) E_k(\kappa)$. -/
theorem curvDensity_of_ne_top (k : ℕ) {κ : Fin n → ℝ≥0∞} (hκ : ∀ i, κ i ≠ ⊤) :
    curvDensity k κ = curvJacobian κ * normElemSymm k (fun i ↦ (κ i).toReal) :=
  curvDensity_factor_aux k κ (fun i ↦ curvSin (κ i)) (fun i ↦ (κ i).toReal) fun i ↦ by
    rw [curvSin_def, curvCos_def, ite_eq_right_iff.mpr fun h ↦ absurd h (hκ i),
      ite_eq_right_iff.mpr fun h ↦ absurd h (hκ i)]; ring

/-- On finite principal curvatures, `shiftedCurvDensity k κ` factors as
$g(\kappa) E_k(\kappa - \mathbf{1})$. -/
theorem shiftedCurvDensity_of_ne_top (k : ℕ) {κ : Fin n → ℝ≥0∞} (hκ : ∀ i, κ i ≠ ⊤) :
    shiftedCurvDensity k κ = curvJacobian κ * normElemSymm k (fun i ↦ (κ i).toReal - 1) :=
  curvDensity_factor_aux k κ (fun i ↦ curvSin (κ i) - curvCos (κ i))
    (fun i ↦ (κ i).toReal - 1) fun i ↦ by
      rw [curvSin_def, curvCos_def, ite_eq_right_iff.mpr fun h ↦ absurd h (hκ i),
        ite_eq_right_iff.mpr fun h ↦ absurd h (hκ i)]; ring

private lemma prod_compl_curvCos_eq_zero_of_not_subset (κ : Fin n → ℝ≥0∞) {S : Finset (Fin n)}
    (hnot : ¬ Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤) ⊆ S) :
    ∏ i ∈ Sᶜ, curvCos (κ i) = 0 := by
  obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hnot
  exact Finset.prod_eq_zero (Finset.mem_compl.mpr hiS)
    (by rw [(Finset.mem_filter.mp hiT).2, curvCos_top])

private lemma curvDensity_topCard_lt_aux {k : ℕ} {κ : Fin n → ℝ≥0∞} (f : Fin n → ℝ)
    (hk : k < (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)).card) :
    (Nat.choose n k : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∏ i ∈ S, f i) * (∏ i ∈ Sᶜ, curvCos (κ i)) = 0 := by
  rw [Finset.sum_eq_zero, mul_zero]; intro S hS
  have hnot : ¬ Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤) ⊆ S := fun hsub ↦ by
    have := (Finset.card_le_card hsub).trans_eq (Finset.mem_powersetCard.mp hS).2; omega
  rw [prod_compl_curvCos_eq_zero_of_not_subset κ hnot, mul_zero]

private lemma curvDensity_topCard_eq_aux (κ : Fin n → ℝ≥0∞) (f : Fin n → ℝ)
    (hf : ∀ i, κ i = ⊤ → f i = 1) :
    (Nat.choose n (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)).card : ℝ)⁻¹ *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard
          (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)).card,
        (∏ i ∈ S, f i) * (∏ i ∈ Sᶜ, curvCos (κ i)) =
      (Nat.choose n (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)).card : ℝ)⁻¹ *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ κ i ≠ ⊤), curvCos (κ i) := by
  set T := Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)
  congr 1; rw [Finset.sum_eq_single T]
  · rw [Finset.prod_eq_one fun i hi ↦ hf i (Finset.mem_filter.mp hi).2, one_mul,
      show Tᶜ = Finset.univ.filter (fun i : Fin n ↦ κ i ≠ ⊤) by ext i; simp [T]]
  · intro S hS hST
    have hnot : ¬ T ⊆ S := fun hsub ↦
      hST (Finset.eq_of_subset_of_card_le hsub (Finset.mem_powersetCard.mp hS).2.le).symm
    rw [prod_compl_curvCos_eq_zero_of_not_subset κ hnot, mul_zero]
  · intro hnot; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, rfl⟩) hnot

/-- Kohlmann singular-stratum vanishing for `curvDensity` when $k < \#\{i : \kappa_i = \infty\}$. -/
theorem curvDensity_eq_zero_of_lt_topCard {k : ℕ} {κ : Fin n → ℝ≥0∞}
    (hk : k < (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)).card) : curvDensity k κ = 0 :=
  curvDensity_topCard_lt_aux (fun i ↦ curvSin (κ i)) hk

/-- Kohlmann singular-stratum vanishing for `shiftedCurvDensity` when
$k < \#\{i : \kappa_i = \infty\}$. -/
theorem shiftedCurvDensity_eq_zero_of_lt_topCard {k : ℕ} {κ : Fin n → ℝ≥0∞}
    (hk : k < (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)).card) :
    shiftedCurvDensity k κ = 0 :=
  curvDensity_topCard_lt_aux (fun i ↦ curvSin (κ i) - curvCos (κ i)) hk

/-- Kohlmann singular-stratum evaluation for `curvDensity` at $r = \#\{i : \kappa_i = \infty\}$. -/
theorem curvDensity_eq_of_eq_topCard (κ : Fin n → ℝ≥0∞) :
    curvDensity (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)).card κ =
      (Nat.choose n (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)).card : ℝ)⁻¹ *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ κ i ≠ ⊤), curvCos (κ i) :=
  curvDensity_topCard_eq_aux κ (fun i ↦ curvSin (κ i)) fun _ hi ↦ by rw [hi, curvSin_top]

/-- Kohlmann singular-stratum evaluation for `shiftedCurvDensity` at
$r = \#\{i : \kappa_i = \infty\}$. -/
theorem shiftedCurvDensity_eq_of_eq_topCard (κ : Fin n → ℝ≥0∞) :
    shiftedCurvDensity (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)).card κ =
      (Nat.choose n (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)).card : ℝ)⁻¹ *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ κ i ≠ ⊤), curvCos (κ i) :=
  curvDensity_topCard_eq_aux κ (fun i ↦ curvSin (κ i) - curvCos (κ i))
    fun _ hi ↦ by rw [hi, curvSin_top, curvCos_top, sub_zero]

/-- Strict positivity of `shiftedCurvDensity` at $r = \#\{i : \kappa_i = \infty\}$. -/
theorem shiftedCurvDensity_pos_of_eq_topCard (κ : Fin n → ℝ≥0∞) :
    0 < shiftedCurvDensity (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)).card κ := by
  rw [shiftedCurvDensity_eq_of_eq_topCard]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤)).card ≤ n := by
    simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n ↦ κ i = ⊤))
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hcard)))
    (Finset.prod_pos fun i hi ↦ (curvCos_pos_iff (κ i)).mpr (Finset.mem_filter.mp hi).2)

/-- Exact global binomial shift identity on all of $[0, \infty]^n$ for $k \le n$. -/
theorem shiftedCurvDensity_eq_sum {k : ℕ} (hk : k ≤ n) (κ : Fin n → ℝ≥0∞) :
    shiftedCurvDensity k κ =
      ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - l) * (Nat.choose k l : ℝ) * curvDensity l κ :=
  inv_choose_sum_sub_prod hk (fun i ↦ curvSin (κ i)) (fun i ↦ curvCos (κ i))

/-- Exact shifted Minkowski integrand identity on $[0, \infty]^n$ for $1 \le r \le n$. -/
theorem shiftedMinkowski_integrand_eq_sum {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (C S : ℝ) (κ : Fin n → ℝ≥0∞) :
    (C - S) * shiftedCurvDensity (r - 1) κ - S * shiftedCurvDensity r κ =
      ∑ j ∈ Finset.Icc 1 r, (-1 : ℝ) ^ (r - j) * (Nat.choose (r - 1) (j - 1) : ℝ) *
        (C * curvDensity (j - 1) κ - S * curvDensity j κ) := by
  have h1 : shiftedCurvDensity (r - 1) κ = ∑ j ∈ Finset.Icc 1 r,
      (-1 : ℝ) ^ (r - j) * (Nat.choose (r - 1) (j - 1) : ℝ) * curvDensity (j - 1) κ := by
    rw [shiftedCurvDensity_eq_sum (by omega) κ, Nat.sub_add_cancel hr1]
    exact Finset.sum_bij (fun l _ ↦ l + 1)
      (fun l hl ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hl; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun l _ ↦ by rw [show r - 1 - l = r - (l + 1) by omega]; simp)
  have h2 : shiftedCurvDensity (r - 1) κ + shiftedCurvDensity r κ = ∑ j ∈ Finset.Icc 1 r,
      (-1 : ℝ) ^ (r - j) * (Nat.choose (r - 1) (j - 1) : ℝ) * curvDensity j κ := by
    rw [shiftedCurvDensity_eq_sum (by omega) κ, shiftedCurvDensity_eq_sum hrn κ,
      Nat.sub_add_cancel hr1, Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib,
      show Finset.range r = insert 0 (Finset.Ico 1 r) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 r)]
    have h0 : (-1 : ℝ) ^ (r - 1 - 0) * (Nat.choose (r - 1) 0 : ℝ) * curvDensity 0 κ +
        (-1 : ℝ) ^ (r - 0) * (Nat.choose r 0 : ℝ) * curvDensity 0 κ = 0 := by
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [show (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) by
        conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ]
        ring]; ring
    rw [h0, zero_add, show Finset.Icc 1 r = insert r (Finset.Ico 1 r) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp : r ∉ Finset.Ico 1 r), add_comm]
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun j hj ↦ ?_)
    obtain ⟨hj1, hjr⟩ := Finset.mem_Ico.mp hj
    have hnat := Nat.choose_succ_succ (r - 1) (j - 1)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hr1,
      Nat.sub_add_cancel hj1] at hnat
    rw [show (-1 : ℝ) ^ (r - 1 - j) = -((-1 : ℝ) ^ (r - j)) by
        rw [show r - j = (r - 1 - j) + 1 by omega, pow_succ]; ring,
      show (Nat.choose r j : ℝ) = (Nat.choose (r - 1) (j - 1) : ℝ) + (Nat.choose (r - 1) j : ℝ)
        from by exact_mod_cast hnat]; ring
  rw [show (C - S) * shiftedCurvDensity (r - 1) κ - S * shiftedCurvDensity r κ =
      C * shiftedCurvDensity (r - 1) κ - S * (shiftedCurvDensity (r - 1) κ + shiftedCurvDensity r κ)
      by ring, h2, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Measurability of `curvDensity k` on $(\mathbb{R}_{\ge 0}^\infty)^n$. -/
theorem measurable_curvDensity (k : ℕ) : Measurable (curvDensity (n := n) k) :=
  measurable_const.mul (Finset.measurable_sum _ fun S _ ↦
    (Finset.measurable_prod S fun i _ ↦ measurable_curvSin.comp (measurable_pi_apply i)).mul
      (Finset.measurable_prod Sᶜ fun i _ ↦ measurable_curvCos.comp (measurable_pi_apply i)))

/-- Measurability of `shiftedCurvDensity k` on $(\mathbb{R}_{\ge 0}^\infty)^n$. -/
theorem measurable_shiftedCurvDensity (k : ℕ) : Measurable (shiftedCurvDensity (n := n) k) :=
  measurable_const.mul (Finset.measurable_sum _ fun S _ ↦
    (Finset.measurable_prod S fun i _ ↦
        (measurable_curvSin.sub measurable_curvCos).comp (measurable_pi_apply i)).mul
      (Finset.measurable_prod Sᶜ fun i _ ↦ measurable_curvCos.comp (measurable_pi_apply i)))

/-- Concrete `[Nontrivial]` singular-stratum witness on `Fin 2 → ℝ≥0∞` at $\kappa = (\infty, 1)$. -/
private theorem exists_curvDensity_singular_witness :
    ∃ κ : Fin 2 → ℝ≥0∞,
      curvJacobian κ = 0 ∧ shiftedCurvDensity 0 κ = 0 ∧ 0 < shiftedCurvDensity 1 κ := by
  let κ : Fin 2 → ℝ≥0∞ := ![⊤, (1 : ℝ≥0∞)]
  have hcard : (Finset.univ.filter (fun i : Fin 2 ↦ κ i = ⊤)).card = 1 := by
    rw [show Finset.univ.filter (fun i : Fin 2 ↦ κ i = ⊤) = {0} by ext i; fin_cases i <;> simp [κ]]
    simp
  have h0 : curvJacobian κ = 0 := curvJacobian_eq_zero_of_exists_top ⟨0, rfl⟩
  exact ⟨κ, h0, by simpa using h0,
    by simpa only [hcard] using shiftedCurvDensity_pos_of_eq_topCard κ⟩

/-- Concrete `[Nontrivial]` finite-curvature witness on `Fin 2 → ℝ≥0∞` at $\kappa = (2, 2)$. -/
private theorem exists_curvDensity_finite_witness :
    ∃ κ : Fin 2 → ℝ≥0∞, 0 < curvJacobian κ ∧ 0 < shiftedCurvDensity 2 κ := by
  let κ : Fin 2 → ℝ≥0∞ := fun _ ↦ (2 : ℝ≥0∞)
  have hfin : ∀ i : Fin 2, κ i ≠ ⊤ := fun _ ↦ by simp [κ]
  have hjac : 0 < curvJacobian κ := (curvJacobian_pos_iff κ).mpr hfin
  refine ⟨κ, hjac, ?_⟩
  rw [shiftedCurvDensity_of_ne_top 2 hfin]
  exact mul_pos hjac (normElemSymm_pos le_rfl fun _ ↦ by norm_num [κ])

end GeneralizedCurvDensity

/-! ### Alternating Binomial and Modified Quermassintegral Combinatorial Identities -/

section ModifiedQuermass
/-- Alternating binomial transform $\tilde{W}_k = \sum_{i=0}^k (-1)^{k-i} \binom{k}{i} W_i$. -/
def modifiedQuermass (W : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * W i

theorem modifiedQuermass_def (W : ℕ → ℝ) (k : ℕ) :
    modifiedQuermass W k =
      ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * W i := by rfl

@[simp, grind =] theorem modifiedQuermass_zero (W : ℕ → ℝ) : modifiedQuermass W 0 = W 0 := by
  simp [modifiedQuermass]

@[simp, grind =] theorem modifiedQuermass_one (W : ℕ → ℝ) : modifiedQuermass W 1 = W 1 - W 0 := by
  rw [modifiedQuermass_def, Finset.sum_range_succ, Finset.sum_range_one]; norm_num; ring

/-- Exact combinatorial identity expressing the alternating binomial transform of hyperbolic
quermassintegral variational terms in terms of `modifiedQuermass W k` and
`modifiedQuermass W (k + 1)`. -/
theorem modifiedQuermass_linear_comb (n k : ℕ) (W : ℕ → ℝ) :
    ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) *
        (((n : ℝ) - (i : ℝ)) * W (i + 1) + if i = 0 then 0 else (i : ℝ) * W (i - 1)) =
      ((n : ℝ) - 2 * (k : ℝ)) * modifiedQuermass W k +
        ((n : ℝ) - (k : ℝ)) * modifiedQuermass W (k + 1) := by
  have hfirst : ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * ((n : ℝ) - (i : ℝ)) * W (i + 1) =
      ∑ j ∈ Finset.range (k + 2), (if j = 0 then 0 else (-1 : ℝ) ^ (k + 1 - j) *
        (Nat.choose k (j - 1) : ℝ) * ((n : ℝ) - ((j - 1 : ℕ) : ℝ))) * W j := by
    symm; rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show k + 1 - (i + 1) = k - i by omega]
  have hsecond : ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) *
        (if i = 0 then 0 else (i : ℝ) * W (i - 1)) =
      ∑ j ∈ Finset.range (k + 2),
        ((-1 : ℝ) ^ (k + 1 - j) * (Nat.choose k (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * W j := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    symm; rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.choose_eq_zero_of_lt (show k < k + 1 by omega),
      Nat.choose_eq_zero_of_lt (show k < k + 1 + 1 by omega)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_range.mp hj
      rw [show k + 1 - j = k - (j + 1) + 2 by omega, pow_add]; norm_num; ring
  rw [show ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) *
        (((n : ℝ) - (i : ℝ)) * W (i + 1) + if i = 0 then 0 else (i : ℝ) * W (i - 1)) =
      (∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * ((n : ℝ) - (i : ℝ)) * W (i + 1)) +
        ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) *
          (if i = 0 then 0 else (i : ℝ) * W (i - 1)) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hfirst, hsecond, ← Finset.sum_add_distrib, modifiedQuermass_def, modifiedQuermass_def,
    Finset.mul_sum, Finset.mul_sum,
    show ∑ i ∈ Finset.range (k + 1),
        ((n : ℝ) - 2 * (k : ℝ)) * ((-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * W i) =
      ∑ j ∈ Finset.range (k + 2),
        ((n : ℝ) - 2 * (k : ℝ)) * ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * W j) by
      symm; rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (show k < k + 1 by omega)]; simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) with rfl | hjk
  · rw [Nat.choose_eq_zero_of_lt (show k < k + 1 + 1 by omega),
      Nat.choose_eq_zero_of_lt (show k < k + 1 by omega)]; simp
  · have hjk_le : j ≤ k := Nat.lt_succ_iff.mp hjk
    have hpow : (-1 : ℝ) ^ (k - j) = -((-1 : ℝ) ^ (k + 1 - j)) := by
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]; ring
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [↓reduceIte, zero_mul, zero_add, Nat.choose_one_right, Nat.cast_one, mul_one,
        Nat.choose_zero_right, hpow]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjpos.ne']
      have hpascal : (Nat.choose (k + 1) j : ℝ) =
          (Nat.choose k (j - 1) : ℝ) + (Nat.choose k j : ℝ) := by
        have hnat := Nat.choose_succ_succ k (j - 1)
        rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hjpos] at hnat
        exact_mod_cast hnat
      have habs1 : (Nat.choose k (j + 1) : ℝ) * ((j : ℝ) + 1) =
          ((k : ℝ) - (j : ℝ)) * (Nat.choose k j : ℝ) := by
        rw [show (Nat.choose k (j + 1) : ℝ) * ((j : ℝ) + 1) =
            (Nat.choose k j : ℝ) * ((k - j : ℕ) : ℝ) by exact_mod_cast Nat.choose_succ_right_eq k j,
          Nat.cast_sub hjk_le]; ring
      have habs2 : (Nat.choose k (j - 1) : ℝ) * (((k : ℝ) - (j : ℝ)) + 1) =
          (j : ℝ) * (Nat.choose k j : ℝ) := by
        have hnat := Nat.choose_succ_right_eq k (j - 1); rw [Nat.sub_add_cancel hjpos] at hnat
        have hc : (Nat.choose k j : ℝ) * (j : ℝ) =
            (Nat.choose k (j - 1) : ℝ) * ((k - (j - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [show k - (j - 1) = k - j + 1 by omega, Nat.cast_add, Nat.cast_sub hjk_le,
          Nat.cast_one] at hc
        linarith
      rw [show ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 by rw [Nat.cast_sub hjpos, Nat.cast_one],
        show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; rfl, hpascal, hpow]
      have hcoeff : (Nat.choose k (j - 1) : ℝ) * ((n : ℝ) - ((j : ℝ) - 1)) +
          (Nat.choose k (j + 1) : ℝ) * ((j : ℝ) + 1) =
          ((n : ℝ) - (k : ℝ)) * ((Nat.choose k (j - 1) : ℝ) + (Nat.choose k j : ℝ)) -
            ((n : ℝ) - 2 * (k : ℝ)) * (Nat.choose k j : ℝ) := by linarith
      linear_combination (-1 : ℝ) ^ (k + 1 - j) * W j * hcoeff

/-- Top-degree ($k = n$) specialization of `modifiedQuermass_linear_comb` with volume $\omega$. -/
theorem modifiedQuermass_top_comb {n : ℕ} (hn : 1 ≤ n) (ω : ℝ) (W : ℕ → ℝ) :
    (-1 : ℝ) ^ n * ((n : ℝ) * W 1) + (ω + (n : ℝ) * W (n - 1)) +
        ∑ i ∈ Finset.Ico 1 n, (-1 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ) *
          (((n : ℝ) - (i : ℝ)) * W (i + 1) + (i : ℝ) * W (i - 1)) =
      ω - (n : ℝ) * modifiedQuermass W n := by
  have hcomb := modifiedQuermass_linear_comb n n W
  rw [Finset.sum_range_succ, show Finset.range n = insert 0 (Finset.Ico 1 n) by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 n),
    Finset.sum_congr rfl (fun i hi ↦ by
      have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
      simp [hi0] : ∀ i ∈ Finset.Ico 1 n,
        (-1 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ) *
          (((n : ℝ) - (i : ℝ)) * W (i + 1) + if i = 0 then 0 else (i : ℝ) * W (i - 1)) =
        (-1 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ) *
          (((n : ℝ) - (i : ℝ)) * W (i + 1) + (i : ℝ) * W (i - 1)))] at hcomb
  have hn0 : n ≠ 0 := by omega
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, sub_zero,
    ↓reduceIte, add_zero, Nat.sub_self, pow_zero, Nat.choose_self, one_mul, sub_self, zero_mul,
    zero_add, ite_eq_right_iff.mpr fun h ↦ absurd h hn0] at hcomb
  linarith

end ModifiedQuermass

/-! ### Shifted Gauss Curvature Speed and Codazzi Gradient Nonpositivity -/

section ShiftedGaussSpeed
variable {n : ℕ}
/-- The shifted Gauss curvature speed $\Psi(s) = (\prod_{i=1}^n s_i)^{\alpha / n}$. -/
def shiftedGaussSpeed (α : ℝ) (s : Fin n → ℝ) : ℝ := (∏ i : Fin n, s i) ^ (α / (n : ℝ))

theorem shiftedGaussSpeed_def (α : ℝ) (s : Fin n → ℝ) :
    shiftedGaussSpeed α s = (∏ i : Fin n, s i) ^ (α / (n : ℝ)) := by rfl

/-- Strict positivity of `shiftedGaussSpeed α s` when all shifted curvatures are positive. -/
theorem shiftedGaussSpeed_pos (α : ℝ) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    0 < shiftedGaussSpeed α s := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hs i) _

/-- On constant positive shifted curvatures $s \equiv c > 0$ ($n \neq 0$),
$\Psi(c,\dots,c) = c^\alpha$. -/
theorem shiftedGaussSpeed_const (hn : n ≠ 0) (α : ℝ) {c : ℝ} (hc : 0 < c) :
    shiftedGaussSpeed α (fun _ : Fin n ↦ c) = c ^ α := by
  rw [shiftedGaussSpeed_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast c n, ← Real.rpow_mul hc.le, mul_div_cancel₀ α (Nat.cast_ne_zero.mpr hn)]

/-- Power-inversion identity $\Psi(s)^{1/\alpha} = (\prod_i s_i)^{1/n}$ for $\alpha > 0$ and
$s_i \ge 0$. -/
theorem shiftedGaussSpeed_rpow_inv {α : ℝ} (hα : 0 < α) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) :
    shiftedGaussSpeed α s ^ (1 / α) = (∏ i : Fin n, s i) ^ (1 / (n : ℝ)) := by
  rw [shiftedGaussSpeed_def, ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ hs i)]
  congr 1; field_simp [hα.ne']

/-- AM–GM comparison $\Psi(s)^{1/\alpha} \le E_1(s)$ for $n \neq 0$, $\alpha > 0$, $s_i \ge 0$. -/
theorem shiftedGaussSpeed_rpow_le_normElemSymm_one (hn : n ≠ 0) {α : ℝ} (hα : 0 < α)
    {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) :
    shiftedGaussSpeed α s ^ (1 / α) ≤ normElemSymm 1 s := by
  rw [shiftedGaussSpeed_rpow_inv hα hs, ← normElemSymm_self s]
  simpa only [Nat.cast_one, div_one, Real.rpow_one] using
    maclaurin_normElemSymm (s := 1) (t := n) le_rfl (Nat.one_le_iff_ne_zero.mpr hn) le_rfl hs

/-- Euler homogeneity identity $\sum_k (\frac{\alpha}{n}\Psi s_k^{-1}) s_k = \alpha\Psi$. -/
theorem shiftedGaussSpeed_euler_sum (hn : n ≠ 0) (α Ψ : ℝ) {s : Fin n → ℝ} (hs : ∀ k, s k ≠ 0) :
    ∑ k : Fin n, ((α / (n : ℝ)) * Ψ * (s k)⁻¹) * s k = α * Ψ := by
  simp_rw [show ∀ k : Fin n, ((α / (n : ℝ)) * Ψ * (s k)⁻¹) * s k = (α / (n : ℝ)) * Ψ from
    fun k ↦ by rw [mul_assoc, inv_mul_cancel₀ (hs k), mul_one]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn]

/-- Trace identity $\sum_k \frac{\alpha}{n}\Psi s_k^{-1} = \frac{\alpha}{n}\Psi\sum_k s_k^{-1}$. -/
theorem shiftedGaussSpeed_trace_sum (α Ψ : ℝ) (s : Fin n → ℝ) :
    ∑ k : Fin n, ((α / (n : ℝ)) * Ψ * (s k)⁻¹) = (α / (n : ℝ)) * Ψ * ∑ k : Fin n, (s k)⁻¹ := by
  rw [Finset.mul_sum]

/-- Quadratic contraction identity $\sum_k (\frac{\alpha}{n}\Psi s_k^{-1}) s_k^2
= \alpha \Psi E_1(s)$. -/
theorem shiftedGaussSpeed_quad_sum (α Ψ : ℝ) {s : Fin n → ℝ} (hs : ∀ k, s k ≠ 0) :
    ∑ k : Fin n, ((α / (n : ℝ)) * Ψ * (s k)⁻¹) * s k ^ 2 = α * Ψ * normElemSymm 1 s := by
  simp_rw [show ∀ k : Fin n,
      ((α / (n : ℝ)) * Ψ * (s k)⁻¹) * s k ^ 2 = ((α / (n : ℝ)) * Ψ) * s k from fun k ↦ by
    rw [sq, ← mul_assoc, mul_assoc ((α / (n : ℝ)) * Ψ), inv_mul_cancel₀ (hs k), mul_one]]
  rw [← Finset.mul_sum, normElemSymm_one]; ring

/-- Inverse-concavity gradient nonpositivity in slice-indexed form for $\alpha \ge 0$ and
$b_k \ge 0$. -/
theorem shiftedGauss_grad_nonpos {α : ℝ} (hα : 0 ≤ α) {b : Fin n → ℝ} (hb : ∀ k, 0 ≤ b k)
    (i₀ : Fin n) (dS : Fin n → Fin n → Fin n → ℝ) :
    (b i₀) ^ 2 * (∑ k : Fin n, b k * (dS k i₀ i₀) ^ 2) -
      b i₀ * (∑ k : Fin n, ∑ p : Fin n, b k * b p * (dS k i₀ p) ^ 2) -
      (α / (n : ℝ)) * b i₀ * (∑ k : Fin n, b k * dS i₀ k k) ^ 2 ≤ 0 := by
  have hdom : b i₀ * (∑ k : Fin n, b k * (dS k i₀ i₀) ^ 2) ≤
      ∑ k : Fin n, ∑ p : Fin n, b k * b p * (dS k i₀ p) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    linarith [Finset.single_le_sum (f := fun p ↦ b k * b p * (dS k i₀ p) ^ 2)
      (fun p _ ↦ mul_nonneg (mul_nonneg (hb k) (hb p)) (sq_nonneg _)) (Finset.mem_univ i₀)]
  linarith [mul_le_mul_of_nonneg_left hdom (hb i₀), sq (b i₀),
    mul_nonneg (mul_nonneg (div_nonneg hα (Nat.cast_nonneg n)) (hb i₀))
      (sq_nonneg (∑ k : Fin n, b k * dS i₀ k k))]

/-- Inverse-concavity Codazzi gradient nonpositivity under Codazzi symmetry
$dS_{k,i_0,i_0} = dS_{i_0,k,i_0}$ for all $k$. -/
theorem shiftedGauss_codazzi_grad_nonpos {α : ℝ} (hα : 0 ≤ α) {b : Fin n → ℝ}
    (hb : ∀ k, 0 ≤ b k) (i₀ : Fin n) {dS : Fin n → Fin n → Fin n → ℝ}
    (hCodazzi : ∀ k : Fin n, dS k i₀ i₀ = dS i₀ k i₀) :
    (b i₀) ^ 2 * (∑ k : Fin n, b k * (dS k i₀ i₀) ^ 2) -
      b i₀ * (∑ k : Fin n, ∑ p : Fin n, b k * b p * (dS i₀ k p) ^ 2) -
      (α / (n : ℝ)) * b i₀ * (∑ k : Fin n, b k * dS i₀ k k) ^ 2 ≤ 0 := by
  have hdom : b i₀ * (∑ k : Fin n, b k * (dS k i₀ i₀) ^ 2) ≤
      ∑ k : Fin n, ∑ p : Fin n, b k * b p * (dS i₀ k p) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_; rw [hCodazzi k]
    linarith [Finset.single_le_sum (f := fun p ↦ b k * b p * (dS i₀ k p) ^ 2)
      (fun p _ ↦ mul_nonneg (mul_nonneg (hb k) (hb p)) (sq_nonneg _)) (Finset.mem_univ i₀)]
  have hbi₀ : 0 ≤ b i₀ := hb i₀
  have hsq : 0 ≤ (α / (n : ℝ)) * b i₀ * (∑ k : Fin n, b k * dS i₀ k k) ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hdom hbi₀, sq (b i₀)]

end ShiftedGaussSpeed

/-! ### Power-Monotonicity $L^1$ Oscillation Bound -/

section PowerMonotoneOscillation
/-- Explicit far-regime constant $C_1(p, m) = (m^p (1 - 2^{-p}))^{-1}$. -/
def powerMonotoneFarConst (p m : ℝ) : ℝ := (m ^ p * (1 - (1 / 2 : ℝ) ^ p))⁻¹

theorem powerMonotoneFarConst_def (p m : ℝ) :
    powerMonotoneFarConst p m = (m ^ p * (1 - (1 / 2 : ℝ) ^ p))⁻¹ := by rfl

/-- Strict positivity of `powerMonotoneFarConst p m` for $p > 0$ and $m > 0$. -/
theorem powerMonotoneFarConst_pos {p m : ℝ} (hp : 0 < p) (hm : 0 < m) :
    0 < powerMonotoneFarConst p m := by
  rw [powerMonotoneFarConst_def]
  have hhalf : (1 / 2 : ℝ) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
  exact inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos hm p) (by linarith))

/-- Explicit near-regime constant $C_2(p, m, M) = (p \min((m/2)^{p-1}, (2M)^{p-1}))^{-1}$. -/
def powerMonotoneNearConst (p m M : ℝ) : ℝ := (p * min ((m / 2) ^ (p - 1)) ((2 * M) ^ (p - 1)))⁻¹

theorem powerMonotoneNearConst_def (p m M : ℝ) :
    powerMonotoneNearConst p m M = (p * min ((m / 2) ^ (p - 1)) ((2 * M) ^ (p - 1)))⁻¹ := by rfl

/-- Strict positivity of `powerMonotoneNearConst p m M` for $p > 0$, $m > 0$, and $M > 0$. -/
theorem powerMonotoneNearConst_pos {p m M : ℝ} (hp : 0 < p) (hm : 0 < m) (hM : 0 < M) :
    0 < powerMonotoneNearConst p m M := by
  rw [powerMonotoneNearConst_def]
  exact inv_pos.mpr (mul_pos hp (lt_min (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (by linarith) _)))

private lemma rpow_sub_mul_sub_nonneg {p a x : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ (x ^ p - a ^ p) * (x - a) :=
  (le_total a x).elim
    (fun h ↦ mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha h hp.le)) (sub_nonneg.mpr h))
    (fun h ↦ mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.rpow_le_rpow hx h hp.le)) (sub_nonpos.mpr h))

/-- Pointwise power-monotonicity oscillation bounds: for $p > 0$, $0 < m \le a \le M$, and
$x \ge 0$, the dissipation $(x^p - a^p)(x - a)$ controls $|x - a|$ in the far regime
($x \le a/2$ or $x \ge 2a$) and controls $(x - a)^2$ in the near regime ($a/2 \le x \le 2a$). -/
theorem abs_sub_le_power_monotone {p m a M x : ℝ} (hp : 0 < p) (hm : 0 < m)
    (hma : m ≤ a) (haM : a ≤ M) (hx : 0 ≤ x) :
    ((x ≤ a / 2 ∨ 2 * a ≤ x) →
        |x - a| ≤ powerMonotoneFarConst p m * ((x ^ p - a ^ p) * (x - a))) ∧
    ((a / 2 ≤ x ∧ x ≤ 2 * a) →
        (x - a) ^ 2 ≤ powerMonotoneNearConst p m M * ((x ^ p - a ^ p) * (x - a))) := by
  have ha : 0 < a := hm.trans_le hma
  refine ⟨fun hfar ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have hhalf_lt : (1 / 2 : ℝ) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
    rw [powerMonotoneFarConst_def, inv_mul_eq_div,
      le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hm p) (by linarith))]
    rcases hfar with hlo | hhi
    · have hxp : x ^ p ≤ a ^ p * (1 / 2 : ℝ) ^ p :=
        (Real.rpow_le_rpow hx hlo hp.le).trans_eq (by
          rw [show a / 2 = a * (1 / 2) by ring, Real.mul_rpow ha.le (by norm_num)])
      have hdiff : m ^ p * (1 - (1 / 2 : ℝ) ^ p) ≤ a ^ p - x ^ p := by
        nlinarith [Real.rpow_le_rpow hm.le hma hp.le]
      rw [abs_of_nonpos (sub_nonpos.mpr (by linarith : x ≤ a)),
        show (x ^ p - a ^ p) * (x - a) = (a ^ p - x ^ p) * (a - x) by ring]; nlinarith
    · have hxp : (2 : ℝ) ^ p * a ^ p ≤ x ^ p :=
        (Real.mul_rpow (by norm_num) ha.le).symm.trans_le
          (Real.rpow_le_rpow (by linarith) hhi hp.le)
      have hcmp : 1 - (1 / 2 : ℝ) ^ p ≤ (2 : ℝ) ^ p - 1 := by
        rw [one_div, Real.inv_rpow (by norm_num)]
        have hp2 : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
        linarith [show 0 ≤ ((2 : ℝ) ^ p - 1) ^ 2 / (2 : ℝ) ^ p by positivity,
          show ((2 : ℝ) ^ p - 1) ^ 2 / (2 : ℝ) ^ p =
            ((2 : ℝ) ^ p - 1) - (1 - ((2 : ℝ) ^ p)⁻¹) by field_simp [hp2.ne']]
      have hdiff : m ^ p * (1 - (1 / 2 : ℝ) ^ p) ≤ x ^ p - a ^ p :=
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm.le hma hp.le) (by linarith)).trans
          ((mul_le_mul_of_nonneg_left hcmp (Real.rpow_nonneg ha.le p)).trans (by linarith))
      rw [abs_of_nonneg (sub_nonneg.mpr (by linarith : a ≤ x))]; nlinarith
  · set c₀ : ℝ := p * min ((m / 2) ^ (p - 1)) ((2 * M) ^ (p - 1))
    have hM : 0 < M := ha.trans_le haM
    rw [powerMonotoneNearConst_def, inv_mul_eq_div, le_div_iff₀ (mul_pos hp
      (lt_min (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)))]
    have hslope : ∀ {u v : ℝ}, m / 2 ≤ u → u < v → v ≤ 2 * M → c₀ * (v - u) ≤ v ^ p - u ^ p := by
      intro u v hu huv hv; have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hu
      obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t : ℝ ↦ p * t ^ (p - 1)) huv
        (fun t ht ↦ (Real.continuousAt_rpow_const t p
          (Or.inl (hu_pos.trans_le ht.1).ne')).continuousWithinAt)
        (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hu_pos.trans ht.1).ne'))
      have hpow_ge : min ((m / 2) ^ (p - 1)) ((2 * M) ^ (p - 1)) ≤ ξ ^ (p - 1) :=
        (le_or_gt 0 (p - 1)).elim
          (fun hp1 ↦ (min_le_left _ _).trans
            (Real.rpow_le_rpow (by linarith) (hu.trans hξ.1.le) hp1))
          (fun hp1 ↦ (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos
            (lt_of_lt_of_le (by linarith) (hu.trans hξ.1.le)) (hξ.2.le.trans hv) hp1.le))
      exact (le_div_iff₀ (sub_pos.mpr huv)).mp (hξeq ▸ mul_le_mul_of_nonneg_left hpow_ge hp.le)
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · have h := hslope (by linarith : m / 2 ≤ x) hlt (by linarith : a ≤ 2 * M)
      rw [show (x ^ p - a ^ p) * (x - a) = (a ^ p - x ^ p) * (a - x) by ring]; nlinarith
    · simp
    · have h := hslope (by linarith : m / 2 ≤ a) hgt (by linarith : x ≤ 2 * M); nlinarith

private lemma sq_integral_le_measure_mul_integral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ}
    (hg : Integrable g μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, g x ^ 2 ∂μ := by
  by_cases hμ : μ.real Set.univ = 0
  · simp [Measure.measure_univ_eq_zero.mp
      ((ENNReal.toReal_eq_zero_iff (μ Set.univ)).mp hμ |>.resolve_right (measure_ne_top μ _))]
  · have hμ_pos : 0 < μ.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hμ)
    let c : ℝ := (∫ x, g x ∂μ) / μ.real Set.univ
    have hnonneg : 0 ≤ ∫ x, (g x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub : Integrable (fun x ↦ g x ^ 2 - (2 * c) * g x) μ := hg2.sub (hg.const_mul (2 * c))
    rw [show (fun x ↦ (g x - c) ^ 2) = fun x ↦ (g x ^ 2 - (2 * c) * g x) + c ^ 2 from
        funext fun x ↦ by ring, integral_add hsub (integrable_const _),
      integral_sub hg2 (hg.const_mul (2 * c)), integral_const_mul, integral_const, smul_eq_mul,
      show (∫ x, g x ^ 2 ∂μ) - 2 * c * (∫ x, g x ∂μ) + μ.real Set.univ * c ^ 2 =
        (∫ x, g x ^ 2 ∂μ) - (∫ x, g x ∂μ) ^ 2 / μ.real Set.univ by
        dsimp only [c]; field_simp [hμ_pos.ne']; ring] at hnonneg
    exact ((div_le_iff₀ hμ_pos).mp (by linarith)).trans_eq (mul_comm _ _)

/-- Integral power-monotonicity $L^1$ oscillation bound on any finite measure space $(X, \mu)$
with $\mu(X) \le V$: $\int_X |f - a|\,d\mu \le C_1 D + \sqrt{V C_2 D}$. -/
theorem integral_abs_sub_le_power_dissipation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {V p m a M : ℝ}
    (hμ : μ.real Set.univ ≤ V) (hp : 0 < p) (hm : 0 < m) (hma : m ≤ a) (haM : a ≤ M)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hd_int : Integrable (fun x ↦ (f x ^ p - a ^ p) * (f x - a)) μ) :
    ∫ x, |f x - a| ∂μ ≤
      powerMonotoneFarConst p m * (∫ x, (f x ^ p - a ^ p) * (f x - a) ∂μ) +
        Real.sqrt (V * powerMonotoneNearConst p m M *
          (∫ x, (f x ^ p - a ^ p) * (f x - a) ∂μ)) := by
  have ha : 0 < a := hm.trans_le hma; have hM : 0 < M := ha.trans_le haM
  set d : X → ℝ := fun x ↦ (f x ^ p - a ^ p) * (f x - a); set D : ℝ := ∫ x, d x ∂μ
  set C₁ : ℝ := powerMonotoneFarConst p m; set C₂ : ℝ := powerMonotoneNearConst p m M
  have hC₁ : 0 ≤ C₁ := (powerMonotoneFarConst_pos hp hm).le
  have hC₂ : 0 ≤ C₂ := (powerMonotoneNearConst_pos hp hm hM).le
  have hd_nn : ∀ x, 0 ≤ d x := fun x ↦ rpow_sub_mul_sub_nonneg hp ha.le (hf_nonneg x)
  let S : Set X := {x | a / 2 ≤ f x ∧ f x ≤ 2 * a}
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const hf_meas).inter (measurableSet_le hf_meas measurable_const)
  let gNear : X → ℝ := S.indicator fun x ↦ |f x - a|
  let gFar : X → ℝ := Sᶜ.indicator fun x ↦ |f x - a|
  have habs : Measurable fun x ↦ |f x - a| :=
    continuous_abs.measurable.comp (hf_meas.sub measurable_const)
  have hgNear_nn : ∀ x, 0 ≤ gNear x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) x
  have hgFar_nn : ∀ x, 0 ≤ gFar x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) x
  have hgNear_le : ∀ x, gNear x ≤ a := fun x ↦ by
    by_cases hx : x ∈ S
    · simp only [gNear, Set.indicator_of_mem hx, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · simp only [gNear, Set.indicator_of_notMem hx]; exact ha.le
  have hgFar_le : ∀ x, gFar x ≤ C₁ * d x := fun x ↦ by
    by_cases hx : x ∈ S
    · simp only [gFar, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
      exact mul_nonneg hC₁ (hd_nn x)
    · simp only [gFar, Set.indicator_of_mem (Set.mem_compl hx)]
      exact (abs_sub_le_power_monotone hp hm hma haM (hf_nonneg x)).1 (by
        by_contra hnot; push Not at hnot; exact hx ⟨hnot.1.le, hnot.2.le⟩)
  have hgNear_int : Integrable gNear μ :=
    (integrable_const a).mono' (habs.indicator hSm).aestronglyMeasurable
      (ae_of_all μ fun x ↦ (Real.norm_of_nonneg (hgNear_nn x)).trans_le (hgNear_le x))
  have hgNear_sq_int : Integrable (fun x ↦ gNear x ^ 2) μ :=
    (integrable_const (a ^ 2)).mono' ((habs.indicator hSm).pow_const 2).aestronglyMeasurable
      (ae_of_all μ fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (hgNear_nn x) (hgNear_le x) 2))
  have hgFar_int : Integrable gFar μ :=
    (hd_int.const_mul C₁).mono' (habs.indicator hSm.compl).aestronglyMeasurable
      (ae_of_all μ fun x ↦ (Real.norm_of_nonneg (hgFar_nn x)).trans_le (hgFar_le x))
  have hfar_bd : ∫ x, gFar x ∂μ ≤ C₁ * D :=
    (integral_mono hgFar_int (hd_int.const_mul C₁) hgFar_le).trans_eq (integral_const_mul C₁ d)
  have hnear_sq : ∀ x, gNear x ^ 2 ≤ C₂ * d x := fun x ↦ by
    by_cases hx : x ∈ S
    · simp only [gNear, Set.indicator_of_mem hx, sq_abs]
      exact (abs_sub_le_power_monotone hp hm hma haM (hf_nonneg x)).2 hx
    · simp only [gNear, Set.indicator_of_notMem hx, zero_pow two_ne_zero]
      exact mul_nonneg hC₂ (hd_nn x)
  have hnear_bd : ∫ x, gNear x ∂μ ≤ Real.sqrt (V * C₂ * D) :=
    Real.le_sqrt_of_sq_le ((sq_integral_le_measure_mul_integral_sq hgNear_int hgNear_sq_int).trans
      ((mul_le_mul_of_nonneg_right hμ (integral_nonneg fun _ ↦ sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left (integral_mono hgNear_sq_int (hd_int.const_mul C₂) hnear_sq)
          (measureReal_nonneg.trans hμ)).trans_eq (by rw [integral_const_mul]; ring))))
  rw [show (fun x ↦ |f x - a|) = fun x ↦ gFar x + gNear x from
      funext fun x ↦ by by_cases hx : x ∈ S <;> simp [gFar, gNear, hx],
    integral_add hgFar_int hgNear_int]; linarith

end PowerMonotoneOscillation
end PaperLib.Geometry.GeometricFlow
