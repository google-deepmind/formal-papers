module

public import PaperLib.Analysis.BanachLocalTheory.PisierSubmult

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic

/-!
# Maurey--Pisier Endpoint Embeddings and Dyadic Level Sets

Using the generalized Steinhaus moments and Pisier's submultiplicative constants `a_n`, `b_n` from
`PisierSubmult`, this module proves:

* dyadic level-set characterizations showing that `b_{n₀} ≤ n₀^α` (`α < 1/2`) implies `HasCotype`
  and `a_{n₀} ≤ n₀^α` (`α < 1/2`) implies `HasType`;
* `TauCeti.exists_piLp_top_embedding_of_no_finite_cotype`: the `cotypeIndex X = ∞` endpoint of
  Maurey--Pisier (`ℓ_∞^n(𝕜)` embeds `(1 ± ε)`-isometrically in `X`);
* `TauCeti.exists_piLp_one_embedding_of_no_nontrivial_type`: the `typeIndex X = 1` endpoint of
  Maurey--Pisier (`ℓ_1^n(𝕜)` embeds `(1 ± ε)`-isometrically in `X`).
-/

public section

noncomputable section

open Finset Real
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-! ### Section 1: Dyadic level-set characterizations of type and cotype -/

section DyadicLevelSets

variable {𝕜 X G : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [Fintype G] [AddCommGroup G]

/-- Finite geometric sum bound `∑ k ∈ range K, r ^ k ≤ (1 - r)⁻¹` for `0 ≤ r < 1`. -/
private lemma sum_geom_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ range K, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne]
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hrK : 0 ≤ r ^ K := pow_nonneg hr0 K
  have hrew : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
    field_simp [h1r.ne', sub_ne_zero.2 hr1.ne]; ring
  rw [hrew, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 h1r.le) (by linarith)

/-- Dyadic partition of the nonzero indices of a finite family `y : Fin m → X` bounded in norm by
`B > 0`: there exists `Kmax` such that each nonzero `y i` belongs to a unique dyadic shell
`A k = {i | 2^{-(k+1)} B < ‖y i‖ ≤ 2^{-k} B}` with `k < Kmax`. -/
private lemma exists_dyadic_level_partition {m : ℕ} (y : Fin m → X) {B : ℝ} (hB : 0 < B)
    (hle : ∀ i : Fin m, ‖y i‖ ≤ B) :
    ∃ Kmax : ℕ,
      let A : ℕ → Finset (Fin m) := fun k ↦
        univ.filter (fun i ↦ ((2 : ℝ) ^ (k + 1))⁻¹ * B < ‖y i‖ ∧ ‖y i‖ ≤ ((2 : ℝ) ^ k)⁻¹ * B)
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (A k₁) (A k₂)) ∧
      (∀ i : Fin m, y i ≠ 0 → ∃ k < Kmax, i ∈ A k) := by
  classical
  let A : ℕ → Finset (Fin m) := fun k ↦
    univ.filter (fun i ↦ ((2 : ℝ) ^ (k + 1))⁻¹ * B < ‖y i‖ ∧ ‖y i‖ ≤ ((2 : ℝ) ^ k)⁻¹ * B)
  have hdisj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (A k₁) (A k₂) := fun k₁ k₂ hne ↦ by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (mem_filter.1 hi₁).2
    have h2 := (mem_filter.1 hi₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega : k₁ + 1 ≤ k₂))) hB.le
      linarith
    · have := mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega : k₂ + 1 ≤ k₁))) hB.le
      linarith
  let nz := univ.filter (fun i : Fin m ↦ y i ≠ 0)
  by_cases hnz : nz.Nonempty
  · set mmin : ℝ := nz.inf' hnz (fun i ↦ ‖y i‖)
    have hmmin_pos : 0 < mmin := by
      obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_inf' hnz (fun i ↦ ‖y i‖)
      rw [show mmin = ‖y j‖ from hjeq]
      exact norm_pos_iff.2 (mem_filter.1 hj).2
    obtain ⟨Kmax, hKmax⟩ := exists_nat_gt (B / mmin)
    refine ⟨Kmax + 1, hdisj, fun i hi ↦ ?_⟩
    have hle_i : mmin ≤ ‖y i‖ := inf'_le (fun j ↦ ‖y j‖) (mem_filter.2 ⟨mem_univ _, hi⟩)
    have h2K : (Kmax : ℝ) < (2 : ℝ) ^ Kmax := by
      have := Nat.lt_two_pow_self (n := Kmax); exact_mod_cast this
    have hlt_K : ((2 : ℝ) ^ (Kmax + 1))⁻¹ * B < ‖y i‖ := by
      have hdiv : B / (2 : ℝ) ^ Kmax < mmin := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : B < (Kmax : ℝ) * mmin := (div_lt_iff₀ hmmin_pos).1 hKmax
        nlinarith
      have hhalf : ((2 : ℝ) ^ (Kmax + 1))⁻¹ * B ≤ B / (2 : ℝ) ^ Kmax := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_succ _))) hB.le
      linarith
    have hex : ∃ k, ((2 : ℝ) ^ (k + 1))⁻¹ * B < ‖y i‖ := ⟨Kmax, hlt_K⟩
    let k := Nat.find hex
    have hk_spec : ((2 : ℝ) ^ (k + 1))⁻¹ * B < ‖y i‖ := Nat.find_spec hex
    have hk_lt : k < Kmax + 1 := Nat.lt_succ_of_le (Nat.find_min' hex hlt_K)
    have hk_le : ‖y i‖ ≤ ((2 : ℝ) ^ k)⁻¹ * B := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkp
      · simpa [hk0] using hle i
      · have hmin := Nat.find_min hex (show k - 1 < k by omega)
        push Not at hmin
        rwa [Nat.sub_add_cancel hkp] at hmin
    exact ⟨k, hk_lt, mem_filter.2 ⟨mem_univ _, hk_spec, hk_le⟩⟩
  · refine ⟨0, hdisj, fun i hi ↦ ?_⟩
    exact absurd ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩ hnz

/-- **Dyadic level-set cotype criterion**: if `b_{n₀}(χ, X) ≤ n₀ ^ α` for some `n₀ ≥ 2` and
`0 ≤ α < 1/2`, then `X` has Rademacher cotype `r` for every `r > 1 / (1/2 - α)`. -/
lemma hasCotype_of_steinhausCotypeConst_le (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h) (h₀ : G) (hh₀ : χ h₀ = -1)
    (hχ_le_rad : ∀ {m : ℕ} (y : Fin m → X),
      steinhausSecondMoment χ y ≤ 2 * rademacherSecondMoment y)
    {n₀ : ℕ} (hn₀ : 2 ≤ n₀) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 2)
    (hle : steinhausCotypeConst χ X n₀ ≤ (n₀ : ℝ) ^ α)
    {r : ℝ} (hr : 1 / (1 / 2 - α) < r) :
    ∃ C : ℝ≥0, HasCotype X (ENNReal.ofReal r) C := by
  have hb_pow : ∀ n : ℕ, 1 ≤ n → steinhausCotypeConst χ X n ≤ (n₀ : ℝ) ^ α * (n : ℝ) ^ α :=
    submult_power_bound (steinhausCotypeConst_nonneg χ)
      (fun h ↦ steinhausCotypeConst_mono χ hχ_norm hχ_add h₀ hh₀ h)
      (steinhausCotypeConst_mul_le χ hχ_norm hχ_add h₀ hh₀) hn₀ hα0 hle
  set K : ℝ := (n₀ : ℝ) ^ α
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (by positivity) α
  have hβ_pos : 0 < 1 / 2 - α := by linarith
  set s : ℝ := 1 / (1 / 2 - α)
  have hs_pos : 0 < s := by positivity
  have hr_pos : 0 < r := by linarith
  have h2_lt : (2 : ℝ) ^ (-(r - s)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set G_sum : ℝ := (1 - (2 : ℝ) ^ (-(r - s)))⁻¹
  have hG_pos : 0 < G_sum := inv_pos.2 (sub_pos.2 h2_lt)
  set C_real : ℝ := 2 * ((2 * K) ^ s * G_sum) ^ (1 / r)
  have hC_nn : 0 ≤ C_real := by positivity
  refine ⟨⟨C_real, hC_nn⟩, hasCotype_iff.2 fun m y ↦ ?_⟩
  have hr_toReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr_pos.le
  rw [PiLp.norm_eq_sum (by rw [hr_toReal]; exact hr_pos)]
  simp only [hr_toReal]
  change (∑ i : Fin m, ‖y i‖ ^ r) ^ (1 / r) ≤ C_real * rademacherSecondMoment y
  by_cases hzero : ∀ i : Fin m, y i = 0
  · have hsum0 : ∑ i : Fin m, ‖y i‖ ^ r = 0 := sum_eq_zero fun i _ ↦ by
      simp [hzero i, Real.zero_rpow hr_pos.ne']
    rw [hsum0, Real.zero_rpow (by positivity)]
    exact mul_nonneg hC_nn (rademacherSecondMoment_nonneg y)
  · push Not at hzero
    obtain ⟨i₀, hi₀⟩ := hzero
    have hne : (univ : Finset (Fin m)).Nonempty := ⟨i₀, mem_univ i₀⟩
    set M : ℝ := univ.sup' hne (fun i ↦ ‖y i‖)
    have hM_pos : 0 < M :=
      lt_of_lt_of_le (norm_pos_iff.2 hi₀) (le_sup' (fun i ↦ ‖y i‖) (mem_univ i₀))
    have hM_ge (i : Fin m) : ‖y i‖ ≤ M := le_sup' (fun i ↦ ‖y i‖) (mem_univ i)
    have hM_le_S : M ≤ steinhausSecondMoment χ y := by
      obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' hne (fun i ↦ ‖y i‖)
      rw [show M = ‖y j‖ from hj]
      exact norm_le_steinhausSecondMoment χ hχ_norm hχ_add h₀ hh₀ y j
    have hS_pos : 0 < steinhausSecondMoment χ y := hM_pos.trans_le hM_le_S
    obtain ⟨Kmax, hdisj, hpart⟩ := exists_dyadic_level_partition y hM_pos hM_ge
    let A : ℕ → Finset (Fin m) := fun k ↦
      univ.filter (fun i ↦ ((2 : ℝ) ^ (k + 1))⁻¹ * M < ‖y i‖ ∧ ‖y i‖ ≤ ((2 : ℝ) ^ k)⁻¹ * M)
    have hbound_k (k : ℕ) :
        ∑ i ∈ A k, ‖y i‖ ^ r ≤
          (2 * K) ^ s * (steinhausSecondMoment χ y / M) ^ s * M ^ r *
            ((2 : ℝ) ^ (-(r - s))) ^ k := by
      rcases Nat.eq_zero_or_pos (A k).card with hcard0 | hcard_pos
      · have hAempty : A k = ∅ := card_eq_zero.1 hcard0
        rw [hAempty, sum_empty]; positivity
      · set nk := (A k).card
        have hnk_pos : (0 : ℝ) < (nk : ℝ) := Nat.cast_pos.2 hcard_pos
        let e : Fin nk ≃ A k :=
          (finCongr (Fintype.card_coe (A k)).symm).trans (Fintype.equivFin (A k)).symm
        let yk : Fin nk → X := fun j ↦ y (e j).val
        have hS_sub : steinhausSecondMoment χ yk ≤ steinhausSecondMoment χ y := by
          have h1 : steinhausSecondMoment χ yk =
              steinhausSecondMoment χ (fun i : A k ↦ y i.val) :=
            steinhausSecondMoment_comp_equiv χ e (fun i : A k ↦ y i.val)
          rw [h1]
          exact steinhausSecondMoment_subset_le χ hχ_add h₀ hh₀ y (A k)
        have hL2_lo : √(nk : ℝ) * (((2 : ℝ) ^ (k + 1))⁻¹ * M) ≤
            √(∑ j : Fin nk, ‖yk j‖ ^ 2) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * M),
            ← Real.sqrt_mul (Nat.cast_nonneg nk)]
          refine Real.sqrt_le_sqrt ?_
          calc (nk : ℝ) * (((2 : ℝ) ^ (k + 1))⁻¹ * M) ^ 2
              = ∑ _j : Fin nk, (((2 : ℝ) ^ (k + 1))⁻¹ * M) ^ 2 := by
                simp [sum_const, nsmul_eq_mul]
            _ ≤ ∑ j : Fin nk, ‖yk j‖ ^ 2 :=
                sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity)
                  (mem_filter.1 (e j).property).2.1.le 2
        have hspec := steinhausCotypeConst_spec χ hχ_norm hχ_add h₀ hh₀ yk
        have hbnk := hb_pow nk hcard_pos
        have hchain : √(nk : ℝ) * (((2 : ℝ) ^ (k + 1))⁻¹ * M) ≤
            K * (nk : ℝ) ^ α * steinhausSecondMoment χ y :=
          calc √(nk : ℝ) * (((2 : ℝ) ^ (k + 1))⁻¹ * M)
              ≤ √(∑ j : Fin nk, ‖yk j‖ ^ 2) := hL2_lo
            _ ≤ steinhausCotypeConst χ X nk * steinhausSecondMoment χ yk := hspec
            _ ≤ (K * (nk : ℝ) ^ α) * steinhausSecondMoment χ y :=
                mul_le_mul hbnk hS_sub (steinhausSecondMoment_nonneg _ _) (by positivity)
        have hnk_pow : (nk : ℝ) ^ (1 / 2 - α) ≤
            2 * K * (2 : ℝ) ^ k * (steinhausSecondMoment χ y / M) := by
          have h1 : (nk : ℝ) ^ (1 / 2 - α) * (nk : ℝ) ^ α = √(nk : ℝ) := by
            rw [← Real.rpow_add hnk_pos, sub_add_cancel, Real.sqrt_eq_rpow]
          have h2 : (nk : ℝ) ^ (1 / 2 - α) * (((2 : ℝ) ^ (k + 1))⁻¹ * M) ≤
              K * steinhausSecondMoment χ y := by
            refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hnk_pos α)
            calc (nk : ℝ) ^ (1 / 2 - α) * (((2 : ℝ) ^ (k + 1))⁻¹ * M) * (nk : ℝ) ^ α
                = √(nk : ℝ) * (((2 : ℝ) ^ (k + 1))⁻¹ * M) := by rw [← h1]; ring
              _ ≤ K * (nk : ℝ) ^ α * steinhausSecondMoment χ y := hchain
              _ = K * steinhausSecondMoment χ y * (nk : ℝ) ^ α := by ring
          have h3 : (((2 : ℝ) ^ (k + 1))⁻¹ * M)⁻¹ = 2 * (2 : ℝ) ^ k / M := by
            rw [mul_inv, inv_inv, pow_succ]; field_simp [hM_pos.ne']
          have hpos_f : 0 < ((2 : ℝ) ^ (k + 1))⁻¹ * M := by positivity
          calc (nk : ℝ) ^ (1 / 2 - α)
              ≤ K * steinhausSecondMoment χ y / (((2 : ℝ) ^ (k + 1))⁻¹ * M) :=
                (le_div_iff₀ hpos_f).2 h2
            _ = K * steinhausSecondMoment χ y * (((2 : ℝ) ^ (k + 1))⁻¹ * M)⁻¹ :=
                div_eq_mul_inv _ _
            _ = 2 * K * (2 : ℝ) ^ k * (steinhausSecondMoment χ y / M) := by
                rw [h3]; field_simp [hM_pos.ne']
        have hnk_le : (nk : ℝ) ≤
            (2 * K) ^ s * ((2 : ℝ) ^ k) ^ s * (steinhausSecondMoment χ y / M) ^ s := by
          have hpow_s := Real.rpow_le_rpow (Real.rpow_nonneg hnk_pos.le _) hnk_pow hs_pos.le
          have hs1 : (1 / 2 - α) * s = 1 := by
            dsimp [s]; exact mul_one_div_cancel (by linarith)
          rw [← Real.rpow_mul hnk_pos.le, hs1, Real.rpow_one,
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)] at hpow_s
          exact hpow_s
        have hsum_hi : ∑ i ∈ A k, ‖y i‖ ^ r ≤ (nk : ℝ) * (((2 : ℝ) ^ k)⁻¹ * M) ^ r := by
          calc ∑ i ∈ A k, ‖y i‖ ^ r
              ≤ ∑ _i ∈ A k, (((2 : ℝ) ^ k)⁻¹ * M) ^ r :=
                sum_le_sum fun i hi ↦ Real.rpow_le_rpow (norm_nonneg _)
                  (mem_filter.1 hi).2.2 hr_pos.le
            _ = (nk : ℝ) * (((2 : ℝ) ^ k)⁻¹ * M) ^ r := by simp [sum_const, nsmul_eq_mul, nk]
        have hpow_alg : ((2 : ℝ) ^ k) ^ s * (((2 : ℝ) ^ k)⁻¹) ^ r =
            ((2 : ℝ) ^ (-(r - s))) ^ k := by
          have h2k : 0 < (2 : ℝ) ^ k := by positivity
          rw [Real.inv_rpow h2k.le, ← Real.rpow_neg h2k.le, ← Real.rpow_add h2k,
            ← Real.rpow_natCast 2 k, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two]
          congr 1; ring
        calc ∑ i ∈ A k, ‖y i‖ ^ r
            ≤ (nk : ℝ) * (((2 : ℝ) ^ k)⁻¹ * M) ^ r := hsum_hi
          _ ≤ ((2 * K) ^ s * ((2 : ℝ) ^ k) ^ s * (steinhausSecondMoment χ y / M) ^ s) *
                ((((2 : ℝ) ^ k)⁻¹) ^ r * M ^ r) := by
              rw [← Real.mul_rpow (by positivity) hM_pos.le]
              exact mul_le_mul_of_nonneg_right hnk_le (by positivity)
          _ = (2 * K) ^ s * (steinhausSecondMoment χ y / M) ^ s * M ^ r *
                (((2 : ℝ) ^ k) ^ s * (((2 : ℝ) ^ k)⁻¹) ^ r) := by ring
          _ = (2 * K) ^ s * (steinhausSecondMoment χ y / M) ^ s * M ^ r *
                ((2 : ℝ) ^ (-(r - s))) ^ k := by rw [hpow_alg]
    have hcover : ∑ i : Fin m, ‖y i‖ ^ r ≤ ∑ k ∈ range Kmax, ∑ i ∈ A k, ‖y i‖ ^ r := by
      have hbi : ∑ k ∈ range Kmax, ∑ i ∈ A k, ‖y i‖ ^ r =
          ∑ i ∈ (range Kmax).biUnion A, ‖y i‖ ^ r :=
        (sum_biUnion fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne).symm
      rw [hbi]
      refine le_of_eq (sum_subset (subset_univ ((range Kmax).biUnion A)) fun i _ hi_not ↦ ?_).symm
      have hy0 : y i = 0 := by
        by_contra hne
        obtain ⟨k, hk_lt, hk_mem⟩ := hpart i hne
        exact hi_not (mem_biUnion.2 ⟨k, mem_range.2 hk_lt, hk_mem⟩)
      simp [hy0, Real.zero_rpow hr_pos.ne']
    have hsum_bound : ∑ i : Fin m, ‖y i‖ ^ r ≤
        (2 * K) ^ s * G_sum * steinhausSecondMoment χ y ^ r := by
      have hM_rel : (steinhausSecondMoment χ y / M) ^ s * M ^ r ≤
          steinhausSecondMoment χ y ^ r := by
        rw [Real.div_rpow hS_pos.le hM_pos.le, div_mul_eq_mul_div,
          show M ^ r = M ^ s * M ^ (r - s) by rw [← Real.rpow_add hM_pos, add_sub_cancel],
          mul_div_assoc, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hM_pos s).ne']
        have h1 : M ^ (r - s) ≤ steinhausSecondMoment χ y ^ (r - s) :=
          Real.rpow_le_rpow hM_pos.le hM_le_S (by linarith)
        calc steinhausSecondMoment χ y ^ s * M ^ (r - s)
            ≤ steinhausSecondMoment χ y ^ s * steinhausSecondMoment χ y ^ (r - s) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = steinhausSecondMoment χ y ^ r := by rw [← Real.rpow_add hS_pos, add_sub_cancel]
      calc ∑ i : Fin m, ‖y i‖ ^ r
          ≤ ∑ k ∈ range Kmax, ((2 * K) ^ s * (steinhausSecondMoment χ y / M) ^ s * M ^ r *
              ((2 : ℝ) ^ (-(r - s))) ^ k) :=
            hcover.trans (sum_le_sum fun k _ ↦ hbound_k k)
        _ = (2 * K) ^ s * ((steinhausSecondMoment χ y / M) ^ s * M ^ r) *
              ∑ k ∈ range Kmax, ((2 : ℝ) ^ (-(r - s))) ^ k := by rw [← mul_sum]; ring
        _ ≤ (2 * K) ^ s * steinhausSecondMoment χ y ^ r * G_sum := by
            have hg := sum_geom_le_inv_one_sub (by positivity) h2_lt Kmax
            have hstep1 : (2 * K) ^ s * ((steinhausSecondMoment χ y / M) ^ s * M ^ r) ≤
                (2 * K) ^ s * steinhausSecondMoment χ y ^ r :=
              mul_le_mul_of_nonneg_left hM_rel (by positivity)
            exact mul_le_mul hstep1 hg (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (2 * K) ^ s * G_sum * steinhausSecondMoment χ y ^ r := by ring
    calc (∑ i : Fin m, ‖y i‖ ^ r) ^ (1 / r)
        ≤ ((2 * K) ^ s * G_sum * steinhausSecondMoment χ y ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsum_bound (by positivity)
      _ = ((2 * K) ^ s * G_sum) ^ (1 / r) * steinhausSecondMoment χ y := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hS_pos.le,
            mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      _ ≤ ((2 * K) ^ s * G_sum) ^ (1 / r) * (2 * rademacherSecondMoment y) :=
          mul_le_mul_of_nonneg_left (hχ_le_rad y) (by positivity)
      _ = C_real * rademacherSecondMoment y := by dsimp [C_real]; ring

/-- **Dyadic level-set type criterion**: if `a_{n₀}(χ, X) ≤ n₀ ^ α` for some `n₀ ≥ 2` and
`0 ≤ α < 1/2`, then `X` has Rademacher type `p` for every `1 < p < 1 / (1/2 + α)`. -/
lemma hasType_of_steinhausTypeConst_le (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h)
    (hrad_le_χ : ∀ {m : ℕ} (y : Fin m → X),
      rademacherSecondMoment y ≤ 2 * steinhausSecondMoment χ y)
    {n₀ : ℕ} (hn₀ : 2 ≤ n₀) {α : ℝ} (hα0 : 0 ≤ α)
    (hle : steinhausTypeConst χ X n₀ ≤ (n₀ : ℝ) ^ α)
    {p : ℝ} (hp1 : 1 < p) (hp : p < 1 / (1 / 2 + α)) :
    ∃ C : ℝ≥0, HasType X (ENNReal.ofReal p) C := by
  have ha_pow : ∀ n : ℕ, 1 ≤ n → steinhausTypeConst χ X n ≤ (n₀ : ℝ) ^ α * (n : ℝ) ^ α :=
    submult_power_bound (steinhausTypeConst_nonneg χ)
      (fun h ↦ steinhausTypeConst_mono χ hχ_norm h)
      (steinhausTypeConst_mul_le χ hχ_norm hχ_add) hn₀ hα0 hle
  set K : ℝ := (n₀ : ℝ) ^ α
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (by positivity) α
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hθ_pos : 0 < 1 - p * (1 / 2 + α) := by
    have h1 : p * (1 / 2 + α) < 1 := (lt_div_iff₀ (by linarith)).1 hp
    linarith
  set θ : ℝ := 1 - p * (1 / 2 + α)
  have h2_lt : (2 : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set G_sum : ℝ := (1 - (2 : ℝ) ^ (-θ))⁻¹
  set C_real : ℝ := 2 * (K * (2 : ℝ) ^ (p * (1 / 2 + α)) * G_sum)
  have hC_nn : 0 ≤ C_real := by
    have hG_pos : 0 < G_sum := inv_pos.2 (sub_pos.2 h2_lt)
    positivity
  refine ⟨⟨C_real, hC_nn⟩, hasType_iff.2 fun m y ↦ ?_⟩
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  rw [PiLp.norm_eq_sum (by rw [hp_toReal]; exact hp_pos)]
  simp only [hp_toReal]
  change rademacherSecondMoment y ≤ C_real * (∑ i : Fin m, ‖y i‖ ^ p) ^ (1 / p)
  by_cases hzero : ∀ i : Fin m, y i = 0
  · have hr0 : rademacherSecondMoment y = 0 := by
      rw [← sq_eq_zero_iff, rademacherSecondMoment_sq]
      simp [hzero]
    rw [hr0]
    exact mul_nonneg hC_nn (Real.rpow_nonneg (sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _)
  · push Not at hzero
    obtain ⟨i₀, hi₀⟩ := hzero
    set L : ℝ := (∑ i : Fin m, ‖y i‖ ^ p) ^ (1 / p)
    have hLp : L ^ p = ∑ i : Fin m, ‖y i‖ ^ p := by
      dsimp [L]
      rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hL_pos : 0 < L := by
      have hsum_pos : 0 < ∑ i : Fin m, ‖y i‖ ^ p :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.2 hi₀) p)
          (single_le_sum (f := fun i ↦ ‖y i‖ ^ p)
            (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (mem_univ i₀))
      exact Real.rpow_pos_of_pos hsum_pos _
    have hL_ge (i : Fin m) : ‖y i‖ ≤ L := by
      refine (Real.rpow_le_rpow_iff (norm_nonneg _) hL_pos.le hp_pos).1 ?_
      rw [hLp]
      exact single_le_sum (f := fun j ↦ ‖y j‖ ^ p)
        (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (mem_univ i)
    obtain ⟨Kmax, hdisj, hpart⟩ := exists_dyadic_level_partition y hL_pos hL_ge
    let A : ℕ → Finset (Fin m) := fun k ↦
      univ.filter (fun i ↦ ((2 : ℝ) ^ (k + 1))⁻¹ * L < ‖y i‖ ∧ ‖y i‖ ≤ ((2 : ℝ) ^ k)⁻¹ * L)
    let yA : ℕ → Fin m → X := fun k i ↦ if i ∈ A k then y i else 0
    have hy_eq (i : Fin m) : y i = ∑ k ∈ range Kmax, yA k i := by
      by_cases hyi : y i = 0
      · have hnot (k : ℕ) : i ∉ A k := fun h ↦ by
          have hlt := (mem_filter.1 h).2.1
          rw [hyi, norm_zero] at hlt
          linarith [show (0 : ℝ) < ((2 : ℝ) ^ (k + 1))⁻¹ * L by positivity]
        simp [yA, hnot, hyi]
      · obtain ⟨k₀, hk₀_lt, hi_mem⟩ := hpart i hyi
        have hi_mem' : i ∈ A k₀ := hi_mem
        rw [sum_eq_single k₀]
        · simp [yA, hi_mem']
        · intro k _ hne
          have hnot : i ∉ A k := Finset.disjoint_left.1 (hdisj k₀ k hne.symm) hi_mem'
          simp [yA, hnot]
        · intro hnot; exact absurd (mem_range.2 hk₀_lt) hnot
    have hS_k (k : ℕ) :
        steinhausSecondMoment χ (yA k) ≤
          K * (2 : ℝ) ^ (p * (1 / 2 + α)) * L * ((2 : ℝ) ^ (-θ)) ^ k := by
      rcases Nat.eq_zero_or_pos (A k).card with hcard0 | hcard_pos
      · have hAempty : A k = ∅ := card_eq_zero.1 hcard0
        have h0 : steinhausSecondMoment χ (yA k) = 0 := by
          rw [← sq_eq_zero_iff, steinhausSecondMoment_sq]
          simp [yA, hAempty]
        rw [h0]; positivity
      · set nk := (A k).card
        let e : A k ⊕ {i : Fin m // i ∉ A k} ≃ Fin m :=
          { toFun := Sum.elim Subtype.val Subtype.val
            invFun := fun i ↦ if hi : i ∈ A k then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, hi⟩
            left_inv := fun s ↦ by rcases s with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]
            right_inv := fun i ↦ by by_cases hi : i ∈ A k <;> simp [hi] }
        let e1 : Fin nk ≃ A k :=
          (finCongr (Fintype.card_coe (A k)).symm).trans (Fintype.equivFin (A k)).symm
        let yk : Fin nk → X := fun j ↦ y (e1 j).val
        have hSyA : steinhausSecondMoment χ (yA k) = steinhausSecondMoment χ yk := by
          have h1 : yA k ∘ e =
              Sum.elim (fun i : A k ↦ y i.val) (0 : {i : Fin m // i ∉ A k} → X) := by
            ext s; rcases s with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [e, yA, hi]
          rw [← steinhausSecondMoment_comp_equiv χ e (yA k), h1,
            steinhausSecondMoment_sumElim_zero]
          exact (steinhausSecondMoment_comp_equiv χ e1 (fun i : A k ↦ y i.val)).symm
        rw [hSyA]
        have hnk_le : (nk : ℝ) ≤ ((2 : ℝ) ^ (k + 1)) ^ p := by
          have h1 : (nk : ℝ) * (((2 : ℝ) ^ (k + 1))⁻¹ * L) ^ p ≤ L ^ p := by
            rw [hLp]
            calc (nk : ℝ) * (((2 : ℝ) ^ (k + 1))⁻¹ * L) ^ p
                = ∑ _i ∈ A k, (((2 : ℝ) ^ (k + 1))⁻¹ * L) ^ p := by
                  simp [sum_const, nsmul_eq_mul, nk]
              _ ≤ ∑ i ∈ A k, ‖y i‖ ^ p :=
                  sum_le_sum fun i hi ↦ Real.rpow_le_rpow (by positivity)
                    (mem_filter.1 hi).2.1.le hp_pos.le
              _ ≤ ∑ i : Fin m, ‖y i‖ ^ p :=
                  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
                    Real.rpow_nonneg (norm_nonneg _) _
          rw [Real.mul_rpow (by positivity) hL_pos.le, Real.inv_rpow (by positivity)] at h1
          have hpos_L : 0 < L ^ p := Real.rpow_pos_of_pos hL_pos p
          have h2 : (nk : ℝ) * (((2 : ℝ) ^ (k + 1)) ^ p)⁻¹ ≤ 1 := by
            nlinarith [mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hpos_L.le),
              mul_inv_cancel₀ hpos_L.ne']
          have hpos_2 : 0 < ((2 : ℝ) ^ (k + 1)) ^ p := by positivity
          calc (nk : ℝ) = (nk : ℝ) * (((2 : ℝ) ^ (k + 1)) ^ p)⁻¹ * ((2 : ℝ) ^ (k + 1)) ^ p := by
                field_simp [hpos_2.ne']
            _ ≤ 1 * ((2 : ℝ) ^ (k + 1)) ^ p := mul_le_mul_of_nonneg_right h2 hpos_2.le
            _ = ((2 : ℝ) ^ (k + 1)) ^ p := one_mul _
        have hL2_hi : √(∑ j : Fin nk, ‖yk j‖ ^ 2) ≤
            (nk : ℝ) ^ (1 / 2 : ℝ) * (((2 : ℝ) ^ k)⁻¹ * L) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by positivity : 0 ≤ ((2 : ℝ) ^ k)⁻¹ * L),
            ← Real.sqrt_mul (Nat.cast_nonneg nk)]
          refine Real.sqrt_le_sqrt ?_
          calc ∑ j : Fin nk, ‖yk j‖ ^ 2
              ≤ ∑ _j : Fin nk, (((2 : ℝ) ^ k)⁻¹ * L) ^ 2 :=
                sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
                  (mem_filter.1 (e1 j).property).2.2 2
            _ = (nk : ℝ) * (((2 : ℝ) ^ k)⁻¹ * L) ^ 2 := by simp [sum_const, nsmul_eq_mul]
        have hspec := steinhausTypeConst_spec χ hχ_norm yk
        have hank := ha_pow nk hcard_pos
        have hnk_pos : (0 : ℝ) < (nk : ℝ) := Nat.cast_pos.2 hcard_pos
        have hnk_comb : (nk : ℝ) ^ α * (nk : ℝ) ^ (1 / 2 : ℝ) ≤
            (2 : ℝ) ^ (p * (1 / 2 + α)) * ((2 : ℝ) ^ (p * (1 / 2 + α))) ^ k := by
          rw [← Real.rpow_add hnk_pos, add_comm α (1 / 2 : ℝ)]
          calc (nk : ℝ) ^ (1 / 2 + α)
              ≤ (((2 : ℝ) ^ (k + 1)) ^ p) ^ (1 / 2 + α) :=
                Real.rpow_le_rpow hnk_pos.le hnk_le (by linarith)
            _ = ((2 : ℝ) ^ (k + 1)) ^ (p * (1 / 2 + α)) := by
                rw [← Real.rpow_mul (by positivity)]
            _ = (2 : ℝ) ^ (p * (1 / 2 + α)) * ((2 : ℝ) ^ (p * (1 / 2 + α))) ^ k := by
                rw [pow_succ, mul_comm ((2 : ℝ) ^ k), Real.mul_rpow zero_le_two (by positivity),
                  ← Real.rpow_natCast 2 k, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast,
                  ← Real.rpow_mul zero_le_two]
                congr 2; ring
        have h2_alg : ((2 : ℝ) ^ (p * (1 / 2 + α))) ^ k * ((2 : ℝ) ^ k)⁻¹ =
            ((2 : ℝ) ^ (-θ)) ^ k := by
          rw [← Real.rpow_natCast 2 k, ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two]
          congr 1; dsimp [θ]; ring
        calc steinhausSecondMoment χ yk
            ≤ steinhausTypeConst χ X nk * √(∑ j : Fin nk, ‖yk j‖ ^ 2) := hspec
          _ ≤ (K * (nk : ℝ) ^ α) * ((nk : ℝ) ^ (1 / 2 : ℝ) * (((2 : ℝ) ^ k)⁻¹ * L)) :=
              mul_le_mul hank hL2_hi (Real.sqrt_nonneg _)
                (mul_nonneg hK_pos.le (Real.rpow_nonneg hnk_pos.le _))
          _ = K * ((nk : ℝ) ^ α * (nk : ℝ) ^ (1 / 2 : ℝ)) * (((2 : ℝ) ^ k)⁻¹ * L) := by ring
          _ ≤ K * ((2 : ℝ) ^ (p * (1 / 2 + α)) * ((2 : ℝ) ^ (p * (1 / 2 + α))) ^ k) *
                (((2 : ℝ) ^ k)⁻¹ * L) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnk_comb hK_pos.le) (by positivity)
          _ = K * (2 : ℝ) ^ (p * (1 / 2 + α)) * L *
                (((2 : ℝ) ^ (p * (1 / 2 + α))) ^ k * ((2 : ℝ) ^ k)⁻¹) := by ring
          _ = K * (2 : ℝ) ^ (p * (1 / 2 + α)) * L * ((2 : ℝ) ^ (-θ)) ^ k := by rw [h2_alg]
    have hS_total : steinhausSecondMoment χ y ≤
        K * (2 : ℝ) ^ (p * (1 / 2 + α)) * G_sum * L := by
      have hy_fun : y = fun i ↦ ∑ k ∈ range Kmax, yA k i := funext hy_eq
      calc steinhausSecondMoment χ y
          = steinhausSecondMoment χ (fun i ↦ ∑ k ∈ range Kmax, yA k i) := by rw [← hy_fun]
        _ ≤ ∑ k ∈ range Kmax, steinhausSecondMoment χ (yA k) :=
            steinhausSecondMoment_sum_le χ (range Kmax) yA
        _ ≤ ∑ k ∈ range Kmax, K * (2 : ℝ) ^ (p * (1 / 2 + α)) * L * ((2 : ℝ) ^ (-θ)) ^ k :=
            sum_le_sum fun k _ ↦ hS_k k
        _ = K * (2 : ℝ) ^ (p * (1 / 2 + α)) * L * ∑ k ∈ range Kmax, ((2 : ℝ) ^ (-θ)) ^ k := by
            rw [← mul_sum]
        _ ≤ K * (2 : ℝ) ^ (p * (1 / 2 + α)) * L * G_sum :=
            mul_le_mul_of_nonneg_left (sum_geom_le_inv_one_sub (by positivity) h2_lt Kmax)
              (by positivity)
        _ = K * (2 : ℝ) ^ (p * (1 / 2 + α)) * G_sum * L := by ring
    calc rademacherSecondMoment y
        ≤ 2 * steinhausSecondMoment χ y := hrad_le_χ y
      _ ≤ 2 * (K * (2 : ℝ) ^ (p * (1 / 2 + α)) * G_sum * L) :=
          mul_le_mul_of_nonneg_left hS_total zero_le_two
      _ = C_real * L := by dsimp [C_real]; ring

end DyadicLevelSets

/-! ### Section 2: Convex hull and circle approximation for `rootsChar` and `rademacherChar` -/

section CharacterGeometry

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every unit vector `u : 𝕜` with `RCLike.I ≠ 0` has an angle `θ ∈ [0, 2π]` with
`u = cos θ + sin θ * I`. -/
private lemma exists_angle_of_norm_one {u : 𝕜} (hu : ‖u‖ = 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 2 * π ∧
      u = (Real.cos θ : 𝕜) + (Real.sin θ : 𝕜) * RCLike.I := by
  have hsq : RCLike.re u ^ 2 + RCLike.im u ^ 2 = 1 := by
    have := RCLike.norm_sq_eq_def (z := u)
    rw [hu, one_pow] at this
    linarith [sq (RCLike.re u), sq (RCLike.im u)]
  have hre_ge : -1 ≤ RCLike.re u := by nlinarith [sq_nonneg (RCLike.im u)]
  have hre_le : RCLike.re u ≤ 1 := by nlinarith [sq_nonneg (RCLike.im u)]
  set a := Real.arccos (RCLike.re u)
  have ha0 : 0 ≤ a := Real.arccos_nonneg _
  have hapi : a ≤ π := Real.arccos_le_pi _
  have hcosa : Real.cos a = RCLike.re u := Real.cos_arccos hre_ge hre_le
  have hsina_sq : Real.sin a ^ 2 = RCLike.im u ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq a, hcosa, hsq]
  have hsina_nn : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha0 hapi
  by_cases him : 0 ≤ RCLike.im u
  · refine ⟨a, ha0, by linarith [Real.pi_pos], ?_⟩
    have hsina : Real.sin a = RCLike.im u := by nlinarith
    rw [hcosa, hsina, RCLike.re_add_im]
  · push Not at him
    refine ⟨2 * π - a, by linarith, by linarith, ?_⟩
    have hsina : Real.sin a = -RCLike.im u := by nlinarith
    rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, hcosa, hsina, neg_neg, RCLike.re_add_im]

/-- Every scalar `z : 𝕜` with `‖z‖ ≤ cos (π / (4 * M))` lies in the convex hull of the `(4 * M)`-th
roots of unity (`RCLike.I ≠ 0`). -/
private lemma rootsChar_convex_comb (hI : (RCLike.I : 𝕜) ≠ 0) (M : ℕ) [NeZero M]
    (z : 𝕜) (hz : ‖z‖ ≤ Real.cos (π / (4 * M))) :
    ∃ w : ZMod (4 * M) → ℝ, (∀ g, 0 ≤ w g) ∧ ∑ g, w g = 1 ∧
      ∑ g, ((w g : ℝ) : 𝕜) * rootsChar 𝕜 M g = z := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hMpos
  let G := ZMod (4 * M)
  let h₀ : G := ((2 * M : ℕ) : G)
  have hh₀ : rootsChar 𝕜 M h₀ = -1 := rootsChar_half M
  have h4M_ne : NeZero (4 * M) := ⟨by omega⟩
  -- Helper: four-term indicator-sum weight function avoids distinctness case-splits.
  have hfour (g₁ g₂ g₃ g₄ : G) (a₁ a₂ a₃ a₄ : ℝ)
      (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
      (hsum : a₁ + a₂ + a₃ + a₄ = 1)
      (hval : (a₁ : 𝕜) * rootsChar 𝕜 M g₁ + (a₂ : 𝕜) * rootsChar 𝕜 M g₂ +
        (a₃ : 𝕜) * rootsChar 𝕜 M g₃ + (a₄ : 𝕜) * rootsChar 𝕜 M g₄ = z) :
      ∃ w : G → ℝ, (∀ g, 0 ≤ w g) ∧ ∑ g, w g = 1 ∧
        ∑ g, ((w g : ℝ) : 𝕜) * rootsChar 𝕜 M g = z := by
    let w : G → ℝ := fun g ↦
      (if g = g₁ then a₁ else 0) + (if g = g₂ then a₂ else 0) +
      (if g = g₃ then a₃ else 0) + (if g = g₄ then a₄ else 0)
    refine ⟨w, fun g ↦ by dsimp [w]; positivity, ?_, ?_⟩
    · simp only [w, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hsum]
    · simp only [w, RCLike.ofReal_add, add_mul, sum_add_distrib]
      have hterm (g₀ : G) (a : ℝ) :
          ∑ g : G, (((if g = g₀ then a else 0 : ℝ) : 𝕜) * rootsChar 𝕜 M g) =
            (a : 𝕜) * rootsChar 𝕜 M g₀ := by
        rw [← Fintype.sum_ite_eq' g₀ (fun g ↦ (a : 𝕜) * rootsChar 𝕜 M g)]
        refine sum_congr rfl fun g _ ↦ ?_
        by_cases h : g = g₀ <;> simp [h]
      simp_rw [hterm]
      exact hval
  by_cases hz0 : z = 0
  · subst hz0
    refine hfour 0 h₀ 0 h₀ (1 / 2) (1 / 2) 0 0 (by norm_num) (by norm_num) le_rfl le_rfl
      (by norm_num) ?_
    have h0 : rootsChar 𝕜 M 0 = 1 := by simp [rootsChar_apply]
    rw [h0, hh₀]; push_cast; ring
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    let u : 𝕜 := ((‖z‖⁻¹ : ℝ) : 𝕜) * z
    have hu : ‖u‖ = 1 := by
      simp [u, norm_mul, inv_mul_cancel₀ hzpos.ne']
    obtain ⟨θ, hθ0, hθ2pi, hu_eq⟩ := exists_angle_of_norm_one hu
    set δ : ℝ := π / (2 * M)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ π / 2 := by
      dsimp [δ]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
      have : 2 ≤ 2 * (M : ℝ) := by linarith
      exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos this
    set k : ℕ := min (4 * M - 1) ⌊θ / δ⌋₊
    have hk_lt : k < 4 * M := by omega
    have hk_le : (k : ℝ) * δ ≤ θ := by
      have h1 : (k : ℝ) ≤ (⌊θ / δ⌋₊ : ℝ) := Nat.cast_le.2 (min_le_right _ _)
      have h2 : (⌊θ / δ⌋₊ : ℝ) ≤ θ / δ := Nat.floor_le (div_nonneg hθ0 hδ_pos.le)
      exact (le_div_iff₀ hδ_pos).1 (h1.trans h2)
    have hθ_le : θ ≤ ((k + 1 : ℕ) : ℝ) * δ := by
      by_cases hmin : ⌊θ / δ⌋₊ ≤ 4 * M - 1
      · have hk_eq : k = ⌊θ / δ⌋₊ := min_eq_right hmin
        rw [hk_eq]
        have hlt : θ / δ < (⌊θ / δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        push_cast; exact ((div_lt_iff₀ hδ_pos).1 hlt).le
      · push Not at hmin
        have hk_eq : k = 4 * M - 1 := min_eq_left hmin.le
        have hk1 : k + 1 = 4 * M := by omega
        rw [hk1]
        have heq : ((4 * M : ℕ) : ℝ) * δ = 2 * π := by
          dsimp [δ]; push_cast; field_simp [hMr.ne']; ring
        rw [heq]; exact hθ2pi
    set θ₁ : ℝ := (k : ℝ) * δ
    set θ₂ : ℝ := ((k + 1 : ℕ) : ℝ) * δ
    set α : ℝ := θ - θ₁
    set β : ℝ := θ₂ - θ
    have hα0 : 0 ≤ α := sub_nonneg.2 hk_le
    have hβ0 : 0 ≤ β := sub_nonneg.2 hθ_le
    have hαβ : α + β = δ := by dsimp [α, β, θ₁, θ₂]; push_cast; ring
    have hsinα_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
    have hsinβ_nn : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith)
    have hsinδ_pos : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
    have hsin_sum_pos : 0 < Real.sin α + Real.sin β := by
      have hsub : Real.sin δ ≤ Real.sin α + Real.sin β := by
        rw [← hαβ, Real.sin_add]
        have hca : Real.cos α ≤ 1 := Real.cos_le_one α
        have hcb : Real.cos β ≤ 1 := Real.cos_le_one β
        nlinarith
      linarith
    have hcos_half_le : Real.cos (δ / 2) * (Real.sin α + Real.sin β) ≤ Real.sin δ := by
      have h1 : Real.sin α + Real.sin β = 2 * Real.sin ((α + β) / 2) * Real.cos ((α - β) / 2) :=
        Real.sin_add_sin α β
      have h2 : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
        conv_lhs => rw [show δ = 2 * (δ / 2) by ring]
        exact Real.sin_two_mul _
      rw [h1, hαβ, h2]
      have hs : 0 ≤ Real.sin (δ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
      have hc : 0 ≤ Real.cos (δ / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have hcb : Real.cos ((α - β) / 2) ≤ 1 := Real.cos_le_one _
      nlinarith
    set ρ : ℝ := Real.sin δ / (Real.sin α + Real.sin β)
    have hρ_ge : Real.cos (π / (4 * M)) ≤ ρ := by
      have hδ2 : δ / 2 = π / (4 * M) := by dsimp [δ]; ring
      rw [← hδ2]
      exact (le_div_iff₀ hsin_sum_pos).2 hcos_half_le
    have hρ_pos : 0 < ρ := div_pos hsinδ_pos hsin_sum_pos
    set t : ℝ := ‖z‖ / ρ
    have ht0 : 0 ≤ t := div_nonneg hzpos.le hρ_pos.le
    have ht1 : t ≤ 1 := (div_le_one hρ_pos).2 (hz.trans hρ_ge)
    set lam₁ : ℝ := Real.sin β / (Real.sin α + Real.sin β)
    set lam₂ : ℝ := Real.sin α / (Real.sin α + Real.sin β)
    have hlam₁ : 0 ≤ lam₁ := div_nonneg hsinβ_nn hsin_sum_pos.le
    have hlam₂ : 0 ≤ lam₂ := div_nonneg hsinα_nn hsin_sum_pos.le
    have hlamsum : lam₁ + lam₂ = 1 := by
      dsimp [lam₁, lam₂]; rw [← add_div, add_comm, div_self hsin_sum_pos.ne']
    let g₁ : G := (k : G)
    let g₂ : G := ((k + 1 : ℕ) : G)
    have hg₁ : rootsChar 𝕜 M g₁ = (Real.cos θ₁ : 𝕜) + (Real.sin θ₁ : 𝕜) * RCLike.I := by
      rw [rootsChar_apply, ZMod.val_natCast_of_lt hk_lt]
      have harg : 2 * π * (k : ℝ) / (4 * M : ℝ) = θ₁ := by
        dsimp [θ₁, δ]; field_simp [hMr.ne']; ring
      rw [harg]
    have hg₂ : rootsChar 𝕜 M g₂ = (Real.cos θ₂ : 𝕜) + (Real.sin θ₂ : 𝕜) * RCLike.I := by
      rw [rootsChar_apply]
      by_cases hlt2 : k + 1 < 4 * M
      · rw [ZMod.val_natCast_of_lt hlt2]
        have harg : 2 * π * ((k + 1 : ℕ) : ℝ) / (4 * M : ℝ) = θ₂ := by
          dsimp [θ₂, δ]; field_simp [hMr.ne']; ring
        rw [harg]
      · have heq : k + 1 = 4 * M := by omega
        have hg20 : g₂ = 0 := by dsimp [g₂]; rw [heq]; exact ZMod.natCast_self (4 * M)
        have hθ2 : θ₂ = 2 * π := by
          dsimp [θ₂, δ]; rw [heq]; push_cast; field_simp [hMr.ne']; ring
        rw [hg20, hθ2, ZMod.val_zero]
        simp
    have hcomb_u : (lam₁ : 𝕜) * rootsChar 𝕜 M g₁ + (lam₂ : 𝕜) * rootsChar 𝕜 M g₂ = (ρ : 𝕜) * u := by
      have hcos_id : Real.sin β * Real.cos θ₁ + Real.sin α * Real.cos θ₂ =
          Real.sin δ * Real.cos θ := by
        rw [show θ₁ = θ - α by dsimp [α]; ring, show θ₂ = θ + β by dsimp [β]; ring,
          Real.cos_sub, Real.cos_add, ← hαβ, Real.sin_add]
        ring
      have hsin_id : Real.sin β * Real.sin θ₁ + Real.sin α * Real.sin θ₂ =
          Real.sin δ * Real.sin θ := by
        rw [show θ₁ = θ - α by dsimp [α]; ring, show θ₂ = θ + β by dsimp [β]; ring, ← hαβ]
        simp_rw [Real.sin_sub, Real.sin_add]
        ring
      have hre_id : lam₁ * Real.cos θ₁ + lam₂ * Real.cos θ₂ = ρ * Real.cos θ := by
        dsimp [lam₁, lam₂, ρ]
        field_simp [hsin_sum_pos.ne']
        exact hcos_id
      have him_id : lam₁ * Real.sin θ₁ + lam₂ * Real.sin θ₂ = ρ * Real.sin θ := by
        dsimp [lam₁, lam₂, ρ]
        field_simp [hsin_sum_pos.ne']
        exact hsin_id
      rw [hg₁, hg₂, hu_eq]
      have h1 : (lam₁ : 𝕜) * ((Real.cos θ₁ : 𝕜) + (Real.sin θ₁ : 𝕜) * RCLike.I) +
          (lam₂ : 𝕜) * ((Real.cos θ₂ : 𝕜) + (Real.sin θ₂ : 𝕜) * RCLike.I) =
          ((lam₁ * Real.cos θ₁ + lam₂ * Real.cos θ₂ : ℝ) : 𝕜) +
          ((lam₁ * Real.sin θ₁ + lam₂ * Real.sin θ₂ : ℝ) : 𝕜) * RCLike.I := by
        push_cast; ring
      rw [h1, hre_id, him_id]
      push_cast; ring
    refine hfour g₁ g₂ (g₁ + h₀) (g₂ + h₀)
      (((1 + t) / 2) * lam₁) (((1 + t) / 2) * lam₂) (((1 - t) / 2) * lam₁) (((1 - t) / 2) * lam₂)
      (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) ?_
    rw [rootsChar_add hI M g₁ h₀, rootsChar_add hI M g₂ h₀, hh₀, mul_neg_one, mul_neg_one]
    have hlin : ((((1 + t) / 2) * lam₁ : ℝ) : 𝕜) * rootsChar 𝕜 M g₁ +
        ((((1 + t) / 2) * lam₂ : ℝ) : 𝕜) * rootsChar 𝕜 M g₂ +
        ((((1 - t) / 2) * lam₁ : ℝ) : 𝕜) * -rootsChar 𝕜 M g₁ +
        ((((1 - t) / 2) * lam₂ : ℝ) : 𝕜) * -rootsChar 𝕜 M g₂ =
        (t : 𝕜) * ((lam₁ : 𝕜) * rootsChar 𝕜 M g₁ + (lam₂ : 𝕜) * rootsChar 𝕜 M g₂) := by
      push_cast; ring
    rw [hlin, hcomb_u]
    have htz : (t : 𝕜) * ((ρ : 𝕜) * u) = z := by
      dsimp [t, u]
      rw [← mul_assoc, ← RCLike.ofReal_mul, div_mul_cancel₀ _ hρ_pos.ne',
        ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hzpos.ne', RCLike.ofReal_one, one_mul]
    exact htz

/-- Every unit scalar `u : 𝕜` is within `π / (2 * M)` of some `(4 * M)`-th root of unity
(`RCLike.I ≠ 0`). -/
private lemma rootsChar_approx (hI : (RCLike.I : 𝕜) ≠ 0) (M : ℕ) [NeZero M]
    {u : 𝕜} (hu : ‖u‖ = 1) :
    ∃ g : ZMod (4 * M), ‖u - rootsChar 𝕜 M g‖ ≤ π / (2 * M) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hMpos
  have himI : RCLike.im (RCLike.I : 𝕜) = 1 :=
    RCLike.I_eq_zero_or_im_I_eq_one.resolve_left hI
  obtain ⟨θ, hθ0, hθ2pi, hu_eq⟩ := exists_angle_of_norm_one hu
  set δ : ℝ := π / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  set k : ℕ := min (4 * M - 1) ⌊θ / δ⌋₊
  have hk_lt : k < 4 * M := by omega
  set θ₁ : ℝ := (k : ℝ) * δ
  have hθ₁_le : θ₁ ≤ θ := by
    have h1 : (k : ℝ) ≤ (⌊θ / δ⌋₊ : ℝ) := Nat.cast_le.2 (min_le_right _ _)
    have h2 : (⌊θ / δ⌋₊ : ℝ) ≤ θ / δ := Nat.floor_le (div_nonneg hθ0 hδ_pos.le)
    exact (le_div_iff₀ hδ_pos).1 (h1.trans h2)
  have hdiff_le : θ - θ₁ ≤ δ := by
    by_cases hmin : ⌊θ / δ⌋₊ ≤ 4 * M - 1
    · have hk_eq : k = ⌊θ / δ⌋₊ := min_eq_right hmin
      have hlt : θ / δ < (k : ℝ) + 1 := by rw [hk_eq]; exact Nat.lt_floor_add_one _
      have h1 : θ < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).1 hlt
      dsimp [θ₁]; linarith
    · push Not at hmin
      have hk_eq : k = 4 * M - 1 := min_eq_left hmin.le
      have h2pi : ((k : ℝ) + 1) * δ = 2 * π := by
        have hk1 : (k : ℝ) + 1 = (4 * M : ℝ) := by
          rw [hk_eq, Nat.cast_sub (by omega : 1 ≤ 4 * M)]; push_cast; ring
        rw [hk1]; dsimp [δ]; field_simp [hMr.ne']; ring
      dsimp [θ₁]; linarith
  refine ⟨(k : ZMod (4 * M)), ?_⟩
  have hg : rootsChar 𝕜 M (k : ZMod (4 * M)) =
      (Real.cos θ₁ : 𝕜) + (Real.sin θ₁ : 𝕜) * RCLike.I := by
    rw [rootsChar_apply, ZMod.val_natCast_of_lt hk_lt]
    have harg : 2 * π * (k : ℝ) / (4 * M : ℝ) = θ₁ := by
      dsimp [θ₁, δ]; field_simp [hMr.ne']; ring
    rw [harg]
  have hsq : ‖u - rootsChar 𝕜 M (k : ZMod (4 * M))‖ ^ 2 ≤ (θ - θ₁) ^ 2 := by
    rw [RCLike.norm_sq_eq_def, hu_eq, hg]
    simp only [map_sub, map_add, RCLike.ofReal_re, RCLike.ofReal_im, RCLike.re_ofReal_mul,
      RCLike.im_ofReal_mul, RCLike.I_re, himI, mul_zero, add_zero, zero_add, mul_one, ← sq]
    have hid : (Real.cos θ - Real.cos θ₁) ^ 2 + (Real.sin θ - Real.sin θ₁) ^ 2 =
        4 * Real.sin ((θ - θ₁) / 2) ^ 2 := by
      have hc : Real.cos (θ - θ₁) = Real.cos θ * Real.cos θ₁ + Real.sin θ * Real.sin θ₁ :=
        Real.cos_sub θ θ₁
      have h2 : Real.cos (θ - θ₁) = 1 - 2 * Real.sin ((θ - θ₁) / 2) ^ 2 := by
        have := Real.cos_two_mul ((θ - θ₁) / 2)
        have hsin2 := Real.cos_sq_add_sin_sq ((θ - θ₁) / 2)
        rw [show 2 * ((θ - θ₁) / 2) = θ - θ₁ by ring] at this
        linarith
      nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq θ₁, hc, h2]
    rw [hid]
    have hsq_sin := Real.sin_sq_le_sq (x := (θ - θ₁) / 2)
    linarith
  have hle_diff : ‖u - rootsChar 𝕜 M (k : ZMod (4 * M))‖ ≤ θ - θ₁ := by
    nlinarith [norm_nonneg (u - rootsChar 𝕜 M (k : ZMod (4 * M))), sub_nonneg.2 hθ₁_le]
  exact hle_diff.trans hdiff_le

end CharacterGeometry

/-! ### Section 3: Endpoint embeddings (`cotypeIndex = ∞` and `typeIndex = 1`) -/

section EndpointEmbeddings

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Unified `ℓ_∞^n` embedding from a character `(G, χ)` whose convex hull contains the ball of
radius `r₀ ≥ 1 - η`, whose range is an `η`-net of the unit circle, and whose cotype constant
equals `√n`. -/
private lemma exists_piLp_top_embedding_of_char {G : Type*} [Fintype G] [AddCommGroup G]
    (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h) (h₀ : G) (hh₀ : χ h₀ = -1)
    {n : ℕ} (hn : 0 < n) {ε η r₀ : ℝ} (hε : 0 < ε) (hη_pos : 0 < η)
    (hη_le : η ≤ min ε (1 / 2) / 8) (hr₀_ge : 1 - η ≤ r₀) (hr₀_le : r₀ ≤ 1)
    (hconv : ∀ z : 𝕜, ‖z‖ ≤ r₀ → ∃ w : G → ℝ, (∀ g, 0 ≤ w g) ∧ ∑ g, w g = 1 ∧
      ∑ g, ((w g : ℝ) : 𝕜) * χ g = z)
    (hnet : ∀ u : 𝕜, ‖u‖ = 1 → ∃ g : G, ‖u - χ g‖ ≤ η)
    (hb : steinhausCotypeConst χ X n = √(n : ℝ)) :
    ∃ T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] X,
      ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  classical
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → G) : ℝ) :=
    Nat.cast_pos.2 Fintype.card_pos
  set δ : ℝ := η ^ 2 / (16 * (Fintype.card (Fin n → G) : ℝ) * (n : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hη_small : η ≤ 1 / 16 := hη_le.trans (by linarith [min_le_right ε (1 / 2)])
  have hδ_lt : δ < 1 / 2 := by
    have h1 : 1 ≤ (Fintype.card (Fin n → G) : ℝ) := by exact_mod_cast Fintype.card_pos
    have h2 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : 16 ≤ 16 * (Fintype.card (Fin n → G) : ℝ) * (n : ℝ) := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have ht_lt : (1 - δ) * √(n : ℝ) < steinhausCotypeConst χ X n := by
    rw [hb]; nlinarith [Real.sqrt_pos.2 hn_pos]
  obtain ⟨y, hyS, hyL⟩ := exists_steinhausCotypeConst_gt χ hχ_norm hχ_add h₀ hh₀
    (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) ht_lt
  have hy_le_one (i : Fin n) : ‖y i‖ ≤ 1 := by
    rw [← hyS]; exact norm_le_steinhausSecondMoment χ hχ_norm hχ_add h₀ hh₀ y i
  have hsum_sq_gt : (1 - δ) ^ 2 * (n : ℝ) < ∑ i : Fin n, ‖y i‖ ^ 2 := by
    have hsq := pow_lt_pow_left₀ hyL (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  have hy_sq_ge (i : Fin n) : 1 - 2 * δ * (n : ℝ) ≤ ‖y i‖ ^ 2 := by
    have hsum_gap : ∑ j : Fin n, (1 - ‖y j‖ ^ 2) ≤ 2 * δ * (n : ℝ) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      nlinarith [sq_nonneg δ, hn_pos]
    have hterm : 1 - ‖y i‖ ^ 2 ≤ ∑ j : Fin n, (1 - ‖y j‖ ^ 2) :=
      single_le_sum (f := fun j ↦ 1 - ‖y j‖ ^ 2)
        (fun j _ ↦ by nlinarith [hy_le_one j, norm_nonneg (y j)]) (mem_univ i)
    linarith
  have hy_ge (i : Fin n) : 1 - η / 2 ≤ ‖y i‖ := by
    have h2δn : 2 * δ * (n : ℝ) ≤ η / 2 := by
      have h1 : 1 ≤ (Fintype.card (Fin n → G) : ℝ) := by exact_mod_cast Fintype.card_pos
      dsimp [δ]
      rw [show 2 * (η ^ 2 / (16 * (Fintype.card (Fin n → G) : ℝ) * (n : ℝ))) * (n : ℝ) =
        η ^ 2 / (8 * (Fintype.card (Fin n → G) : ℝ)) by
          field_simp [hn_pos.ne', hcard_pos.ne']; ring]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hsq_ge := hy_sq_ge i
    nlinarith [hy_le_one i, norm_nonneg (y i)]
  -- Pointwise norm bound `‖∑ j, χ (ω j) • y j‖ ≤ 1 + η` for EVERY `ω : Fin n → G`.
  have hZ_le (ω : Fin n → G) : ‖∑ j : Fin n, χ (ω j) • y j‖ ≤ 1 + η := by
    let i₀ : Fin n := ⟨0, hn⟩
    let shift : Fin n → G := fun j ↦ if j = i₀ then 0 else h₀
    let σ : (Fin n → G) ≃ (Fin n → G) := Equiv.addRight shift
    let f : (Fin n → G) → ℝ := fun τ ↦
      ‖∑ j, χ (τ j) • y j‖ ^ 2 + ‖∑ j, χ (σ τ j) • y j‖ ^ 2 - 2 * ‖y i₀‖ ^ 2
    have h2tri (τ : Fin n → G) :
        2 * ‖y i₀‖ ≤ ‖∑ j, χ (τ j) • y j‖ + ‖∑ j, χ (σ τ j) • y j‖ := by
      have hsum_eq : ∑ j, χ (τ j) • y j + ∑ j, χ (σ τ j) • y j =
          ((2 : ℝ) : 𝕜) • χ (τ i₀) • y i₀ := by
        rw [← sum_add_distrib, ← Fintype.sum_ite_eq' i₀ fun j ↦ ((2 : ℝ) : 𝕜) • χ (τ j) • y j]
        refine sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i₀
        · subst hj
          simp only [σ, Equiv.coe_addRight, Pi.add_apply, shift, ↓reduceIte, add_zero]
          rw [← add_smul, show χ (τ i₀) + χ (τ i₀) = ((2 : ℝ) : 𝕜) * χ (τ i₀) by push_cast; ring,
            mul_smul]
        · simp only [σ, Equiv.coe_addRight, Pi.add_apply, shift, hj, ↓reduceIte, hχ_add, hh₀,
            mul_neg_one, neg_smul, add_neg_cancel]
      have h2 : ‖((2 : ℝ) : 𝕜) • χ (τ i₀) • y i₀‖ = 2 * ‖y i₀‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos two_pos, norm_smul, hχ_norm, one_mul]
      have htri := norm_add_le (∑ j, χ (τ j) • y j) (∑ j, χ (σ τ j) • y j)
      rw [hsum_eq, h2] at htri
      exact htri
    have hf_sq (τ : Fin n → G) : (‖∑ j, χ (τ j) • y j‖ - ‖y i₀‖) ^ 2 ≤ f τ := by
      dsimp [f]
      have htri := h2tri τ
      nlinarith [sq_nonneg (‖∑ j, χ (σ τ j) • y j‖ - ‖y i₀‖), norm_nonneg (y i₀)]
    have hf_nn (τ : Fin n → G) : 0 ≤ f τ := (sq_nonneg _).trans (hf_sq τ)
    have hexp_f : 𝔼 τ : Fin n → G, f τ ≤ 4 * δ * (n : ℝ) := by
      dsimp [f]
      rw [expect_sub_distrib, expect_add_distrib, expect_const univ_nonempty]
      have hσe : 𝔼 τ : Fin n → G, ‖∑ j, χ (σ τ j) • y j‖ ^ 2 =
          𝔼 τ : Fin n → G, ‖∑ j, χ (τ j) • y j‖ ^ 2 :=
        Fintype.expect_equiv σ _ _ fun _ ↦ rfl
      rw [hσe, ← steinhausSecondMoment_sq, hyS, one_pow]
      linarith [hy_sq_ge i₀]
    have hf_le : f ω ≤ (Fintype.card (Fin n → G) : ℝ) * (𝔼 τ : Fin n → G, f τ) := by
      rw [Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hcard_pos.ne']
      exact single_le_sum (fun τ _ ↦ hf_nn τ) (mem_univ ω)
    have hf_bound : f ω ≤ (η / 2) ^ 2 := by
      have h1 : (Fintype.card (Fin n → G) : ℝ) * (4 * δ * (n : ℝ)) = (η / 2) ^ 2 := by
        dsimp [δ]; field_simp [hcard_pos.ne', hn_pos.ne']; ring
      nlinarith
    have hdiff_sq : (‖∑ j, χ (ω j) • y j‖ - ‖y i₀‖) ^ 2 ≤ (η / 2) ^ 2 :=
      (hf_sq ω).trans hf_bound
    have hdiff_le : ‖∑ j, χ (ω j) • y j‖ - ‖y i₀‖ ≤ η / 2 := by nlinarith
    linarith [hy_le_one i₀]
  -- Convex-hull upper bound for vectors whose coordinates are convex combinations of `range χ`.
  have hcomb_bound (a : Fin n → 𝕜)
      (ha : ∀ j : Fin n, ∃ w : G → ℝ, (∀ g, 0 ≤ w g) ∧ ∑ g, w g = 1 ∧
        ∑ g, ((w g : ℝ) : 𝕜) * χ g = a j) :
      ‖∑ j : Fin n, a j • y j‖ ≤ 1 + η := by
    choose w hw_nn hw_sum hw_eq using ha
    let W : (Fin n → G) → ℝ := fun ω ↦ ∏ j : Fin n, w j (ω j)
    have hW_nn (ω : Fin n → G) : 0 ≤ W ω := prod_nonneg fun j _ ↦ hw_nn j (ω j)
    have hW_sum : ∑ ω : Fin n → G, W ω = 1 := by
      dsimp [W]; rw [← Fintype.prod_sum]
      exact prod_eq_one fun j _ ↦ hw_sum j
    have hW_coord (j : Fin n) : ∑ ω : Fin n → G, ((W ω : ℝ) : 𝕜) * χ (ω j) = a j := by
      have hmul (ω : Fin n → G) : ((W ω : ℝ) : 𝕜) * χ (ω j) =
          ∏ k : Fin n, (((w k (ω k) : ℝ) : 𝕜) * if k = j then χ (ω k) else 1) := by
        dsimp [W]
        rw [RCLike.ofReal_prod, prod_mul_distrib, Fintype.prod_ite_eq' j (fun k ↦ χ (ω k))]
      simp_rw [hmul]
      rw [← Fintype.prod_sum (fun k g ↦ ((w k g : ℝ) : 𝕜) * if k = j then χ g else 1)]
      have hterm (k : Fin n) :
          ∑ g : G, (((w k g : ℝ) : 𝕜) * if k = j then χ g else 1) = if k = j then a j else 1 := by
        split_ifs with hkj
        · subst hkj; exact hw_eq k
        · simp only [mul_one, ← RCLike.ofReal_sum, hw_sum k, RCLike.ofReal_one]
      simp_rw [hterm, Fintype.prod_ite_eq' j (fun _ ↦ a j)]
    have hsum_eq : ∑ j : Fin n, a j • y j = ∑ ω : Fin n → G, W ω • ∑ j : Fin n, χ (ω j) • y j := by
      simp_rw [smul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      have h1 (ω : Fin n → G) : W ω • χ (ω j) • y j = (((W ω : ℝ) : 𝕜) * χ (ω j)) • y j := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), mul_smul]
      simp_rw [h1, ← sum_smul, hW_coord j]
    rw [hsum_eq]
    calc ‖∑ ω : Fin n → G, W ω • ∑ j : Fin n, χ (ω j) • y j‖
        ≤ ∑ ω : Fin n → G, ‖W ω • ∑ j : Fin n, χ (ω j) • y j‖ := norm_sum_le _ _
      _ = ∑ ω : Fin n → G, W ω * ‖∑ j : Fin n, χ (ω j) • y j‖ :=
          sum_congr rfl fun ω _ ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW_nn ω)]
      _ ≤ ∑ ω : Fin n → G, W ω * (1 + η) :=
          sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hZ_le ω) (hW_nn ω)
      _ = 1 + η := by rw [← sum_mul, hW_sum, one_mul]
  let f : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] X :=
    { toFun := fun x ↦ ∑ j : Fin n, x j • y j
      map_add' := fun x₁ x₂ ↦ by simp [add_smul, sum_add_distrib]
      map_smul' := fun c x ↦ by simp [smul_sum, mul_smul] }
  have hr₀_pos : 0 < r₀ := by linarith
  have hupper_ratio : (1 + η) / r₀ ≤ 1 + ε := by
    rw [div_le_iff₀ hr₀_pos]
    have hηε : 8 * η ≤ ε := by linarith [min_le_left ε (1 / 2)]
    nlinarith
  have hf_upper (x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)) : ‖f x‖ ≤ ((1 + η) / r₀) * ‖x‖ := by
    by_cases hx0 : x = 0
    · subst hx0; simp [f]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      let a : Fin n → 𝕜 := fun j ↦ ((r₀ / ‖x‖ : ℝ) : 𝕜) * x j
      have ha_conv (j : Fin n) :
          ∃ w : G → ℝ, (∀ g, 0 ≤ w g) ∧ ∑ g, w g = 1 ∧ ∑ g, ((w g : ℝ) : 𝕜) * χ g = a j := by
        refine hconv (a j) ?_
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (div_pos hr₀_pos hxpos)]
        have hj : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
        calc (r₀ / ‖x‖) * ‖x j‖ ≤ (r₀ / ‖x‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_left hj (div_nonneg hr₀_pos.le hxpos.le)
          _ = r₀ := div_mul_cancel₀ r₀ hxpos.ne'
      have hscale : ∑ j : Fin n, a j • y j = ((r₀ / ‖x‖ : ℝ) : 𝕜) • f x := by
        dsimp [f, a]; rw [smul_sum]; exact sum_congr rfl fun j _ ↦ mul_smul _ _ _
      have hbnd := hcomb_bound a ha_conv
      rw [hscale, norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos hr₀_pos hxpos)] at hbnd
      rw [div_mul_eq_mul_div, le_div_iff₀ hr₀_pos]
      have hmul := (div_mul_eq_mul_div r₀ ‖x‖ ‖f x‖).symm.trans_le hbnd
      rw [div_le_iff₀ hxpos] at hmul
      linarith
  let T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] X :=
    f.mkContinuous ((1 + η) / r₀) hf_upper
  refine ⟨T, fun x ↦ ⟨?_,
    (hf_upper x).trans (mul_le_mul_of_nonneg_right hupper_ratio (norm_nonneg x))⟩⟩
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    let u : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hxpos.ne']
    have hne_fin : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    obtain ⟨i₀, _, hi₀_max⟩ := exists_mem_eq_sup' hne_fin (fun j : Fin n ↦ ‖u j‖)
    have hui₀ : ‖u i₀‖ = 1 := by
      refine le_antisymm ((PiLp.norm_apply_le u i₀).trans_eq hu_norm) ?_
      rw [← hu_norm, PiLp.norm_eq_ciSup]
      exact ciSup_le fun j ↦ by
        rw [← hi₀_max]
        exact le_sup' (fun k : Fin n ↦ ‖u k‖) (mem_univ j)
    obtain ⟨g₀, hg₀⟩ := hnet (u i₀) hui₀
    let z : PiLp ∞ (fun _ : Fin n ↦ 𝕜) :=
      WithLp.toLp ∞ (fun j : Fin n ↦ if j = i₀ then χ g₀ else (r₀ : 𝕜) * u j)
    let z' : PiLp ∞ (fun _ : Fin n ↦ 𝕜) :=
      WithLp.toLp ∞ (fun j : Fin n ↦ if j = i₀ then χ g₀ else -((r₀ : 𝕜) * u j))
    have hz'_bound : ‖f z'‖ ≤ 1 + η := by
      refine hcomb_bound (fun j ↦ z' j) fun j ↦ ?_
      by_cases hj : j = i₀
      · subst hj
        refine ⟨fun g ↦ if g = g₀ then 1 else 0, fun g ↦ by dsimp only; split_ifs <;> norm_num,
          ?_, ?_⟩
        · simp
        · simp [z']
      · refine hconv (z' j) ?_
        have hj_norm : ‖u j‖ ≤ 1 := (PiLp.norm_apply_le u j).trans_eq hu_norm
        simp only [z', hj, ↓reduceIte, norm_neg, norm_mul, RCLike.norm_ofReal, abs_of_pos hr₀_pos]
        nlinarith
    have hzz' : f z + f z' = ((2 : ℝ) : 𝕜) • χ g₀ • y i₀ := by
      dsimp [f]
      rw [← sum_add_distrib, ← Fintype.sum_ite_eq' i₀ fun _ ↦ ((2 : ℝ) : 𝕜) • χ g₀ • y i₀]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i₀
      · subst hj
        simp only [z, z', ↓reduceIte]
        rw [← add_smul, show χ g₀ + χ g₀ = ((2 : ℝ) : 𝕜) * χ g₀ by push_cast; ring, mul_smul]
      · simp [z, z', hj]
    have hfz_ge : 1 - 2 * η ≤ ‖f z‖ := by
      have h2 : ‖((2 : ℝ) : 𝕜) • χ g₀ • y i₀‖ = 2 * ‖y i₀‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos two_pos, norm_smul, hχ_norm, one_mul]
      have htri := norm_add_le (f z) (f z')
      rw [hzz', h2] at htri
      linarith [hy_ge i₀]
    have huz_le : ‖u - z‖ ≤ η := by
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun j ↦ ?_
      change ‖u j - z j‖ ≤ η
      by_cases hj : j = i₀
      · subst hj; simpa [z] using hg₀
      · have hj_norm : ‖u j‖ ≤ 1 := (PiLp.norm_apply_le u j).trans_eq hu_norm
        have hsub : u j - z j = ((1 - r₀ : ℝ) : 𝕜) * u j := by
          simp only [z, hj, ↓reduceIte]; push_cast; ring
        rw [hsub, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
        nlinarith
    have hfu_ge : 1 - ε ≤ ‖f u‖ := by
      have hdiff : ‖f u - f z‖ ≤ ((1 + η) / r₀) * η := by
        rw [← map_sub]
        exact (hf_upper (u - z)).trans (mul_le_mul_of_nonneg_left huz_le (by positivity))
      have htri : ‖f z‖ - ‖f u - f z‖ ≤ ‖f u‖ := by
        have := norm_sub_norm_le (f z) (f u)
        rw [norm_sub_rev] at this
        linarith
      have hratio_le : (1 + η) / r₀ ≤ 2 := by
        rw [div_le_iff₀ hr₀_pos]; linarith
      have hηε : 8 * η ≤ ε := by linarith [min_le_left ε (1 / 2)]
      have hmul : ((1 + η) / r₀) * η ≤ 2 * η := mul_le_mul_of_nonneg_right hratio_le hη_pos.le
      linarith
    have hTx : T x = f x := LinearMap.mkContinuous_apply f _ _ x
    have hTu : ‖f u‖ = ‖x‖⁻¹ * ‖T x‖ := by
      rw [hTx]
      dsimp [u]
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hxpos)]
    rw [hTu] at hfu_ge
    have hscaled := mul_le_mul_of_nonneg_right hfu_ge hxpos.le
    rw [mul_assoc, mul_comm ‖T x‖ ‖x‖, inv_mul_cancel_left₀ hxpos.ne'] at hscaled
    exact hscaled

/-- **Maurey--Pisier `cotypeIndex = ∞` endpoint**: if a nontrivial normed space `X` over `ℝ` or `ℂ`
has no finite Rademacher cotype, then `PiLp ∞ (Fin n → 𝕜)` embeds `(1 ± ε)`-isometrically into
`X` for every `n` and `ε > 0`. -/
theorem exists_piLp_top_embedding_of_no_finite_cotype [Nontrivial X]
    (hno : ∀ q : ℝ, 2 ≤ q → ¬∃ C : ℝ≥0, HasCotype X (ENNReal.ofReal q) C)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] X,
      ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx; simp
  · set η : ℝ := min ε (1 / 2) / 8
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ min ε (1 / 2) / 8 := le_rfl
    have hb_eq {G : Type} [Fintype G] [AddCommGroup G] (χ : G → 𝕜)
        (hχ_norm : ∀ g, ‖χ g‖ = 1) (hχ_add : ∀ g h, χ (g + h) = χ g * χ h)
        (h₀ : G) (hh₀ : χ h₀ = -1)
        (hχ_le_rad : ∀ {m : ℕ} (y : Fin m → X),
          steinhausSecondMoment χ y ≤ 2 * rademacherSecondMoment y) :
        steinhausCotypeConst χ X n = √(n : ℝ) := by
      refine le_antisymm (steinhausCotypeConst_le_sqrt χ hχ_norm hχ_add h₀ hh₀ n) ?_
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
      · simpa using one_le_steinhausCotypeConst (X := X) χ hχ_norm hχ_add h₀ hh₀ hn
      · by_contra! hlt
        have hb1 : 1 ≤ steinhausCotypeConst χ X n :=
          one_le_steinhausCotypeConst χ hχ_norm hχ_add h₀ hh₀ hn
        have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
        set α : ℝ := Real.log (steinhausCotypeConst χ X n) / Real.log (n : ℝ)
        have hα0 : 0 ≤ α := div_nonneg (Real.log_nonneg hb1) hlogn.le
        have hα_lt : α < 1 / 2 := by
          rw [div_lt_iff₀ hlogn]
          have h1 : Real.log (steinhausCotypeConst χ X n) < Real.log (√(n : ℝ)) :=
            Real.log_lt_log (by linarith) hlt
          rw [Real.log_sqrt (Nat.cast_nonneg n)] at h1
          linarith
        have hpow : (n : ℝ) ^ α = steinhausCotypeConst χ X n := by
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ)),
            mul_div_cancel₀ _ hlogn.ne', Real.exp_log (by linarith)]
        set r : ℝ := 1 / (1 / 2 - α) + 1
        have hr2 : 2 ≤ r := by
          have h1 : (2 : ℝ) ≤ 1 / (1 / 2 - α) := by
            rw [le_div_iff₀ (by linarith)]; linarith
          linarith
        exact hno r hr2 (hasCotype_of_steinhausCotypeConst_le χ hχ_norm hχ_add h₀ hh₀
          hχ_le_rad hn2 hα0 hα_lt hpow.ge (by linarith))
    by_cases hI : (RCLike.I : 𝕜) = 0
    · refine exists_piLp_top_embedding_of_char (rademacherChar 𝕜) rademacherChar_norm
        rademacherChar_add (1 : ZMod 2) rademacherChar_one hn hε hη_pos hη_le
        (by linarith) le_rfl ?_ ?_
        (hb_eq (rademacherChar 𝕜) rademacherChar_norm rademacherChar_add 1 rademacherChar_one
          fun y ↦ by
            rw [steinhausSecondMoment_rademacherChar]
            linarith [rademacherSecondMoment_nonneg y])
      · intro z hz
        have hzeq : z = ((RCLike.re z : ℝ) : 𝕜) := by
          conv_lhs => rw [← RCLike.re_add_im z]
          simp [hI]
        have habs : |RCLike.re z| ≤ 1 := by
          rw [hzeq, RCLike.norm_ofReal] at hz; exact hz
        have hre := abs_le.1 habs
        refine ⟨fun g ↦ if g = 0 then (1 + RCLike.re z) / 2 else (1 - RCLike.re z) / 2,
          fun g ↦ by dsimp only; split_ifs <;> linarith, ?_, ?_⟩
        · have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
          rw [huniv, sum_pair (by decide)]
          simp [show (1 : ZMod 2) ≠ 0 by decide]; ring
        · have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          rw [huniv, sum_pair h10.symm]
          simp only [↓reduceIte, h10, rademacherChar_apply, mul_one, mul_neg]
          rw [hzeq]; push_cast; ring
      · intro u hu
        have hueq : u = ((RCLike.re u : ℝ) : 𝕜) := by
          conv_lhs => rw [← RCLike.re_add_im u]
          simp [hI]
        have habs : |RCLike.re u| = 1 := by
          rw [hueq, RCLike.norm_ofReal] at hu; exact hu
        rcases abs_eq zero_le_one |>.1 habs with h1 | hm1
        · refine ⟨0, ?_⟩
          rw [hueq, h1, RCLike.ofReal_one, rademacherChar_apply]
          simp [hη_pos.le]
        · refine ⟨1, ?_⟩
          rw [hueq, hm1, RCLike.ofReal_neg, RCLike.ofReal_one, rademacherChar_one]
          simp [hη_pos.le]
    · obtain ⟨M, hM⟩ := exists_nat_gt (π / (2 * η))
      have hM_pos : 0 < M := by
        have hpos : 0 < π / (2 * η) := by positivity
        exact_mod_cast hpos.trans hM
      have : NeZero M := ⟨hM_pos.ne'⟩
      have : NeZero (4 * M) := ⟨by omega⟩
      have hpi_le : π / (2 * M) ≤ η := by
        have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ (by positivity : 0 < 2 * η)).1 hM
        linarith
      have hcos_ge : 1 - η ≤ Real.cos (π / (4 * M)) := by
        have hx0 : 0 ≤ π / (4 * M) := by positivity
        have hx1 : π / (4 * M) ≤ η := by
          have hhalf : π / (4 * M) = (π / (2 * M)) / 2 := by ring
          linarith
        have h1 : Real.cos (π / (4 * M)) = 1 - 2 * Real.sin (π / (4 * M) / 2) ^ 2 := by
          have := Real.cos_two_mul (π / (4 * M) / 2)
          have hs2 := Real.cos_sq_add_sin_sq (π / (4 * M) / 2)
          rw [show 2 * (π / (4 * M) / 2) = π / (4 * M) by ring] at this
          linarith
        have hη1 : η ≤ 1 := hη_le.trans (by linarith [min_le_right ε (1 / 2)])
        have hsq_sin := Real.sin_sq_le_sq (x := π / (4 * M) / 2)
        nlinarith
      refine exists_piLp_top_embedding_of_char (rootsChar 𝕜 M) (rootsChar_norm hI M)
        (rootsChar_add hI M) ((2 * M : ℕ) : ZMod (4 * M)) (rootsChar_half M) hn hε hη_pos hη_le
        hcos_ge (Real.cos_le_one _) (rootsChar_convex_comb hI M)
        (fun u hu ↦ let ⟨g, hg⟩ := rootsChar_approx hI M hu; ⟨g, hg.trans hpi_le⟩)
        (hb_eq (rootsChar 𝕜 M) (rootsChar_norm hI M) (rootsChar_add hI M)
          ((2 * M : ℕ) : ZMod (4 * M)) (rootsChar_half M)
          fun y ↦ (steinhausSecondMoment_rootsChar_equiv hI M y).2)

/-- Unified `ℓ_1^n` embedding from a character `(G, χ)` whose range is an `η`-net of the unit circle
(with `η ≤ min ε (1 / 2) / (4 * n)`) and whose type constant equals `√n`. -/
private lemma exists_piLp_one_embedding_of_char {G : Type*} [Fintype G] [AddCommGroup G]
    (χ : G → 𝕜) (hχ_norm : ∀ g, ‖χ g‖ = 1)
    {n : ℕ} (hn : 0 < n) {ε η : ℝ} (hε : 0 < ε) (hη_pos : 0 < η)
    (hη_le : η ≤ min ε (1 / 2) / (4 * (n : ℝ)))
    (hnet : ∀ u : 𝕜, ‖u‖ = 1 → ∃ g : G, ‖u - χ g‖ ≤ η)
    (ha : steinhausTypeConst χ X n = √(n : ℝ)) :
    ∃ T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] X,
      ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → G) : ℝ) :=
    Nat.cast_pos.2 Fintype.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card (Fin n → G) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hη_small : η ≤ 1 / 8 := by
    have : min ε (1 / 2) / (4 * (n : ℝ)) ≤ (1 / 2) / 4 :=
      div_le_div₀ (by norm_num) (min_le_right _ _) (by norm_num) (by linarith)
    linarith
  have hηn_le : 4 * (n : ℝ) * η ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))).1 hη_le
    linarith [min_le_left ε (1 / 2)]
  set δ : ℝ := η ^ 2 / (4 * (Fintype.card (Fin n → G) : ℝ) * (n : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have ht_lt : (1 - δ) * √(n : ℝ) < steinhausTypeConst χ X n := by
    rw [ha]; nlinarith [Real.sqrt_pos.2 hn_pos]
  obtain ⟨z, hzL, hzS⟩ := exists_steinhausTypeConst_gt χ
    (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) ht_lt
  let y : Fin n → X := fun j ↦ ((√(n : ℝ) : ℝ) : 𝕜) • z j
  have hy_sq : ∑ j : Fin n, ‖y j‖ ^ 2 = (n : ℝ) := by
    simp_rw [y, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hn_pos.le, ← mul_sum, hzL, mul_one]
  have hy_sum_le : ∑ j : Fin n, ‖y j‖ ≤ (n : ℝ) := by
    have hcs := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset (Fin n)))
      (f := fun _ ↦ (1 : ℝ)) (g := fun j ↦ ‖y j‖)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      hy_sq] at hcs
    nlinarith [sum_nonneg fun j (_ : j ∈ univ) ↦ norm_nonneg (y j)]
  have hyS : (1 - δ) * (n : ℝ) < steinhausSecondMoment χ y := by
    rw [show y = fun j ↦ ((√(n : ℝ) : ℝ) : 𝕜) • z j from rfl, steinhausSecondMoment_smul,
      RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmul := mul_lt_mul_of_pos_left hzS (Real.sqrt_pos.2 hn_pos)
    calc (1 - δ) * (n : ℝ) = √(n : ℝ) * ((1 - δ) * √(n : ℝ)) := by
          rw [← mul_assoc, mul_comm (√(n : ℝ)), mul_assoc, Real.mul_self_sqrt hn_pos.le]
      _ < √(n : ℝ) * steinhausSecondMoment χ z := hmul
  have hZ_le_sum (ω : Fin n → G) : ‖∑ j : Fin n, χ (ω j) • y j‖ ≤ ∑ j : Fin n, ‖y j‖ :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦ by rw [norm_smul, hχ_norm, one_mul])
  -- Pointwise lower bound `n - η² / 2 ≤ ‖∑ j, χ (ω j) • y j‖` for EVERY `ω : Fin n → G`.
  have hZ_ge (ω : Fin n → G) : (n : ℝ) - η ^ 2 / 2 ≤ ‖∑ j : Fin n, χ (ω j) • y j‖ := by
    let g : (Fin n → G) → ℝ := fun τ ↦ (n : ℝ) ^ 2 - ‖∑ j, χ (τ j) • y j‖ ^ 2
    have hg_nn (τ : Fin n → G) : 0 ≤ g τ := by
      dsimp [g]
      have hle : ‖∑ j, χ (τ j) • y j‖ ≤ (n : ℝ) := (hZ_le_sum τ).trans hy_sum_le
      nlinarith [norm_nonneg (∑ j, χ (τ j) • y j)]
    have hexp_g : 𝔼 τ : Fin n → G, g τ ≤ 2 * δ * (n : ℝ) ^ 2 := by
      dsimp [g]
      rw [expect_sub_distrib, expect_const univ_nonempty, ← steinhausSecondMoment_sq]
      have hsq := pow_lt_pow_left₀ hyS (mul_nonneg (by linarith) hn_pos.le) two_ne_zero
      rw [mul_pow] at hsq
      nlinarith [sq_nonneg δ, hn_pos]
    have hg_le : g ω ≤ (Fintype.card (Fin n → G) : ℝ) * (𝔼 τ : Fin n → G, g τ) := by
      rw [Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hcard_pos.ne']
      exact single_le_sum (fun τ _ ↦ hg_nn τ) (mem_univ ω)
    have hg_bound : g ω ≤ (η ^ 2 / 2) * (n : ℝ) := by
      have h1 : (Fintype.card (Fin n → G) : ℝ) * (2 * δ * (n : ℝ) ^ 2) = (η ^ 2 / 2) * (n : ℝ) := by
        dsimp [δ]; field_simp [hcard_pos.ne', hn_pos.ne']; ring
      nlinarith
    dsimp [g] at hg_bound
    have hnorm_nn := norm_nonneg (∑ j : Fin n, χ (ω j) • y j)
    nlinarith
  have hy_norm_close (j : Fin n) : |‖y j‖ - 1| ≤ η := by
    have hsum_ge : (n : ℝ) - η ^ 2 / 2 ≤ ∑ i : Fin n, ‖y i‖ :=
      (hZ_ge (fun _ ↦ 0)).trans (hZ_le_sum (fun _ ↦ 0))
    have hsq_sum : ∑ i : Fin n, (‖y i‖ - 1) ^ 2 ≤ η ^ 2 := by
      have hexp : ∑ i : Fin n, (‖y i‖ - 1) ^ 2 =
          (∑ i : Fin n, ‖y i‖ ^ 2) - 2 * (∑ i : Fin n, ‖y i‖) + (n : ℝ) := by
        have h1 : ∀ i : Fin n, (‖y i‖ - 1) ^ 2 = ‖y i‖ ^ 2 - 2 * ‖y i‖ + 1 := fun _ ↦ by ring
        simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hexp, hy_sq]; linarith
    have hterm : (‖y j‖ - 1) ^ 2 ≤ η ^ 2 :=
      (single_le_sum (f := fun i ↦ (‖y i‖ - 1) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ j)).trans
        hsq_sum
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (‖y j‖ - 1 - η), sq_nonneg (‖y j‖ - 1 + η)]
  have hy_le_1p (j : Fin n) : ‖y j‖ ≤ 1 + η := by linarith [(abs_le.1 (hy_norm_close j)).2]
  let f : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] X :=
    { toFun := fun x ↦ ∑ j : Fin n, x j • y j
      map_add' := fun x₁ x₂ ↦ by simp [add_smul, sum_add_distrib]
      map_smul' := fun c x ↦ by simp [smul_sum, mul_smul] }
  have hf_upper (x : PiLp 1 (fun _ : Fin n ↦ 𝕜)) : ‖f x‖ ≤ (1 + η) * ‖x‖ := by
    rw [PiLp.norm_eq_of_L1]
    calc ‖∑ j : Fin n, x j • y j‖
        ≤ ∑ j : Fin n, ‖x j • y j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖x j‖ * ‖y j‖ := sum_congr rfl fun j _ ↦ norm_smul _ _
      _ ≤ ∑ j : Fin n, ‖x j‖ * (1 + η) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_le_1p j) (norm_nonneg _)
      _ = (1 + η) * ∑ j : Fin n, ‖x j‖ := by rw [← sum_mul, mul_comm]
  let T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] X := f.mkContinuous (1 + η) hf_upper
  refine ⟨T, fun x ↦ ⟨?_, (hf_upper x).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg x))⟩⟩
  -- For each `j`, choose `ω j : G` aligning `χ (ω j)` with the phase of `x j`.
  have hex_ω (j : Fin n) : ∃ g : G, ‖x j - ((‖x j‖ : ℝ) : 𝕜) * χ g‖ ≤ η * ‖x j‖ := by
    by_cases hxj : x j = 0
    · refine ⟨0, ?_⟩; simp [hxj]
    · have hpos : 0 < ‖x j‖ := norm_pos_iff.2 hxj
      let u : 𝕜 := ((‖x j‖⁻¹ : ℝ) : 𝕜) * x j
      have hu : ‖u‖ = 1 := by
        simp [u, norm_mul, inv_mul_cancel₀ hpos.ne']
      obtain ⟨g, hg⟩ := hnet u hu
      refine ⟨g, ?_⟩
      have hfac : x j - ((‖x j‖ : ℝ) : 𝕜) * χ g = ((‖x j‖ : ℝ) : 𝕜) * (u - χ g) := by
        dsimp [u]
        rw [mul_sub, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hpos.ne',
          RCLike.ofReal_one, one_mul]
      rw [hfac, norm_mul, RCLike.norm_ofReal, abs_of_pos hpos]
      nlinarith
  choose ω hω using hex_ω
  set M : ℝ := ‖x‖
  have hM_eq : M = ∑ j : Fin n, ‖x j‖ := PiLp.norm_eq_of_L1 x
  have hM_ge (j : Fin n) : ‖x j‖ ≤ M := by
    rw [hM_eq]; exact single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_univ j)
  let S_aligned : X := ∑ j : Fin n, (((‖x j‖ : ℝ) : 𝕜) * χ (ω j)) • y j
  let S_rem : X := ∑ j : Fin n, (((M - ‖x j‖ : ℝ) : 𝕜) * χ (ω j)) • y j
  have hsplit : ((M : ℝ) : 𝕜) • ∑ j : Fin n, χ (ω j) • y j = S_aligned + S_rem := by
    dsimp [S_aligned, S_rem]
    rw [smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul, ← add_mul, ← RCLike.ofReal_add, add_sub_cancel, mul_smul]
  have hrem_le : ‖S_rem‖ ≤ ((n : ℝ) - 1) * M * (1 + η) := by
    calc ‖S_rem‖
        ≤ ∑ j : Fin n, ‖(((M - ‖x j‖ : ℝ) : 𝕜) * χ (ω j)) • y j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, (M - ‖x j‖) * ‖y j‖ := sum_congr rfl fun j _ ↦ by
          rw [norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (sub_nonneg.2 (hM_ge j)),
            hχ_norm, mul_one]
      _ ≤ ∑ j : Fin n, (M - ‖x j‖) * (1 + η) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_le_1p j) (sub_nonneg.2 (hM_ge j))
      _ = ((n : ℝ) - 1) * M * (1 + η) := by
          rw [← sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← hM_eq]
          ring
  have haligned_ge : M * (1 - ((n : ℝ) - 1) * η - η ^ 2 / 2) ≤ ‖S_aligned‖ := by
    have htri := norm_add_le S_aligned S_rem
    rw [← hsplit, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)] at htri
    have hZ := mul_le_mul_of_nonneg_left (hZ_ge ω) (norm_nonneg x)
    have hM_eq1 : M * ((n : ℝ) - η ^ 2 / 2) - ((n : ℝ) - 1) * M * (1 + η) =
        M * (1 - ((n : ℝ) - 1) * η - η ^ 2 / 2) := by ring
    linarith [hrem_le, htri, hZ, hM_eq1]
  have hTx : T x = ∑ j : Fin n, x j • y j := LinearMap.mkContinuous_apply f _ _ x
  have hdiff_le : ‖T x - S_aligned‖ ≤ η * (1 + η) * M := by
    have hrew : T x - S_aligned = ∑ j : Fin n, (x j - ((‖x j‖ : ℝ) : 𝕜) * χ (ω j)) • y j := by
      rw [hTx]
      dsimp [S_aligned]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
    rw [hrew]
    calc ‖∑ j : Fin n, (x j - ((‖x j‖ : ℝ) : 𝕜) * χ (ω j)) • y j‖
        ≤ ∑ j : Fin n, ‖(x j - ((‖x j‖ : ℝ) : 𝕜) * χ (ω j)) • y j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖x j - ((‖x j‖ : ℝ) : 𝕜) * χ (ω j)‖ * ‖y j‖ :=
          sum_congr rfl fun j _ ↦ norm_smul _ _
      _ ≤ ∑ j : Fin n, (η * ‖x j‖) * (1 + η) :=
          sum_le_sum fun j _ ↦ mul_le_mul (hω j) (hy_le_1p j) (norm_nonneg _) (by positivity)
      _ = η * (1 + η) * M := by
          rw [← sum_mul, ← mul_sum, ← hM_eq]; ring
  have htri2 : ‖S_aligned‖ - ‖T x - S_aligned‖ ≤ ‖T x‖ := by
    have := norm_sub_norm_le S_aligned (T x)
    rw [norm_sub_rev] at this
    linarith
  have hM_nn : 0 ≤ M := norm_nonneg x
  have herr : ((n : ℝ) - 1) * η + η ^ 2 / 2 + η * (1 + η) ≤ ε := by
    have hη_sq : η ^ 2 ≤ η * (1 / 8) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hη_small hη_pos.le
    have h1 : η ^ 2 / 2 + η * (1 + η) ≤ 2 * η := by
      have : η * (1 + η) = η + η ^ 2 := by ring
      linarith
    have h3 : ((n : ℝ) + 1) * η ≤ 4 * (n : ℝ) * η :=
      mul_le_mul_of_nonneg_right (by linarith [hn_ge1]) hη_pos.le
    linarith [hηn_le]
  calc (1 - ε) * ‖x‖
      = M * (1 - ε) := by rw [mul_comm]
    _ ≤ M * (1 - ((n : ℝ) - 1) * η - η ^ 2 / 2) - η * (1 + η) * M := by
        have hstep : M * (1 - ε) ≤ M * (1 - (((n : ℝ) - 1) * η + η ^ 2 / 2 + η * (1 + η))) :=
          mul_le_mul_of_nonneg_left (by linarith [herr]) hM_nn
        have hlin : M * (1 - (((n : ℝ) - 1) * η + η ^ 2 / 2 + η * (1 + η))) =
            M * (1 - ((n : ℝ) - 1) * η - η ^ 2 / 2) - η * (1 + η) * M := by ring
        linarith
    _ ≤ ‖S_aligned‖ - ‖T x - S_aligned‖ := sub_le_sub haligned_ge hdiff_le
    _ ≤ ‖T x‖ := htri2

/-- **Maurey--Pisier `typeIndex = 1` endpoint**: if a nontrivial normed space `X` over `ℝ` or `ℂ`
has no nontrivial Rademacher type `p ∈ (1, 2]`, then `PiLp 1 (Fin n → 𝕜)` embeds
`(1 ± ε)`-isometrically into `X` for every `n` and `ε > 0`. -/
theorem exists_piLp_one_embedding_of_no_nontrivial_type [Nontrivial X]
    (hno : ∀ p : ℝ, 1 < p → p ≤ 2 → ¬∃ C : ℝ≥0, HasType X (ENNReal.ofReal p) C)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] X,
      ∀ x, (1 - ε) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * ‖x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx; simp
  · set η : ℝ := min ε (1 / 2) / (4 * (n : ℝ))
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ min ε (1 / 2) / (4 * (n : ℝ)) := le_rfl
    have ha_eq {G : Type} [Fintype G] [AddCommGroup G] (χ : G → 𝕜)
        (hχ_norm : ∀ g, ‖χ g‖ = 1) (hχ_add : ∀ g h, χ (g + h) = χ g * χ h)
        (hrad_le_χ : ∀ {m : ℕ} (y : Fin m → X),
          rademacherSecondMoment y ≤ 2 * steinhausSecondMoment χ y) :
        steinhausTypeConst χ X n = √(n : ℝ) := by
      refine le_antisymm (steinhausTypeConst_le_sqrt χ hχ_norm n) ?_
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
      · simpa using one_le_steinhausTypeConst (X := X) χ hχ_norm hn
      · by_contra! hlt
        have ha1 : 1 ≤ steinhausTypeConst χ X n := one_le_steinhausTypeConst χ hχ_norm hn
        have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
        set α : ℝ := Real.log (steinhausTypeConst χ X n) / Real.log (n : ℝ)
        have hα0 : 0 ≤ α := div_nonneg (Real.log_nonneg ha1) hlogn.le
        have hα_lt : α < 1 / 2 := by
          rw [div_lt_iff₀ hlogn]
          have h1 : Real.log (steinhausTypeConst χ X n) < Real.log (√(n : ℝ)) :=
            Real.log_lt_log (by linarith) hlt
          rw [Real.log_sqrt (Nat.cast_nonneg n)] at h1
          linarith
        have hpow : (n : ℝ) ^ α = steinhausTypeConst χ X n := by
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ)),
            mul_div_cancel₀ _ hlogn.ne', Real.exp_log (by linarith)]
        have hgt1 : 1 < 1 / (1 / 2 + α) := by
          rw [lt_div_iff₀ (by linarith)]; linarith
        set p : ℝ := min 2 ((1 + 1 / (1 / 2 + α)) / 2)
        have hp1 : 1 < p := lt_min one_lt_two (by linarith)
        have hp2 : p ≤ 2 := min_le_left _ _
        have hp_lt : p < 1 / (1 / 2 + α) := (min_le_right _ _).trans_lt (by linarith)
        exact hno p hp1 hp2 (hasType_of_steinhausTypeConst_le χ hχ_norm hχ_add hrad_le_χ
          hn2 hα0 hpow.ge hp1 hp_lt)
    by_cases hI : (RCLike.I : 𝕜) = 0
    · refine exists_piLp_one_embedding_of_char (rademacherChar 𝕜) rademacherChar_norm
        hn hε hη_pos hη_le ?_
        (ha_eq (rademacherChar 𝕜) rademacherChar_norm rademacherChar_add
          fun y ↦ by
            rw [steinhausSecondMoment_rademacherChar]
            linarith [rademacherSecondMoment_nonneg y])
      intro u hu
      have hueq : u = ((RCLike.re u : ℝ) : 𝕜) := by
        conv_lhs => rw [← RCLike.re_add_im u]
        simp [hI]
      have habs : |RCLike.re u| = 1 := by
        rw [hueq, RCLike.norm_ofReal] at hu; exact hu
      rcases abs_eq zero_le_one |>.1 habs with h1 | hm1
      · refine ⟨0, ?_⟩
        rw [hueq, h1, RCLike.ofReal_one, rademacherChar_apply]; simp [hη_pos.le]
      · refine ⟨1, ?_⟩
        rw [hueq, hm1, RCLike.ofReal_neg, RCLike.ofReal_one, rademacherChar_one]; simp [hη_pos.le]
    · obtain ⟨M, hM⟩ := exists_nat_gt (π / (2 * η))
      have hM_pos : 0 < M := by
        have hpos : 0 < π / (2 * η) := by positivity
        exact_mod_cast hpos.trans hM
      have : NeZero M := ⟨hM_pos.ne'⟩
      have : NeZero (4 * M) := ⟨by omega⟩
      have hpi_le : π / (2 * M) ≤ η := by
        have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ (by positivity : 0 < 2 * η)).1 hM
        linarith
      refine exists_piLp_one_embedding_of_char (rootsChar 𝕜 M) (rootsChar_norm hI M)
        hn hε hη_pos hη_le
        (fun u hu ↦ let ⟨g, hg⟩ := rootsChar_approx hI M hu; ⟨g, hg.trans hpi_le⟩)
        (ha_eq (rootsChar 𝕜 M) (rootsChar_norm hI M) (rootsChar_add hI M)
          fun y ↦ by linarith [(steinhausSecondMoment_rootsChar_equiv hI M y).1])

end EndpointEmbeddings

end TauCeti
