module

public import PaperLib.Analysis.Approximation.UniversalDiscretization.Defs
import PaperLib.Analysis.Approximation.UniversalDiscretization.MaureyRademacher
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# $\varepsilon$-Precision $L_p$-Universal Discretization for Riesz Systems ($2 < p < \infty$)

This module gives a self-contained proof, under standard Lean axioms, of the Dai–Temlyakov
$\varepsilon$-precision $L_p$-universal discretization theorem ($2 < p < \infty$) for finite
measurable uniformly bounded Riesz systems on a probability space.

## Main Result

* `PaperLib.UniversalDiscretization.dai_temlyakov_riesz_eps_lp_discretization`: for every
  $2 < p < \infty$ and $0 < R_1 \le R_2$, there exists $C > 0$ depending only on $(p, R_1, R_2)$
  such that every finite measurable uniformly bounded Riesz system admits an $\varepsilon$-precision
  sparse $L_p$-universal discretization tuple of size at most
  $C \varepsilon^{-7} u^{p/2} (\log \max(2, |I|))^2$.

## References

* F. Dai and V. N. Temlyakov, *Universal sampling discretization*, Constr. Approx. **58** (2023),
  589–605, Theorem 4.1 (DOI: `10.1007/s00365-023-09644-2`).
* B. Kashin, E. Kosov, I. Limonova, and V. Temlyakov, *Sampling discretization and related
  problems*, J. Complexity **71** (2022), 101653 (DOI: `10.1016/j.jco.2022.101653`).
-/

open scoped BigOperators
open MeasureTheory PaperLib.MeasureTheory

public section

namespace PaperLib.UniversalDiscretization

/-! ### 1. Dyadic truncation Rademacher bound -/

private lemma four_mul_add_one_le_max_pow_four {N : ℕ} (hN : 1 ≤ N) :
    4 * N + 1 ≤ (max 2 N) ^ 4 := by
  by_cases h1 : N ≤ 2
  · interval_cases N <;> norm_num
  · push Not at h1
    have hmax : max 2 N = N := max_eq_right (by omega)
    rw [hmax]
    have h3 : 3 ≤ N := by omega
    have h9 : 9 ≤ N * N := by nlinarith
    have h27 : 27 ≤ N * N * N := by nlinarith
    have hpow : N ^ 4 = N * N * N * N := by ring
    rw [hpow]; nlinarith

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrK : 0 ≤ r ^ K := pow_nonneg hr0 K
  have hrew : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
    field_simp [h1r.ne', sub_ne_zero.mpr hr1.ne]; ring
  rw [hrew, div_le_iff₀ h1r, inv_mul_cancel₀ h1r.ne']
  linarith

private lemma rademacher_iSup_trunc_bound {I Idx : Type*} [Fintype I] [Nonempty Idx]
    {m : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ Fintype.card I)
    {p M ε : ℝ} (hp : 2 < p) (hM : 0 < M) (hε0 : 0 < ε) (hε1 : ε < 1)
    (D : I → Fin m → ℂ) (hD : ∀ i j, ‖D i j‖ ≤ 1)
    (a : Idx → I → ℂ) (ha : ∀ idx, ∑ i : I, ‖a idx i‖ ≤ M) :
    let F : Idx → Fin m → ℂ := fun idx j ↦ ∑ i : I, a idx i * D i j
    let Rp : ℝ := ⨆ idx : Idx, (m : ℝ)⁻¹ * ∑ j : Fin m, ‖F idx j‖ ^ p
    let γ : ℝ := (p - 2) / 4
    let C₁ : ℝ := 10 * p * (4 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-γ)) + 4
    let C₂ : ℝ := Real.sqrt 5120 * C₁ / (1 - (2 : ℝ) ^ (-γ))
    ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
        (⨆ idx : Idx, |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * ‖F idx j‖ ^ p|) ≤
      ε / 10 + (ε / 10) * Rp +
        C₂ * ε⁻¹ * Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) *
          Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ)) * Real.sqrt Rp := by
  intro F Rp γ C₁ C₂
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have h2γ_lt : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h2γ_pos : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos zero_lt_two _
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-γ) := sub_pos.mpr h2γ_lt
  have hC₁_ge : 4 ≤ C₁ := by
    have : 0 ≤ 10 * p * (4 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-γ)) := by positivity
    dsimp [C₁]; linarith
  have hC₁_pos : 0 < C₁ := by linarith
  have hF_bd : ∀ idx j, ‖F idx j‖ ≤ M := fun idx j ↦ by
    calc
      ‖F idx j‖ ≤ ∑ i : I, ‖a idx i * D i j‖ := norm_sum_le _ _
      _ = ∑ i : I, ‖a idx i‖ * ‖D i j‖ := by simp only [norm_mul]
      _ ≤ ∑ i : I, ‖a idx i‖ * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hD i j) (norm_nonneg _)
      _ = ∑ i : I, ‖a idx i‖ := by simp only [mul_one]
      _ ≤ M := ha idx
  have hRp_bdd : BddAbove (Set.range fun idx : Idx ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, ‖F idx j‖ ^ p) := by
    refine ⟨M ^ p, ?_⟩
    rintro _ ⟨idx, rfl⟩; dsimp only
    calc
      (m : ℝ)⁻¹ * ∑ j : Fin m, ‖F idx j‖ ^ p ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, M ^ p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            Real.rpow_le_rpow (norm_nonneg _) (hF_bd idx j) hp0.le) (by positivity)
      _ = M ^ p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  have hRp_nn : 0 ≤ Rp := by
    let idx₀ : Idx := Classical.arbitrary Idx
    exact le_trans (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
      (le_ciSup hRp_bdd idx₀)
  have hlog4m_gt1 : 1 < Real.log (4 * (m : ℝ)) := by
    have h4m : Real.exp 1 < 4 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith [Real.exp_one_lt_d9]
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (4 * (m : ℝ)) := Real.log_lt_log (Real.exp_pos 1) h4m
  have hlogN_pos : 0 < Real.log (max 2 (Fintype.card I : ℝ)) :=
    Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_left 2 _))
  have h2p_lt : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  rcases exists_pow_lt_of_lt_one (by positivity : 0 < (ε / 10) / M ^ p) h2p_lt with ⟨K, hK_lt⟩
  let t : ℕ → ℝ := fun k ↦ ((2 : ℝ)⁻¹) ^ k * M
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
  have ht_step : ∀ k, t (k + 1) = t k / 2 := fun k ↦ by
    dsimp [t]; rw [pow_succ]; ring
  have ht_le : ∀ k, t (k + 1) ≤ t k := fun k ↦ by rw [ht_step k]; linarith [ht_pos k]
  have ht0 : t 0 = M := by simp [t]
  have htK : (t K) ^ p ≤ ε / 10 := by
    have hrew : (t K) ^ p = ((2 : ℝ) ^ (-p)) ^ K * M ^ p := by
      dsimp [t]
      rw [Real.mul_rpow (by positivity) hM.le, ← Real.rpow_natCast ((2 : ℝ)⁻¹) K,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) K,
        ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one (2 : ℝ),
        ← Real.rpow_mul (by positivity)]
      congr 2; ring
    rw [hrew]
    exact ((lt_div_iff₀ (by positivity)).mp hK_lt).le
  rcases convex_hull_complex_l1 hM D hD with ⟨v, hvB, hconv⟩
  let A_k : ℕ → ℝ := fun k ↦ C₁ * ε⁻¹ * (2 : ℝ) ^ (γ * (k : ℝ))
  have hAk_ge4 : ∀ k, 4 ≤ A_k k := fun k ↦ by
    have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
    have h2 : 1 ≤ (2 : ℝ) ^ (γ * (k : ℝ)) :=
      Real.one_le_rpow one_le_two (mul_nonneg hγ_pos.le (Nat.cast_nonneg k))
    have h3 : 4 * 1 * 1 ≤ C₁ * ε⁻¹ * (2 : ℝ) ^ (γ * (k : ℝ)) :=
      mul_le_mul (mul_le_mul hC₁_ge h1 zero_le_one (by linarith)) h2 zero_le_one (by positivity)
    simpa [A_k] using h3
  let η_k : ℕ → ℝ := fun k ↦ t k / A_k k
  have hηk_pos : ∀ k, 0 < η_k k := fun k ↦ div_pos (ht_pos k) (by linarith [hAk_ge4 k])
  have hηk_le : ∀ k, η_k k ≤ t k / 4 := fun k ↦
    div_le_div_of_nonneg_left (ht_pos k).le (by norm_num) (hAk_ge4 k)
  let ks : ℕ → ℕ := fun k ↦
    Nat.floor (256 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) / (t k) ^ 2) + 1
  have hks_ge1 : ∀ k, 1 ≤ ks k := fun k ↦ Nat.le_add_left 1 _
  have hks_ub : ∀ k, (ks k : ℝ) ≤
      512 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) / (t k) ^ 2 := fun k ↦ by
    set X := 256 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) / (t k) ^ 2
    have ht_le_M : t k ≤ M := by
      have : ((2 : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      dsimp [t]; nlinarith
    have hX_ge1 : 1 ≤ X := by
      have h1 : (t k) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (ht_pos k).le ht_le_M 2
      have h2 : 1 ≤ (A_k k) ^ 2 := by nlinarith [hAk_ge4 k]
      have h3 : M ^ 2 ≤ M ^ 2 * (A_k k) ^ 2 := le_mul_of_one_le_right (sq_nonneg M) h2
      have h4 : M ^ 2 * (A_k k) ^ 2 ≤ M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hlog4m_gt1.le
      have h5 : (t k) ^ 2 ≤ 256 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) := by
        nlinarith [sq_pos_of_pos hM]
      exact (one_le_div (sq_pos_of_pos (ht_pos k))).mpr h5
    have hfl : (Nat.floor X : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hks_cast : (ks k : ℝ) = (Nat.floor X : ℝ) + 1 := by simp [ks, X]
    rw [hks_cast]
    have h2X : 2 * X = 512 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) / (t k) ^ 2 := by
      dsimp [X]; ring
    linarith
  have hnet_ex : ∀ k : ℕ, ∃ Nk : Finset Idx, Nk.Nonempty ∧
      Nk.card ≤ (Fintype.card (Option (I × Fin 4))) ^ (ks k) ∧
      ∀ idx : Idx, ∃ y ∈ Nk, ∀ j : Fin m, ‖F idx j - F y j‖ ≤ η_k k := fun k ↦ by
    have hcond : 4 * (m : ℝ) *
        Real.exp (-(ks k : ℝ) * (η_k k / 2) ^ 2 / (16 * (2 * M) ^ 2)) < 1 := by
      have hlt : 256 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) / (t k) ^ 2 < (ks k : ℝ) := by
        simpa [ks] using Nat.lt_floor_add_one
          (256 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) / (t k) ^ 2)
      have hAk_pos : 0 < A_k k := by linarith [hAk_ge4 k]
      have hexp_gt : Real.log (4 * (m : ℝ)) <
          (ks k : ℝ) * (η_k k / 2) ^ 2 / (16 * (2 * M) ^ 2) := by
        have hfac : (η_k k / 2) ^ 2 / (16 * (2 * M) ^ 2) =
            (t k) ^ 2 / (256 * M ^ 2 * (A_k k) ^ 2) := by
          dsimp [η_k]; field_simp [hAk_pos.ne', hM.ne']; ring
        rw [mul_div_assoc, hfac]
        have hmul := mul_lt_mul_of_pos_right hlt
          (by positivity : 0 < (t k) ^ 2 / (256 * M ^ 2 * (A_k k) ^ 2))
        have hcancel : 256 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) / (t k) ^ 2 *
            ((t k) ^ 2 / (256 * M ^ 2 * (A_k k) ^ 2)) = Real.log (4 * (m : ℝ)) := by
          field_simp [hM.ne', hAk_pos.ne', (ht_pos k).ne']
        linarith
      have h4m_pos : (0 : ℝ) < 4 * (m : ℝ) := by positivity
      have hneg : -(ks k : ℝ) * (η_k k / 2) ^ 2 / (16 * (2 * M) ^ 2) =
          -((ks k : ℝ) * (η_k k / 2) ^ 2 / (16 * (2 * M) ^ 2)) := by ring
      calc
        4 * (m : ℝ) * Real.exp (-(ks k : ℝ) * (η_k k / 2) ^ 2 / (16 * (2 * M) ^ 2))
          < 4 * (m : ℝ) * Real.exp (-Real.log (4 * (m : ℝ))) := by
              refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) h4m_pos
              rw [hneg]; linarith
        _ = 1 := by rw [Real.exp_neg, Real.exp_log h4m_pos, mul_inv_cancel₀ h4m_pos.ne']
    exact maurey_net_in_subset (hks_ge1 k) (by positivity : 0 < 2 * M) (hηk_pos k) hcond v hvB F
      (fun idx ↦ hconv (a idx) (ha idx))
  choose Nk hNk_ne hNk_card hNk_cov using hnet_ex
  have hlayer_err : ∀ (k : ℕ) (idx y : Idx) (j : Fin m), ‖F idx j - F y j‖ ≤ η_k k →
      |truncLayer p (t (k + 1)) (t k) ‖F idx j‖ - truncLayer p (t (k + 1)) (t k) ‖F y j‖| ≤
        (p * (4 : ℝ) ^ p / A_k k) * ‖F idx j‖ ^ p := by
    intro k idx y j hdist
    have hAk_pos : 0 < A_k k := by linarith [hAk_ge4 k]
    by_cases hsmall : ‖F idx j‖ ≤ t k / 4
    · have h1 : truncLayer p (t (k + 1)) (t k) ‖F idx j‖ = 0 :=
        truncLayer_eq_zero_of_le (ht_le k) (by rw [ht_step k]; linarith [ht_pos k])
      have hy_le : ‖F y j‖ ≤ t (k + 1) := by
        have htri : ‖F y j‖ ≤ ‖F idx j‖ + ‖F idx j - F y j‖ := by
          simpa using norm_sub_le (F idx j) (F idx j - F y j)
        rw [ht_step k]; linarith [hηk_le k]
      have h2 : truncLayer p (t (k + 1)) (t k) ‖F y j‖ = 0 :=
        truncLayer_eq_zero_of_le (ht_le k) hy_le
      rw [h1, h2, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) p)
    · push Not at hsmall
      have hlip := truncLayer_lipschitz (x := ‖F idx j‖) (y := ‖F y j‖)
        hp1 (ht_pos (k + 1)).le (ht_le k)
      have habs : |‖F idx j‖ - ‖F y j‖| ≤ η_k k := (abs_norm_sub_norm_le _ _).trans hdist
      have hpow_mul : (t k) ^ (p - 1) * t k = (t k) ^ p := by
        rw [← Real.rpow_add_one (ht_pos k).ne', sub_add_cancel]
      have htk_pow : (t k) ^ p ≤ (4 : ℝ) ^ p * ‖F idx j‖ ^ p := by
        rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
        exact Real.rpow_le_rpow (ht_pos k).le (by linarith) hp0.le
      calc
        |truncLayer p (t (k + 1)) (t k) ‖F idx j‖ - truncLayer p (t (k + 1)) (t k) ‖F y j‖|
          ≤ p * (t k) ^ (p - 1) * |‖F idx j‖ - ‖F y j‖| := hlip
        _ ≤ p * (t k) ^ (p - 1) * η_k k := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = (p / A_k k) * (t k) ^ p := by dsimp [η_k]; rw [← hpow_mul]; ring
        _ ≤ (p / A_k k) * ((4 : ℝ) ^ p * ‖F idx j‖ ^ p) :=
            mul_le_mul_of_nonneg_left htk_pow (by positivity)
        _ = (p * (4 : ℝ) ^ p / A_k k) * ‖F idx j‖ ^ p := by ring
  have herr_sum : ∑ k ∈ Finset.range K, p * (4 : ℝ) ^ p / A_k k ≤ ε / 10 := by
    have hrew : ∀ k : ℕ, p * (4 : ℝ) ^ p / A_k k =
        (p * (4 : ℝ) ^ p / C₁) * ε * ((2 : ℝ) ^ (-γ)) ^ k := fun k ↦ by
      dsimp [A_k]
      have h2k : ((2 : ℝ) ^ (-γ)) ^ k = ((2 : ℝ) ^ (γ * (k : ℝ)))⁻¹ := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) k, ← Real.rpow_mul (by positivity),
          ← Real.rpow_neg (by positivity)]
        congr 1; ring
      rw [h2k]
      field_simp [hC₁_pos.ne', hε0.ne', (Real.rpow_pos_of_pos zero_lt_two _).ne']
    simp_rw [hrew, ← Finset.mul_sum]
    have hgeom := geom_sum_le_inv h2γ_pos.le h2γ_lt K
    have hC₁_bound : 10 * p * (4 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-γ)) ≤ C₁ := by dsimp [C₁]; linarith
    calc
      (p * (4 : ℝ) ^ p / C₁) * ε * ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-γ)) ^ k
        ≤ (p * (4 : ℝ) ^ p / C₁) * ε * (1 - (2 : ℝ) ^ (-γ))⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (10 * p * (4 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-γ)) / C₁) * (ε / 10) := by
          field_simp [hC₁_pos.ne', h1m_pos.ne']
      _ ≤ 1 * (ε / 10) :=
          mul_le_mul_of_nonneg_right ((div_le_one hC₁_pos).mpr hC₁_bound) (by positivity)
      _ = ε / 10 := one_mul _
  have hσ_bound : ∀ σ : Fin m → Bool,
      (⨆ idx : Idx, |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * ‖F idx j‖ ^ p|) ≤
        ε / 10 + (ε / 10) * Rp +
        ∑ k ∈ Finset.range K, (Nk k).sup' (hNk_ne k) fun y ↦
          |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
            ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖)| := fun σ ↦ by
    refine ciSup_le fun idx ↦ ?_
    have htele : ∀ j : Fin m, ‖F idx j‖ ^ p =
        (min ‖F idx j‖ (t K)) ^ p +
          ∑ k ∈ Finset.range K, truncLayer p (t (k + 1)) (t k) ‖F idx j‖ := fun j ↦
      truncLayer_telescope (p := p) t ht0 (hF_bd idx j) K
    have hsplit : (m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * ‖F idx j‖ ^ p =
        (m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * (min ‖F idx j‖ (t K)) ^ p +
        ∑ k ∈ Finset.range K, (m : ℝ)⁻¹ * ∑ j : Fin m,
          (if σ j then (1 : ℝ) else -1) * truncLayer p (t (k + 1)) (t k) ‖F idx j‖ := by
      simp_rw [htele, mul_add, Finset.sum_add_distrib, mul_add]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hsplit]
    have hterm1 : |(m : ℝ)⁻¹ * ∑ j : Fin m,
        (if σ j then (1 : ℝ) else -1) * (min ‖F idx j‖ (t K)) ^ p| ≤ ε / 10 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
      calc
        (m : ℝ)⁻¹ * |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * (min ‖F idx j‖ (t K)) ^ p|
          ≤ (m : ℝ)⁻¹ * ∑ j : Fin m,
              |(if σ j then (1 : ℝ) else -1) * (min ‖F idx j‖ (t K)) ^ p| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, (t K) ^ p := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
              rw [abs_mul, show |(if σ j then (1 : ℝ) else -1)| = 1 by cases σ j <;> norm_num,
                one_mul, abs_of_nonneg (Real.rpow_nonneg (le_min (norm_nonneg _) (ht_pos K).le) p)]
              exact Real.rpow_le_rpow
                (le_min (norm_nonneg _) (ht_pos K).le) (min_le_right _ _) hp0.le
        _ = (t K) ^ p := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
        _ ≤ ε / 10 := htK
    have hterm_k : ∀ k ∈ Finset.range K,
        |(m : ℝ)⁻¹ * ∑ j : Fin m,
            (if σ j then (1 : ℝ) else -1) * truncLayer p (t (k + 1)) (t k) ‖F idx j‖| ≤
          (p * (4 : ℝ) ^ p / A_k k) * Rp +
          (Nk k).sup' (hNk_ne k) fun y ↦
            |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
              ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖)| := fun k _ ↦ by
      rcases hNk_cov k idx with ⟨y, hyN, hy_dist⟩
      have hdecomp : (m : ℝ)⁻¹ * ∑ j : Fin m,
          (if σ j then (1 : ℝ) else -1) * truncLayer p (t (k + 1)) (t k) ‖F idx j‖ =
          (m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
            (truncLayer p (t (k + 1)) (t k) ‖F idx j‖ -
              truncLayer p (t (k + 1)) (t k) ‖F y j‖) +
          ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
            ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
        have hswap : ∑ j : Fin m, (m : ℝ)⁻¹ *
            ((if σ j then (1 : ℝ) else -1) * truncLayer p (t (k + 1)) (t k) ‖F y j‖) =
            ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
              ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hswap]; ring
      rw [hdecomp]
      refine (abs_add_le _ _).trans (add_le_add ?_ (Finset.le_sup'
        (fun y' ↦ |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
          ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y' j‖)|) hyN))
      rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
      calc
        (m : ℝ)⁻¹ * |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
            (truncLayer p (t (k + 1)) (t k) ‖F idx j‖ - truncLayer p (t (k + 1)) (t k) ‖F y j‖)|
          ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, |(if σ j then (1 : ℝ) else -1) *
            (truncLayer p (t (k + 1)) (t k) ‖F idx j‖ - truncLayer p (t (k + 1)) (t k) ‖F y j‖)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, (p * (4 : ℝ) ^ p / A_k k) * ‖F idx j‖ ^ p := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
              rw [abs_mul, show |(if σ j then (1 : ℝ) else -1)| = 1 by cases σ j <;> norm_num,
                one_mul]
              exact hlayer_err k idx y j (hy_dist j)
        _ = (p * (4 : ℝ) ^ p / A_k k) * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖F idx j‖ ^ p) := by
              rw [← Finset.mul_sum]; ring
        _ ≤ (p * (4 : ℝ) ^ p / A_k k) * Rp :=
              mul_le_mul_of_nonneg_left (le_ciSup hRp_bdd idx) (by
                have := hAk_ge4 k; positivity)
    calc
      |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * (min ‖F idx j‖ (t K)) ^ p +
          ∑ k ∈ Finset.range K, (m : ℝ)⁻¹ * ∑ j : Fin m,
            (if σ j then (1 : ℝ) else -1) * truncLayer p (t (k + 1)) (t k) ‖F idx j‖|
        ≤ |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * (min ‖F idx j‖ (t K)) ^ p| +
          ∑ k ∈ Finset.range K, |(m : ℝ)⁻¹ * ∑ j : Fin m,
            (if σ j then (1 : ℝ) else -1) * truncLayer p (t (k + 1)) (t k) ‖F idx j‖| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ε / 10 + ∑ k ∈ Finset.range K, ((p * (4 : ℝ) ^ p / A_k k) * Rp +
            (Nk k).sup' (hNk_ne k) fun y ↦ |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
              ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖)|) :=
            add_le_add hterm1 (Finset.sum_le_sum hterm_k)
      _ = ε / 10 + (∑ k ∈ Finset.range K, p * (4 : ℝ) ^ p / A_k k) * Rp +
            ∑ k ∈ Finset.range K, (Nk k).sup' (hNk_ne k) fun y ↦
              |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
                ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖)| := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
      _ ≤ ε / 10 + (ε / 10) * Rp +
            ∑ k ∈ Finset.range K, (Nk k).sup' (hNk_ne k) fun y ↦
              |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
                ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖)| := by
            have := mul_le_mul_of_nonneg_right herr_sum hRp_nn
            linarith
  have hrad_k : ∀ k ∈ Finset.range K,
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
          ((Nk k).sup' (hNk_ne k) fun y ↦ |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
            ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖)|) ≤
        Real.sqrt 5120 * C₁ * ε⁻¹ * ((2 : ℝ) ^ (-γ)) ^ k *
          Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) *
            Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ)) * Real.sqrt Rp := by
    intro k _
    set vk : ℝ := Real.sqrt ((t k) ^ p * Rp / (m : ℝ))
    have hvk_nn : 0 ≤ vk := Real.sqrt_nonneg _
    have hvk_sq : vk ^ 2 = (t k) ^ p * Rp / (m : ℝ) := Real.sq_sqrt (by positivity)
    have hvar : ∀ y ∈ Nk k,
        ∑ j : Fin m, ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖) ^ 2 ≤ vk ^ 2 := by
      intro y _
      rw [hvk_sq]
      calc
        ∑ j : Fin m, ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖) ^ 2
          = (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ j : Fin m,
              (truncLayer p (t (k + 1)) (t k) ‖F y j‖) ^ 2) := by
              simp_rw [mul_pow, ← Finset.mul_sum]; ring
        _ ≤ (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ j : Fin m, (t k) ^ p * ‖F y j‖ ^ p) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)) (by positivity)
              have hnn := truncLayer_nonneg hp0.le (ht_pos (k + 1)).le (ht_le k)
                (norm_nonneg (F y j))
              have h1 := truncLayer_le_b_rpow hp0.le (ht_pos (k + 1)).le (ht_le k)
                (norm_nonneg (F y j))
              have h2 := truncLayer_le_z_rpow hp0.le (ht_pos (k + 1)).le (ht_le k)
                (norm_nonneg (F y j))
              rw [sq]
              exact mul_le_mul h1 h2 hnn (by positivity)
        _ = (t k) ^ p * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖F y j‖ ^ p) / (m : ℝ) := by
              rw [← Finset.mul_sum]; ring
        _ ≤ (t k) ^ p * Rp / (m : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_ciSup hRp_bdd y) (by positivity)) hm_pos.le
    have hrm := rademacher_max_le (Nk k) (hNk_ne k)
      (fun y j ↦ (m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖) hvk_nn hvar
    have hcard_opt : Fintype.card (Option (I × Fin 4)) = 4 * Fintype.card I + 1 := by
      simp [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; ring
    have hcard_le : (2 : ℝ) * ((Nk k).card : ℝ) ≤
        (max 2 (Fintype.card I : ℝ)) ^ (5 * ks k) := by
      have hnat : 2 * (Nk k).card ≤ (max 2 (Fintype.card I)) ^ (5 * ks k) := by
        have h1 : (Nk k).card ≤ ((max 2 (Fintype.card I)) ^ 4) ^ (ks k) := by
          refine (hNk_card k).trans ?_
          rw [hcard_opt]
          exact Nat.pow_le_pow_left (four_mul_add_one_le_max_pow_four hN) (ks k)
        have h2 : 2 ≤ (max 2 (Fintype.card I)) ^ (ks k) :=
          le_trans (le_max_left 2 _) (Nat.le_self_pow (by have := hks_ge1 k; omega) _)
        calc
          2 * (Nk k).card ≤ (max 2 (Fintype.card I)) ^ (ks k) *
              ((max 2 (Fintype.card I)) ^ 4) ^ (ks k) := Nat.mul_le_mul h2 h1
          _ = (max 2 (Fintype.card I)) ^ (5 * ks k) := by
              rw [← pow_mul, ← pow_add]; congr 1; ring
      have hcast : ((2 * (Nk k).card : ℕ) : ℝ) ≤
          (((max 2 (Fintype.card I)) ^ (5 * ks k) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast
      simpa [Nat.cast_max] using hcast
    have hlog_le : 2 * Real.log (2 * ((Nk k).card : ℝ)) ≤
        5120 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) *
          Real.log (max 2 (Fintype.card I : ℝ)) / (t k) ^ 2 := by
      have hNk_pos : (0 : ℝ) < 2 * ((Nk k).card : ℝ) := by
        have : (1 : ℝ) ≤ (Nk k).card := Nat.one_le_cast.mpr (hNk_ne k).card_pos
        linarith
      have h1 : Real.log (2 * ((Nk k).card : ℝ)) ≤
          5 * (ks k : ℝ) * Real.log (max 2 (Fintype.card I : ℝ)) := by
        calc
          Real.log (2 * ((Nk k).card : ℝ))
            ≤ Real.log ((max 2 (Fintype.card I : ℝ)) ^ (5 * ks k)) :=
              Real.log_le_log hNk_pos hcard_le
          _ = (5 * ks k : ℕ) * Real.log (max 2 (Fintype.card I : ℝ)) := Real.log_pow _ _
          _ = 5 * (ks k : ℝ) * Real.log (max 2 (Fintype.card I : ℝ)) := by push_cast; ring
      calc
        2 * Real.log (2 * ((Nk k).card : ℝ))
          ≤ 10 * (ks k : ℝ) * Real.log (max 2 (Fintype.card I : ℝ)) := by linarith
        _ ≤ 10 * (512 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) / (t k) ^ 2) *
              Real.log (max 2 (Fintype.card I : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hks_ub k) (by norm_num)) hlogN_pos.le
        _ = 5120 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) *
              Real.log (max 2 (Fintype.card I : ℝ)) / (t k) ^ 2 := by ring
    have hprod_le : vk * Real.sqrt (2 * Real.log (2 * ((Nk k).card : ℝ))) ≤
        Real.sqrt 5120 * C₁ * ε⁻¹ * ((2 : ℝ) ^ (-γ)) ^ k *
          Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) *
            Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ)) * Real.sqrt Rp := by
      have hsq_eq : ((t k) ^ p * Rp / (m : ℝ)) *
          (5120 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) *
            Real.log (max 2 (Fintype.card I : ℝ)) / (t k) ^ 2) =
          (Real.sqrt 5120 * C₁ * ε⁻¹ * ((2 : ℝ) ^ (-γ)) ^ k *
            Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) *
              Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ)) * Real.sqrt Rp) ^ 2 := by
        have htk_pow : (t k) ^ p / (t k) ^ 2 = (t k) ^ (p - 2) := by
          rw [← Real.rpow_two (t k), ← Real.rpow_sub (ht_pos k)]
        have htk_p2 : (t k) ^ (p - 2) = (2 : ℝ) ^ (-(p - 2) * (k : ℝ)) * M ^ (p - 2) := by
          dsimp [t]
          rw [Real.mul_rpow (by positivity) hM.le, ← Real.rpow_natCast ((2 : ℝ)⁻¹) k,
            ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity)]
          congr 2; ring
        have hM_p : M ^ 2 * M ^ (p - 2) = M ^ p := by
          rw [← Real.rpow_two M, ← Real.rpow_add hM, add_sub_cancel]
        have h2_exp : ((2 : ℝ) ^ (γ * (k : ℝ))) ^ 2 * (2 : ℝ) ^ (-(p - 2) * (k : ℝ)) =
            (((2 : ℝ) ^ (-γ)) ^ k) ^ 2 := by
          rw [← Real.rpow_two ((2 : ℝ) ^ (γ * (k : ℝ))), ← Real.rpow_mul (by positivity),
            ← Real.rpow_add zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) k,
            ← Real.rpow_mul (by positivity), ← Real.rpow_two, ← Real.rpow_mul (by positivity)]
          congr 1; dsimp [γ]; ring
        have hsq1 : (Real.sqrt 5120) ^ 2 = 5120 := Real.sq_sqrt (by norm_num)
        have hsq2 : (Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) *
            Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ))) ^ 2 =
            M ^ p * Real.log (4 * (m : ℝ)) *
              Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ) := Real.sq_sqrt (by positivity)
        have hsq3 : (Real.sqrt Rp) ^ 2 = Rp := Real.sq_sqrt hRp_nn
        calc
          ((t k) ^ p * Rp / (m : ℝ)) *
              (5120 * M ^ 2 * (A_k k) ^ 2 * Real.log (4 * (m : ℝ)) *
                Real.log (max 2 (Fintype.card I : ℝ)) / (t k) ^ 2)
            = 5120 * C₁ ^ 2 * (ε⁻¹) ^ 2 *
                (((2 : ℝ) ^ (γ * (k : ℝ))) ^ 2 * ((t k) ^ p / (t k) ^ 2) * M ^ 2) *
                (Real.log (4 * (m : ℝ)) *
                  Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ)) * Rp := by
                dsimp [A_k]; ring
          _ = 5120 * C₁ ^ 2 * (ε⁻¹) ^ 2 * ((((2 : ℝ) ^ (-γ)) ^ k) ^ 2 * M ^ p) *
                (Real.log (4 * (m : ℝ)) *
                  Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ)) * Rp := by
                rw [htk_pow, htk_p2]
                have hmid : ((2 : ℝ) ^ (γ * (k : ℝ))) ^ 2 *
                    ((2 : ℝ) ^ (-(p - 2) * (k : ℝ)) * M ^ (p - 2)) * M ^ 2 =
                    (((2 : ℝ) ^ (-γ)) ^ k) ^ 2 * M ^ p := by
                  calc
                    ((2 : ℝ) ^ (γ * (k : ℝ))) ^ 2 *
                        ((2 : ℝ) ^ (-(p - 2) * (k : ℝ)) * M ^ (p - 2)) * M ^ 2
                      = (((2 : ℝ) ^ (γ * (k : ℝ))) ^ 2 * (2 : ℝ) ^ (-(p - 2) * (k : ℝ))) *
                          (M ^ 2 * M ^ (p - 2)) := by ring
                    _ = (((2 : ℝ) ^ (-γ)) ^ k) ^ 2 * M ^ p := by rw [h2_exp, hM_p]
                rw [hmid]
          _ = (Real.sqrt 5120 * C₁ * ε⁻¹ * ((2 : ℝ) ^ (-γ)) ^ k *
                Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) *
                  Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ)) * Real.sqrt Rp) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsq1, hsq2, hsq3]; ring
      have hmul_sq : (vk * Real.sqrt (2 * Real.log (2 * ((Nk k).card : ℝ)))) ^ 2 ≤
          (Real.sqrt 5120 * C₁ * ε⁻¹ * ((2 : ℝ) ^ (-γ)) ^ k *
            Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) *
              Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ)) * Real.sqrt Rp) ^ 2 := by
        rw [mul_pow, hvk_sq, Real.sq_sqrt (by
          have : (1 : ℝ) ≤ (Nk k).card := Nat.one_le_cast.mpr (hNk_ne k).card_pos
          have : 0 ≤ Real.log (2 * ((Nk k).card : ℝ)) := Real.log_nonneg (by linarith)
          linarith), ← hsq_eq]
        exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hmul_sq
    exact hrm.trans hprod_le
  calc
    ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
        (⨆ idx : Idx, |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * ‖F idx j‖ ^ p|)
      ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, (ε / 10 + (ε / 10) * Rp +
          ∑ k ∈ Finset.range K, (Nk k).sup' (hNk_ne k) fun y ↦
            |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
              ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖)|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hσ_bound σ) (by positivity)
    _ = ε / 10 + (ε / 10) * Rp + ∑ k ∈ Finset.range K, ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
          ((Nk k).sup' (hNk_ne k) fun y ↦ |∑ j : Fin m, (if σ j then (1 : ℝ) else -1) *
            ((m : ℝ)⁻¹ * truncLayer p (t (k + 1)) (t k) ‖F y j‖)|) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc]
          push_cast
          rw [inv_mul_cancel₀ (by positivity), one_mul, Finset.sum_comm, Finset.mul_sum]
    _ ≤ ε / 10 + (ε / 10) * Rp + ∑ k ∈ Finset.range K,
          (Real.sqrt 5120 * C₁ * ε⁻¹ * ((2 : ℝ) ^ (-γ)) ^ k *
            Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) *
              Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ)) * Real.sqrt Rp) :=
          add_le_add le_rfl (Finset.sum_le_sum hrad_k)
    _ = ε / 10 + (ε / 10) * Rp + (Real.sqrt 5120 * C₁ * ε⁻¹ *
          Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) *
            Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ)) * Real.sqrt Rp) *
          ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-γ)) ^ k := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ε / 10 + (ε / 10) * Rp + (Real.sqrt 5120 * C₁ * ε⁻¹ *
          Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) *
            Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ)) * Real.sqrt Rp) *
          (1 - (2 : ℝ) ^ (-γ))⁻¹ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (geom_sum_le_inv h2γ_pos.le h2γ_lt K) (by positivity))
    _ = ε / 10 + (ε / 10) * Rp + C₂ * ε⁻¹ *
          Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) *
            Real.log (max 2 (Fintype.card I : ℝ)) / (m : ℝ)) * Real.sqrt Rp := by
          dsimp [C₂]; ring

/-! ### 2. Riesz $\ell_1$-bound and countable rational sphere density -/

private lemma lpNorm_rpow_eq_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℝ} (hp : 0 < p) {f : Ω → ℂ} (hf_meas : Measurable f) :
    MeasureTheory.lpNorm f (ENNReal.ofReal p) μ ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  have hlp := lpNorm_eq_integral_norm_rpow_toReal (μ := μ)
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf_meas.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp.le] at hlp
  rw [hlp, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

private lemma riesz_l1_bound {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {p R₁ R₂ : ℝ} (hp : 2 < p)
    {D : I → Ω → ℂ} (hD_meas : ∀ i, Measurable (D i))
    (hD_ub : IsUniformlyBoundedSystem D) (hR : IsRieszSystem μ D R₁ R₂)
    {u : ℕ} (J : Finset I) (hJ : J.card ≤ u) (a : I → ℂ) :
    ∑ i ∈ J, ‖a i‖ ≤
      R₁⁻¹ * Real.sqrt (u : ℝ) *
        MeasureTheory.lpNorm (∑ i ∈ J, a i • D i) (ENNReal.ofReal p) μ := by
  rcases hR with ⟨hR₁, _, hR_bd⟩
  have hcs : (∑ i ∈ J, ‖a i‖) ^ 2 ≤ (J.card : ℝ) * ∑ i ∈ J, ‖a i‖ ^ 2 := by
    have hnn : 0 ≤ ∑ i ∈ J, ∑ j ∈ J, (‖a i‖ - ‖a j‖) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ J, ∑ j ∈ J, (‖a i‖ - ‖a j‖) ^ 2 =
        2 * ((J.card : ℝ) * ∑ i ∈ J, ‖a i‖ ^ 2 - (∑ i ∈ J, ‖a i‖) ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hcs_sqrt : ∑ i ∈ J, ‖a i‖ ≤ Real.sqrt (u : ℝ) * Real.sqrt (∑ i ∈ J, ‖a i‖ ^ 2) := by
    have hsq : (∑ i ∈ J, ‖a i‖) ^ 2 ≤
        (Real.sqrt (u : ℝ) * Real.sqrt (∑ i ∈ J, ‖a i‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg u),
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      exact hcs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ)
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
    exact (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) (by positivity)).mp hsq
  have h2le : (2 : ENNReal) ≤ ENNReal.ofReal p := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hf_meas : Measurable (∑ i ∈ J, a i • D i) := by
    have heq : (∑ i ∈ J, a i • D i) = fun x ↦ ∑ i ∈ J, a i * D i x := by
      ext x; simp [Finset.sum_apply]
    rw [heq]
    exact Finset.measurable_sum J fun i _ ↦ (hD_meas i).const_mul (a i)
  have hf_mem : MemLp (∑ i ∈ J, a i • D i) (ENNReal.ofReal p) μ :=
    MemLp.of_bound hf_meas.aestronglyMeasurable (∑ i ∈ J, ‖a i‖)
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc
          ‖∑ i ∈ J, a i * D i x‖ ≤ ∑ i ∈ J, ‖a i * D i x‖ := norm_sum_le _ _
          _ = ∑ i ∈ J, ‖a i‖ * ‖D i x‖ := by simp only [norm_mul]
          _ ≤ ∑ i ∈ J, ‖a i‖ * 1 :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hD_ub i x) (norm_nonneg _)
          _ = ∑ i ∈ J, ‖a i‖ := by simp only [mul_one])
  have hlp_mono : MeasureTheory.lpNorm (∑ i ∈ J, a i • D i) 2 μ ≤
      MeasureTheory.lpNorm (∑ i ∈ J, a i • D i) (ENNReal.ofReal p) μ :=
    ENNReal.toReal_mono hf_mem.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le h2le)
  have hriesz := (hR_bd J a).1.trans hlp_mono
  have hsqrt_le : Real.sqrt (∑ i ∈ J, ‖a i‖ ^ 2) ≤
      R₁⁻¹ * MeasureTheory.lpNorm (∑ i ∈ J, a i • D i) (ENNReal.ofReal p) μ := by
    rw [inv_mul_eq_div, le_div_iff₀' hR₁]
    exact hriesz
  calc
    ∑ i ∈ J, ‖a i‖ ≤ Real.sqrt (u : ℝ) * Real.sqrt (∑ i ∈ J, ‖a i‖ ^ 2) := hcs_sqrt
    _ ≤ Real.sqrt (u : ℝ) *
          (R₁⁻¹ * MeasureTheory.lpNorm (∑ i ∈ J, a i • D i) (ENNReal.ofReal p) μ) :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
    _ = R₁⁻¹ * Real.sqrt (u : ℝ) *
          MeasureTheory.lpNorm (∑ i ∈ J, a i • D i) (ENNReal.ofReal p) μ := by ring

private abbrev RatIdx (I : Type*) (u : ℕ) :=
  {q : {J : Finset I // J.card ≤ u} × (I → ℚ × ℚ) // ∃ i ∈ q.1.val, q.2 i ≠ (0, 0)}

private lemma riesz_countable_sphere {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype I] {p R₁ R₂ ε : ℝ} (hp : 2 < p)
    (hε0 : 0 < ε) (hε1 : ε < 1) {D : I → Ω → ℂ}
    (hD_meas : ∀ i, Measurable (D i)) (hD_ub : IsUniformlyBoundedSystem D)
    (hR : IsRieszSystem μ D R₁ R₂) {u : ℕ} (hu1 : 1 ≤ u) (huN : u ≤ Fintype.card I) :
    ∃ a : RatIdx I u → I → ℂ,
      Countable (RatIdx I u) ∧ Nonempty (RatIdx I u) ∧
      (∀ idx, ∑ i : I, ‖a idx i‖ ≤ R₁⁻¹ * Real.sqrt (u : ℝ)) ∧
      (∀ idx, Measurable fun x ↦ ‖∑ i : I, a idx i * D i x‖ ^ p) ∧
      (∀ idx, ∫ x, ‖∑ i : I, a idx i * D i x‖ ^ p ∂μ = 1) ∧
      (∀ {m : ℕ}, 1 ≤ m → ∀ (ξ : Fin m → Ω),
        (∀ idx : RatIdx I u,
          |(m : ℝ)⁻¹ * (∑ j : Fin m, ‖∑ i : I, a idx i * D i (ξ j)‖ ^ p) - 1| ≤ ε) →
        IsSparseEpsLpUniversalDiscretization μ p ε D u ξ) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hR₁ : 0 < R₁ := hR.1
  let rawA : RatIdx I u → I → ℂ := fun idx i ↦
    if i ∈ idx.val.1.val then ((idx.val.2 i).1 : ℝ) + ((idx.val.2 i).2 : ℝ) * Complex.I else 0
  let rawF : RatIdx I u → Ω → ℂ := fun idx ↦ ∑ i ∈ idx.val.1.val, rawA idx i • D i
  have hrawF_meas : ∀ idx, Measurable (rawF idx) := fun idx ↦ by
    have heq : rawF idx = fun x ↦ ∑ i ∈ idx.val.1.val, rawA idx i * D i x := by
      ext x; simp [rawF, Finset.sum_apply]
    rw [heq]
    exact Finset.measurable_sum _ fun i _ ↦ (hD_meas i).const_mul _
  have hraw_pos : ∀ idx : RatIdx I u, 0 < MeasureTheory.lpNorm (rawF idx) (ENNReal.ofReal p) μ := by
    intro idx
    rcases idx.property with ⟨i₀, hi₀J, hi₀ne⟩
    have hcoeff_ne : rawA idx i₀ ≠ 0 := by
      simp only [rawA, hi₀J, ↓reduceIte]
      intro h0
      have hre : ((idx.val.2 i₀).1 : ℝ) = 0 := by
        have := congr_arg Complex.re h0
        simpa using this
      have him : ((idx.val.2 i₀).2 : ℝ) = 0 := by
        have := congr_arg Complex.im h0
        simpa using this
      exact hi₀ne (Prod.ext (Rat.cast_eq_zero.mp hre) (Rat.cast_eq_zero.mp him))
    have hl1_pos : 0 < ∑ i ∈ idx.val.1.val, ‖rawA idx i‖ :=
      lt_of_lt_of_le (norm_pos_iff.mpr hcoeff_ne)
        (Finset.single_le_sum (f := fun i ↦ ‖rawA idx i‖) (fun i _ ↦ norm_nonneg _) hi₀J)
    have hb := riesz_l1_bound μ hp hD_meas hD_ub hR idx.val.1.val idx.val.1.property (rawA idx)
    by_contra hle
    push Not at hle
    have hlp0 : MeasureTheory.lpNorm (rawF idx) (ENNReal.ofReal p) μ = 0 :=
      le_antisymm hle lpNorm_nonneg
    dsimp [rawF] at hlp0
    rw [hlp0, mul_zero] at hb
    linarith
  let normA : RatIdx I u → I → ℂ := fun idx i ↦
    ((MeasureTheory.lpNorm (rawF idx) (ENNReal.ofReal p) μ : ℝ) : ℂ)⁻¹ * rawA idx i
  have hnormF_eq : ∀ idx x, ∑ i : I, normA idx i * D i x =
      (((MeasureTheory.lpNorm (rawF idx) (ENNReal.ofReal p) μ : ℝ) : ℂ)⁻¹ • rawF idx) x := by
    intro idx x
    simp only [Pi.smul_apply, smul_eq_mul, rawF, Finset.sum_apply, Finset.mul_sum, normA, mul_assoc]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp [rawA, hi]
  have hne : Nonempty (RatIdx I u) := by
    have hcard_pos : 0 < Fintype.card I := lt_of_lt_of_le (by omega) huN
    rcases Fintype.card_pos_iff.mp hcard_pos with ⟨i₀⟩
    refine ⟨⟨⟨⟨{i₀}, by simpa using hu1⟩, fun i ↦ if i = i₀ then (1, 0) else (0, 0)⟩,
      ⟨i₀, Finset.mem_singleton_self i₀, by simp⟩⟩⟩
  refine ⟨normA, inferInstance, hne, ?_, ?_, ?_, ?_⟩
  · intro idx
    have hpos := hraw_pos idx
    have hsum_eq : ∑ i : I, ‖normA idx i‖ =
        (MeasureTheory.lpNorm (rawF idx) (ENNReal.ofReal p) μ)⁻¹ *
          ∑ i ∈ idx.val.1.val, ‖rawA idx i‖ := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_ |>.trans ?_
      · intro i _ hi; simp [rawA, hi]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [normA, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [hsum_eq]
    have hb := riesz_l1_bound μ hp hD_meas hD_ub hR idx.val.1.val idx.val.1.property (rawA idx)
    calc
      (MeasureTheory.lpNorm (rawF idx) (ENNReal.ofReal p) μ)⁻¹ * ∑ i ∈ idx.val.1.val, ‖rawA idx i‖
        ≤ (MeasureTheory.lpNorm (rawF idx) (ENNReal.ofReal p) μ)⁻¹ *
            (R₁⁻¹ * Real.sqrt (u : ℝ) * MeasureTheory.lpNorm (rawF idx) (ENNReal.ofReal p) μ) :=
          mul_le_mul_of_nonneg_left hb (inv_pos.mpr hpos).le
      _ = R₁⁻¹ * Real.sqrt (u : ℝ) := by field_simp [hpos.ne']
  · intro idx
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ (hD_meas i).const_mul _).norm.pow_const p
  · intro idx
    have hpos := hraw_pos idx
    have hfn : (fun x ↦ ∑ i : I, normA idx i * D i x) =
        ((MeasureTheory.lpNorm (rawF idx) (ENNReal.ofReal p) μ : ℝ) : ℂ)⁻¹ • rawF idx :=
      funext (hnormF_eq idx)
    have hmeas_n : Measurable (fun x ↦ ∑ i : I, normA idx i * D i x) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (hD_meas i).const_mul _
    rw [← lpNorm_rpow_eq_integral μ hp0 hmeas_n, hfn, lpNorm_const_smul, coe_nnNorm, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne', Real.one_rpow]
  · intro m hm ξ hrat
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    refine ⟨by omega, fun f hf ↦ ?_⟩
    rcases mem_sparseSet_iff_exists_sum.mp hf with ⟨J, c, hJ, rfl⟩
    have hf_meas : Measurable (∑ i ∈ J, c i • D i) := by
      have heq : (∑ i ∈ J, c i • D i) = fun x ↦ ∑ i ∈ J, c i * D i x := by
        ext x; simp [Finset.sum_apply]
      rw [heq]
      exact Finset.measurable_sum J fun i _ ↦ (hD_meas i).const_mul _
    rcases eq_or_lt_of_le (lpNorm_nonneg (f := ∑ i ∈ J, c i • D i) (p := ENNReal.ofReal p) (μ := μ))
      with hlp0 | hlp_pos
    · have hc0 : ∀ i ∈ J, c i = 0 := fun i hi ↦ by
        have hb := riesz_l1_bound μ hp hD_meas hD_ub hR J hJ c
        rw [← hlp0, mul_zero] at hb
        have hle : ‖c i‖ ≤ 0 := (Finset.single_le_sum (fun j _ ↦ norm_nonneg _) hi).trans hb
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have hf0 : (∑ i ∈ J, c i • D i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hc0 i hi, zero_smul]
      rw [hf0]
      simp [Real.zero_rpow hp0.ne']
    · set B : ℝ := ∑ i ∈ J, ‖c i‖
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
      have hf_bd : ∀ x, ‖(∑ i ∈ J, c i • D i) x‖ ≤ B := fun x ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc
          ‖∑ i ∈ J, c i * D i x‖ ≤ ∑ i ∈ J, ‖c i * D i x‖ := norm_sum_le _ _
          _ = ∑ i ∈ J, ‖c i‖ * ‖D i x‖ := by simp only [norm_mul]
          _ ≤ ∑ i ∈ J, ‖c i‖ * 1 :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hD_ub i x) (norm_nonneg _)
          _ = B := by simp only [mul_one, B]
      have hf_int : MeasureTheory.lpNorm (∑ i ∈ J, c i • D i) (ENNReal.ofReal p) μ ^ p =
          ∫ x, ‖(∑ i ∈ J, c i • D i) x‖ ^ p ∂μ := lpNorm_rpow_eq_integral μ hp0 hf_meas
      have hint_pos : 0 < ∫ x, ‖(∑ i ∈ J, c i • D i) x‖ ^ p ∂μ := by
        rw [← hf_int]; exact Real.rpow_pos_of_pos hlp_pos p
      have happrox : ∀ δ : ℝ, 0 < δ →
          (1 - ε) * (∫ x, ‖(∑ i ∈ J, c i • D i) x‖ ^ p ∂μ) - δ ≤
            (1 / (m : ℝ)) * ∑ j : Fin m, ‖(∑ i ∈ J, c i • D i) (ξ j)‖ ^ p ∧
          (1 / (m : ℝ)) * ∑ j : Fin m, ‖(∑ i ∈ J, c i • D i) (ξ j)‖ ^ p ≤
            (1 + ε) * (∫ x, ‖(∑ i ∈ J, c i • D i) x‖ ^ p ∂μ) + δ := by
        intro δ hδ
        set L : ℝ := p * (B + 1) ^ (p - 1)
        have hL_pos : 0 < L := by positivity
        set η : ℝ :=
          min 1 (min (δ / (3 * L)) ((∫ x, ‖(∑ i ∈ J, c i • D i) x‖ ^ p ∂μ) / (2 * L)))
        have hη_pos : 0 < η := by
          have h1 : 0 < δ / (3 * L) := by positivity
          have h2 : 0 < (∫ x, ‖(∑ i ∈ J, c i • D i) x‖ ^ p ∂μ) / (2 * L) := by positivity
          exact lt_min zero_lt_one (lt_min h1 h2)
        have hη_le1 : η ≤ 1 := min_le_left _ _
        have hη_le_δ : L * η ≤ δ / 3 := by
          have : η ≤ δ / (3 * L) := (min_le_right _ _).trans (min_le_left _ _)
          have := mul_le_mul_of_nonneg_left this hL_pos.le
          have hrew : L * (δ / (3 * L)) = δ / 3 := by field_simp [hL_pos.ne']
          linarith
        have hη_le_int : L * η ≤ (∫ x, ‖(∑ i ∈ J, c i • D i) x‖ ^ p ∂μ) / 2 := by
          have : η ≤ (∫ x, ‖(∑ i ∈ J, c i • D i) x‖ ^ p ∂μ) / (2 * L) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have := mul_le_mul_of_nonneg_left this hL_pos.le
          have hrew : L * ((∫ x, ‖(∑ i ∈ J, c i • D i) x‖ ^ p ∂μ) / (2 * L)) =
              (∫ x, ‖(∑ i ∈ J, c i • D i) x‖ ^ p ∂μ) / 2 := by field_simp [hL_pos.ne']
          linarith
        have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (by omega)
        have hq_ex : ∀ i : I, ∃ q : ℚ × ℚ,
            |(q.1 : ℝ) - (c i).re| < η / (2 * (u : ℝ)) ∧
            |(q.2 : ℝ) - (c i).im| < η / (2 * (u : ℝ)) := fun i ↦ by
          have hstep : 0 < η / (2 * (u : ℝ)) := by positivity
          rcases exists_rat_btwn
            (show (c i).re - η / (2 * (u : ℝ)) < (c i).re + η / (2 * (u : ℝ)) by linarith) with
            ⟨q1, hq1l, hq1r⟩
          rcases exists_rat_btwn
            (show (c i).im - η / (2 * (u : ℝ)) < (c i).im + η / (2 * (u : ℝ)) by linarith) with
            ⟨q2, hq2l, hq2r⟩
          exact ⟨(q1, q2),
            abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        choose q hq using hq_ex
        let c' : I → ℂ := fun i ↦ ((q i).1 : ℝ) + ((q i).2 : ℝ) * Complex.I
        let f' : Ω → ℂ := ∑ i ∈ J, c' i • D i
        have hf'_meas : Measurable f' := by
          have heq : f' = fun x ↦ ∑ i ∈ J, c' i * D i x := by ext x; simp [f', Finset.sum_apply]
          rw [heq]; exact Finset.measurable_sum J fun i _ ↦ (hD_meas i).const_mul _
        have hpt_dist : ∀ x : Ω, ‖f' x - (∑ i ∈ J, c i • D i) x‖ ≤ η := fun x ↦ by
          have hsub : f' x - (∑ i ∈ J, c i • D i) x = ∑ i ∈ J, (c' i - c i) * D i x := by
            simp only [f', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
              sub_mul]
          rw [hsub]
          have hcd : ∀ i : I, ‖c' i - c i‖ ≤ η / (u : ℝ) := fun i ↦ by
            have h1 : ‖c' i - c i‖ ≤ |(c' i - c i).re| + |(c' i - c i).im| :=
              Complex.norm_le_abs_re_add_abs_im _
            have hre : (c' i - c i).re = ((q i).1 : ℝ) - (c i).re := by simp [c']
            have him : (c' i - c i).im = ((q i).2 : ℝ) - (c i).im := by simp [c']
            have hhalf : η / (2 * (u : ℝ)) + η / (2 * (u : ℝ)) = η / (u : ℝ) := by ring
            rw [hre, him] at h1
            linarith [(hq i).1, (hq i).2, hhalf]
          calc
            ‖∑ i ∈ J, (c' i - c i) * D i x‖ ≤ ∑ i ∈ J, ‖(c' i - c i) * D i x‖ := norm_sum_le _ _
            _ = ∑ i ∈ J, ‖c' i - c i‖ * ‖D i x‖ := by simp only [norm_mul]
            _ ≤ ∑ _i ∈ J, (η / (u : ℝ)) := Finset.sum_le_sum fun i _ ↦ by
                calc
                  ‖c' i - c i‖ * ‖D i x‖ ≤ (η / (u : ℝ)) * 1 :=
                    mul_le_mul (hcd i) (hD_ub i x) (norm_nonneg _) (by positivity)
                  _ = η / (u : ℝ) := mul_one _
            _ = (J.card : ℝ) * (η / (u : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (u : ℝ) * (η / (u : ℝ)) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ) (by positivity)
            _ = η := mul_div_cancel₀ η hu_pos.ne'
        have hf'_bd : ∀ x : Ω, ‖f' x‖ ≤ B + 1 := fun x ↦ by
          have htri : ‖f' x‖ ≤ ‖(∑ i ∈ J, c i • D i) x‖ + ‖f' x - (∑ i ∈ J, c i • D i) x‖ := by
            simpa using norm_add_le ((∑ i ∈ J, c i • D i) x) (f' x - (∑ i ∈ J, c i • D i) x)
          linarith [hf_bd x, hpt_dist x]
        have hrpow_diff : ∀ x : Ω, |‖f' x‖ ^ p - ‖(∑ i ∈ J, c i • D i) x‖ ^ p| ≤ L * η := fun x ↦
          (rpow_sub_abs_le hp1 (norm_nonneg _) (norm_nonneg _) (hf'_bd x)
            ((hf_bd x).trans (by linarith))).trans
            (mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (hpt_dist x))
              (by positivity))
        have hint_f_int : Integrable (fun x ↦ ‖(∑ i ∈ J, c i • D i) x‖ ^ p) μ :=
          Integrable.of_bound (hf_meas.norm.pow_const p).aestronglyMeasurable ((B + 1) ^ p)
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
              exact Real.rpow_le_rpow (norm_nonneg _) ((hf_bd x).trans (by linarith)) hp0.le)
        have hint_f'_int : Integrable (fun x ↦ ‖f' x‖ ^ p) μ :=
          Integrable.of_bound (hf'_meas.norm.pow_const p).aestronglyMeasurable ((B + 1) ^ p)
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
              exact Real.rpow_le_rpow (norm_nonneg _) (hf'_bd x) hp0.le)
        have hint_diff :
            |(∫ x, ‖f' x‖ ^ p ∂μ) - (∫ x, ‖(∑ i ∈ J, c i • D i) x‖ ^ p ∂μ)| ≤ L * η := by
          rw [← integral_sub hint_f'_int hint_f_int]
          calc
            |∫ x, (‖f' x‖ ^ p - ‖(∑ i ∈ J, c i • D i) x‖ ^ p) ∂μ|
              ≤ ∫ x, |‖f' x‖ ^ p - ‖(∑ i ∈ J, c i • D i) x‖ ^ p| ∂μ := abs_integral_le_integral_abs
            _ ≤ ∫ _, (L * η) ∂μ := integral_mono (hint_f'_int.sub hint_f_int).abs
                (integrable_const _) hrpow_diff
            _ = L * η := by simp
        have hemp_diff : |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f' (ξ j)‖ ^ p -
            (1 / (m : ℝ)) * ∑ j : Fin m, ‖(∑ i ∈ J, c i • D i) (ξ j)‖ ^ p| ≤ L * η := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_pos (one_div_pos.mpr hm_pos)]
          calc
            (1 / (m : ℝ)) * |∑ j : Fin m, (‖f' (ξ j)‖ ^ p - ‖(∑ i ∈ J, c i • D i) (ξ j)‖ ^ p)|
              ≤ (1 / (m : ℝ)) * ∑ j : Fin m, |‖f' (ξ j)‖ ^ p - ‖(∑ i ∈ J, c i • D i) (ξ j)‖ ^ p| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ (1 / (m : ℝ)) * ∑ _j : Fin m, (L * η) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun j _ ↦ hrpow_diff (ξ j)) (by positivity)
            _ = L * η := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  one_div, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
        have hf'_int_pos : 0 < ∫ x, ‖f' x‖ ^ p ∂μ := by
          have := (abs_le.mp hint_diff).1
          linarith
        have hq_nz : ∃ i ∈ J, q i ≠ (0, 0) := by
          by_contra hall
          push Not at hall
          have hf'0 : ∀ x, f' x = 0 := fun x ↦ by
            simp only [f', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hqi := hall i hi
            simp [c', hqi]
          have : ∫ x, ‖f' x‖ ^ p ∂μ = 0 := by
            simp [hf'0, Real.zero_rpow hp0.ne']
          linarith
        let idx : RatIdx I u := ⟨⟨⟨J, hJ⟩, q⟩, hq_nz⟩
        have hraw_eq : rawF idx = f' := by
          ext x
          simp only [rawF, f', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [rawA, idx, hi, c']
        have hlp_f'_pos : 0 < MeasureTheory.lpNorm f' (ENNReal.ofReal p) μ := by
          rw [← hraw_eq]; exact hraw_pos idx
        have hscale_emp : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖∑ i : I, normA idx i * D i (ξ j)‖ ^ p =
            (MeasureTheory.lpNorm f' (ENNReal.ofReal p) μ ^ p)⁻¹ *
              ((1 / (m : ℝ)) * ∑ j : Fin m, ‖f' (ξ j)‖ ^ p) := by
          have hpt : ∀ j : Fin m, ‖∑ i : I, normA idx i * D i (ξ j)‖ ^ p =
              (MeasureTheory.lpNorm f' (ENNReal.ofReal p) μ ^ p)⁻¹ * ‖f' (ξ j)‖ ^ p := fun j ↦ by
            rw [hnormF_eq idx (ξ j), hraw_eq, Pi.smul_apply, norm_smul, norm_inv,
              Complex.norm_real, Real.norm_of_nonneg hlp_f'_pos.le,
              Real.mul_rpow (inv_nonneg.mpr hlp_f'_pos.le) (norm_nonneg _),
              Real.inv_rpow hlp_f'_pos.le]
          simp_rw [hpt, ← Finset.mul_sum, one_div]; ring
        have hf'_rat := hrat idx
        rw [hscale_emp, lpNorm_rpow_eq_integral μ hp0 hf'_meas] at hf'_rat
        have hf'_bounds : (1 - ε) * (∫ x, ‖f' x‖ ^ p ∂μ) ≤
            (1 / (m : ℝ)) * ∑ j : Fin m, ‖f' (ξ j)‖ ^ p ∧
            (1 / (m : ℝ)) * ∑ j : Fin m, ‖f' (ξ j)‖ ^ p ≤
            (1 + ε) * (∫ x, ‖f' x‖ ^ p ∂μ) := by
          rcases abs_le.mp hf'_rat with ⟨hlo, hhi⟩
          constructor
          · have := mul_le_mul_of_nonneg_right hlo hf'_int_pos.le
            have h1 : ((∫ x, ‖f' x‖ ^ p ∂μ)⁻¹ * ((1 / (m : ℝ)) * ∑ j : Fin m, ‖f' (ξ j)‖ ^ p) - 1) *
                (∫ x, ‖f' x‖ ^ p ∂μ) =
                (1 / (m : ℝ)) * ∑ j : Fin m, ‖f' (ξ j)‖ ^ p - ∫ x, ‖f' x‖ ^ p ∂μ := by
              field_simp [hf'_int_pos.ne']
            linarith
          · have := mul_le_mul_of_nonneg_right hhi hf'_int_pos.le
            have h1 : ((∫ x, ‖f' x‖ ^ p ∂μ)⁻¹ * ((1 / (m : ℝ)) * ∑ j : Fin m, ‖f' (ξ j)‖ ^ p) - 1) *
                (∫ x, ‖f' x‖ ^ p ∂μ) =
                (1 / (m : ℝ)) * ∑ j : Fin m, ‖f' (ξ j)‖ ^ p - ∫ x, ‖f' x‖ ^ p ∂μ := by
              field_simp [hf'_int_pos.ne']
            linarith
        rcases abs_le.mp hint_diff with ⟨hd1, hd2⟩
        rcases abs_le.mp hemp_diff with ⟨he1, he2⟩
        constructor
        · have h1 : (1 - ε) * (L * η) ≤ L * η := by nlinarith
          nlinarith [hf'_bounds.1]
        · have h2 : (1 + ε) * (L * η) ≤ 2 * (L * η) := by nlinarith
          nlinarith [hf'_bounds.2]
      rw [hf_int]
      constructor
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        linarith [(happrox δ hδ).1]
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        linarith [(happrox δ hδ).2]

/-! ### 3. Main theorem: Dai–Temlyakov $\varepsilon$-precision $L_p$-universal discretization -/

private lemma riesz_beta_le_eps_div_ten {p R₁ C₂ ε : ℝ} {u N : ℕ}
    (hp : 2 < p) (hR₁ : 0 < R₁) (hC₂_pos : 0 < C₂)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hu1 : 1 ≤ u) (huN : u ≤ N) :
    let A : ℝ := (20 * C₂) ^ 2 * R₁ ^ (-p)
    let C : ℝ := max 8 (max (4 * max 1 (A * (16 + p / 2))) (1024 * A ^ 2))
    let L : ℝ := Real.log (max 2 (N : ℝ))
    let X : ℝ := C * ε ^ (-7 : ℤ) * (u : ℝ) ^ (p / 2) * L ^ 2
    let m : ℕ := Nat.floor X
    let M : ℝ := R₁⁻¹ * Real.sqrt (u : ℝ)
    1 ≤ m ∧ (m : ℝ) ≤ X ∧
      C₂ * ε⁻¹ * Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) * L / (m : ℝ)) ≤ ε / 10 := by
  intro A C L X m M
  have hA_pos : 0 < A := by positivity
  have hC_ge8 : 8 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  have hC_ge_lin : 4 * (A * (16 + p / 2)) ≤ C := by
    have h1 : 4 * (A * (16 + p / 2)) ≤ 4 * max 1 (A * (16 + p / 2)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC_ge_sq : 1024 * A ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr (by omega)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hlt : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [hsq]; linarith [Real.exp_one_lt_d9]
      exact (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp hlt
    calc
      (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
  have hL_ge : 1 / 2 ≤ L := hlog2.trans (Real.log_le_log zero_lt_two (le_max_left 2 _))
  have hL_pos : 0 < L := by linarith
  have hε7 : ε ^ (-7 : ℤ) = (ε ^ 7)⁻¹ := by simp [zpow_neg]
  have hε7_ge1 : 1 ≤ ε ^ (-7 : ℤ) := by
    rw [hε7]
    exact (one_le_inv₀ (pow_pos hε0 7)).mpr (pow_le_one₀ hε0.le hε1.le)
  have hup_ge1 : 1 ≤ (u : ℝ) ^ (p / 2) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hu1) (by linarith)
  have hL2_ge : 1 / 4 ≤ L ^ 2 := by nlinarith only [hL_ge]
  have hX_ge2 : 2 ≤ X := by
    have h12 : 8 * 1 ≤ C * ε ^ (-7 : ℤ) := mul_le_mul hC_ge8 hε7_ge1 zero_le_one hC_pos.le
    have h123 : 8 * 1 * 1 ≤ C * ε ^ (-7 : ℤ) * (u : ℝ) ^ (p / 2) :=
      mul_le_mul h12 hup_ge1 zero_le_one (by positivity)
    have h1 := mul_le_mul h123 hL2_ge (by norm_num) (by positivity)
    dsimp [X]; linarith
  have hm_le : (m : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hm_ge2 : 2 ≤ m := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; exact hX_ge2)
  have hm_ge1 : 1 ≤ m := by omega
  have hm_ge_half : X / 2 ≤ (m : ℝ) := by
    have hlt : X < (m : ℝ) + 1 := Nat.lt_floor_add_one X
    linarith
  have hlog4m_le : Real.log (4 * (m : ℝ)) ≤ (8 * Real.sqrt C + 16 + p / 2) * ε⁻¹ * L := by
    have h4m_le : 4 * (m : ℝ) ≤ 4 * X := by linarith
    have hlog_x : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx ↦
      (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have hlog4C : Real.log (4 * C) ≤ 4 * Real.sqrt C := by
      have hsq : 4 * C = (2 * Real.sqrt C) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC_pos.le]; ring
      rw [hsq, Real.log_pow]
      have h1 := hlog_x (2 * Real.sqrt C) (by positivity)
      push_cast; linarith
    have hlog_eps : Real.log (ε ^ (-7 : ℤ)) ≤ 7 * ε⁻¹ := by
      rw [hε7, ← inv_pow, Real.log_pow]
      have h1 := hlog_x ε⁻¹ (inv_pos.mpr hε0)
      push_cast; linarith
    have hlog_u : Real.log ((u : ℝ) ^ (p / 2)) ≤ (p / 2) * L := by
      rw [Real.log_rpow hu_pos]
      have hu_le_max : (u : ℝ) ≤ max 2 (N : ℝ) :=
        (Nat.cast_le.mpr huN).trans (le_max_right 2 _)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hu_pos hu_le_max) (by linarith)
    have hlog_L2 : Real.log (L ^ 2) ≤ 2 * L := by
      rw [Real.log_pow]
      have h1 := hlog_x L hL_pos
      push_cast; linarith
    have hεinv_ge1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
    have h2L_ge1 : 1 ≤ 2 * L := by linarith
    have hlog_split : Real.log (4 * X) =
        Real.log (4 * C) + Real.log (ε ^ (-7 : ℤ)) + Real.log ((u : ℝ) ^ (p / 2)) +
          Real.log (L ^ 2) := by
      dsimp [X]
      rw [show 4 * (C * ε ^ (-7 : ℤ) * (u : ℝ) ^ (p / 2) * L ^ 2) =
        (((4 * C) * ε ^ (-7 : ℤ)) * (u : ℝ) ^ (p / 2)) * L ^ 2 by ring]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have h1 : Real.log (4 * (m : ℝ)) ≤ Real.log (4 * X) :=
      Real.log_le_log (by positivity) h4m_le
    have h2 : 4 * Real.sqrt C ≤ 8 * Real.sqrt C * ε⁻¹ * L := by
      have h12 : (1 : ℝ) ≤ 2 * L * ε⁻¹ := by
        have := mul_le_mul h2L_ge1 hεinv_ge1 zero_le_one (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_left h12
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg C))
      linarith
    have h3 : 7 * ε⁻¹ ≤ 14 * ε⁻¹ * L := by
      have hmul := mul_le_mul_of_nonneg_left h2L_ge1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (inv_pos.mpr hε0).le)
      linarith
    have h4 : (p / 2) * L ≤ (p / 2) * ε⁻¹ * L := by
      have hmul := mul_le_mul_of_nonneg_left hεinv_ge1
        (mul_nonneg (by linarith : (0 : ℝ) ≤ p / 2) hL_pos.le)
      linarith
    have h5 : 2 * L ≤ 2 * ε⁻¹ * L := by
      have hmul := mul_le_mul_of_nonneg_left hεinv_ge1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL_pos.le)
      linarith
    linarith only [h1, hlog_split, hlog4C, hlog_eps, hlog_u, hlog_L2, h2, h3, h4, h5]
  refine ⟨hm_ge1, hm_le, ?_⟩
  have hMp : M ^ p = R₁ ^ (-p) * (u : ℝ) ^ (p / 2) := by
    dsimp [M]
    rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.inv_rpow hR₁.le,
      ← Real.rpow_neg hR₁.le, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg u)]
    congr 2; ring
  have hC_sqrt_ge : 32 * A ≤ Real.sqrt C := by
    have : (32 * A) ^ 2 ≤ (Real.sqrt C) ^ 2 := by
      rw [Real.sq_sqrt hC_pos.le]; linarith
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp this
  have hterm_a : 8 * A / Real.sqrt C ≤ 1 / 4 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hC_pos)]; linarith
  have hterm_b : A * (16 + p / 2) / C ≤ 1 / 4 := by
    rw [div_le_iff₀ hC_pos]; linarith
  have hcoeff_le : C₂ ^ 2 * R₁ ^ (-p) * (8 * Real.sqrt C + 16 + p / 2) / (C / 2) ≤ 1 / 100 := by
    have hrew : C₂ ^ 2 * R₁ ^ (-p) * (8 * Real.sqrt C + 16 + p / 2) / (C / 2) =
        (1 / 200) * (8 * A / Real.sqrt C + A * (16 + p / 2) / C) := by
      have hsqC : (Real.sqrt C) ^ 2 = C := Real.sq_sqrt hC_pos.le
      have hrt_ne : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC_pos).ne'
      dsimp [A]
      field_simp [hC_pos.ne', hrt_ne]
      nlinarith only [hsqC]
    rw [hrew]; linarith only [hterm_a, hterm_b]
  have hε4_le : ε ^ 4 ≤ ε ^ 2 := by
    have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1.le
    have := mul_le_mul_of_nonneg_left hε2 (sq_nonneg ε)
    linarith
  have hβ_sq :
      (C₂ * ε⁻¹ * Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) * L / (m : ℝ))) ^ 2 ≤
        (ε / 10) ^ 2 := by
    have hlog4m_nn : 0 ≤ Real.log (4 * (m : ℝ)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_ge1; linarith)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hMp]
    calc
      C₂ ^ 2 * (ε⁻¹) ^ 2 * (R₁ ^ (-p) * (u : ℝ) ^ (p / 2) * Real.log (4 * (m : ℝ)) * L / (m : ℝ))
        ≤ C₂ ^ 2 * (ε⁻¹) ^ 2 *
            (R₁ ^ (-p) * (u : ℝ) ^ (p / 2) *
              ((8 * Real.sqrt C + 16 + p / 2) * ε⁻¹ * L) * L / (X / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine div_le_div₀ (by positivity) ?_ (by positivity) hm_ge_half
          have hfac := mul_le_mul_of_nonneg_left hlog4m_le
            (by positivity : 0 ≤ R₁ ^ (-p) * (u : ℝ) ^ (p / 2))
          exact mul_le_mul_of_nonneg_right hfac hL_pos.le
      _ = (C₂ ^ 2 * R₁ ^ (-p) * (8 * Real.sqrt C + 16 + p / 2) / (C / 2)) * ε ^ 4 := by
          dsimp [X]; rw [hε7]
          field_simp [hC_pos.ne', hε0.ne', (Real.rpow_pos_of_pos hu_pos _).ne', hL_pos.ne']
      _ ≤ (1 / 100) * ε ^ 2 :=
          mul_le_mul hcoeff_le hε4_le (by positivity) (by norm_num)
      _ = (ε / 10) ^ 2 := by ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hβ_sq

/-- **Dai–Temlyakov $\varepsilon$-precision $L_p$-universal discretization for Riesz systems**:
for every $2 < p < \infty$ and $0 < R_1 \le R_2$, there exists $C > 0$ depending only on
$(p, R_1, R_2)$ such that every finite measurable uniformly bounded Riesz system on a probability
space admits an $\varepsilon$-precision sparse $L_p$-universal discretization tuple of size at most
$C \varepsilon^{-7} u^{p/2} (\log \max(2, |I|))^2$.

Published source: F. Dai and V. N. Temlyakov, *Universal sampling discretization*,
Constr. Approx. **58** (2023), 589–605, Theorem 4.1 (DOI: `10.1007/s00365-023-09644-2`). -/
theorem dai_temlyakov_riesz_eps_lp_discretization.{w₁, w₂} {p R₁ R₂ : ℝ}
    (hp : 2 < p) (hR₁ : 0 < R₁) (_hR₁₂ : R₁ ≤ R₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        (∀ i, Measurable (D i)) →
        IsUniformlyBoundedSystem D →
        IsRieszSystem μ D R₁ R₂ →
        ∀ {ε : ℝ} {u : ℕ}, 0 < ε → ε < 1 → 1 ≤ u → u ≤ Fintype.card I →
          ∃ m : ℕ,
            (m : ℝ) ≤ C * ε ^ (-7 : ℤ) * (u : ℝ) ^ (p / 2) *
              (Real.log (max 2 (Fintype.card I))) ^ 2 ∧
            ∃ ξ : Fin m → Ω, IsSparseEpsLpUniversalDiscretization μ p ε D u ξ := by
  let γ : ℝ := (p - 2) / 4
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have h2γ_lt : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-γ) := sub_pos.mpr h2γ_lt
  let C₁ : ℝ := 10 * p * (4 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-γ)) + 4
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ 10 * p * (4 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-γ)) := by positivity
    dsimp [C₁]; linarith
  let C₂ : ℝ := Real.sqrt 5120 * C₁ / (1 - (2 : ℝ) ^ (-γ))
  have hC₂_pos : 0 < C₂ := by positivity
  obtain ⟨C, hC_pos, hC_spec⟩ :
      ∃ C : ℝ, 0 < C ∧
        ∀ {ε : ℝ} {u N : ℕ}, 0 < ε → ε < 1 → 1 ≤ u → u ≤ N →
          ∃ m : ℕ, 1 ≤ m ∧
            (m : ℝ) ≤ C * ε ^ (-7 : ℤ) * (u : ℝ) ^ (p / 2) * (Real.log (max 2 (N : ℝ))) ^ 2 ∧
            C₂ * ε⁻¹ * Real.sqrt ((R₁⁻¹ * Real.sqrt (u : ℝ)) ^ p *
              Real.log (4 * (m : ℝ)) * Real.log (max 2 (N : ℝ)) / (m : ℝ)) ≤ ε / 10 := by
    let A : ℝ := (20 * C₂) ^ 2 * R₁ ^ (-p)
    let C : ℝ := max 8 (max (4 * max 1 (A * (16 + p / 2))) (1024 * A ^ 2))
    refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_left _ _), ?_⟩
    intro ε u N hε0 hε1 hu1 huN
    exact ⟨_, riesz_beta_le_eps_div_ten (N := N) hp hR₁ hC₂_pos hε0 hε1 hu1 huN⟩
  refine ⟨C, hC_pos, ?_⟩
  intro Ω _ μ _ I _ D hD_meas hD_ub hR ε u hε0 hε1 hu1 huN
  have hN : 1 ≤ Fintype.card I := le_trans hu1 huN
  have hp0 : 0 < p := by linarith
  set L : ℝ := Real.log (max 2 (Fintype.card I : ℝ))
  set M : ℝ := R₁⁻¹ * Real.sqrt (u : ℝ)
  have hM_pos : 0 < M := by positivity
  rcases hC_spec hε0 hε1 hu1 huN with ⟨m, hm_ge1, hm_le, hβ_le⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine ⟨m, hm_le, ?_⟩
  set β : ℝ := C₂ * ε⁻¹ * Real.sqrt (M ^ p * Real.log (4 * (m : ℝ)) * L / (m : ℝ))
  -- Instantiate countable dense rational sphere
  rcases riesz_countable_sphere (ε := ε) μ hp hε0 hε1 hD_meas hD_ub hR hu1 huN with
    ⟨a, hIdx_cnt, hIdx_ne, ha_l1, hg_meas, hg_int1, hdens⟩
  let g : RatIdx I u → Ω → ℝ := fun idx x ↦ ‖∑ i : I, a idx i * D i x‖ ^ p
  have hg_nn : ∀ idx x, 0 ≤ g idx x := fun idx x ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hg_bd : ∀ idx x, g idx x ≤ M ^ p := fun idx x ↦ by
    have hnorm : ‖∑ i : I, a idx i * D i x‖ ≤ M := by
      calc
        ‖∑ i : I, a idx i * D i x‖ ≤ ∑ i : I, ‖a idx i * D i x‖ := norm_sum_le _ _
        _ = ∑ i : I, ‖a idx i‖ * ‖D i x‖ := by simp only [norm_mul]
        _ ≤ ∑ i : I, ‖a idx i‖ * 1 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hD_ub i x) (norm_nonneg _)
        _ = ∑ i : I, ‖a idx i‖ := by simp only [mul_one]
        _ ≤ M := ha_l1 idx
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le
  let μm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ μ
  let Z : (Fin m → Ω) → ℝ := fun ξ ↦
    ⨆ idx : RatIdx I u, |(m : ℝ)⁻¹ * (∑ j : Fin m, g idx (ξ j)) - ∫ x, g idx x ∂μ|
  let W : (Fin m → Ω) → ℝ := fun ξ ↦
    ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
      ⨆ idx : RatIdx I u, |(m : ℝ)⁻¹ * ∑ j : Fin m, (if σ j then (1 : ℝ) else -1) * g idx (ξ j)|
  let Rp : (Fin m → Ω) → ℝ := fun ξ ↦
    ⨆ idx : RatIdx I u, (m : ℝ)⁻¹ * ∑ j : Fin m, g idx (ξ j)
  rcases symmetrization_iSup_le μ hm_ge1 g (by positivity : 0 ≤ M ^ p) hg_meas hg_nn hg_bd with
    ⟨hZ_int, hW_int, hsymm⟩
  have hRp_meas : Measurable Rp := Measurable.iSup fun idx ↦
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (hg_meas idx).comp (measurable_pi_apply j)).const_mul _
  have hRp_bdd_pt : ∀ (ξ : Fin m → Ω), BddAbove (Set.range fun idx : RatIdx I u ↦
      (m : ℝ)⁻¹ * ∑ j : Fin m, g idx (ξ j)) := fun ξ ↦ by
    refine ⟨M ^ p, ?_⟩
    rintro _ ⟨idx, rfl⟩; dsimp only
    calc
      (m : ℝ)⁻¹ * ∑ j : Fin m, g idx (ξ j) ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, M ^ p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hg_bd idx (ξ j)) (by positivity)
      _ = M ^ p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  have hRp_nn : ∀ ξ, 0 ≤ Rp ξ := fun ξ ↦ by
    let idx₀ : RatIdx I u := Classical.arbitrary (RatIdx I u)
    exact le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hg_nn idx₀ (ξ j)))
      (le_ciSup (hRp_bdd_pt ξ) idx₀)
  have hRp_int : Integrable Rp μm :=
    Integrable.of_bound hRp_meas.aestronglyMeasurable (M ^ p)
      (Filter.Eventually.of_forall fun (ξ : Fin m → Ω) ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hRp_nn ξ)]
        refine ciSup_le fun idx ↦ ?_
        calc
          (m : ℝ)⁻¹ * ∑ j : Fin m, g idx (ξ j) ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, M ^ p :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ ↦ hg_bd idx (ξ j)) (by positivity)
          _ = M ^ p := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul])
  have hZ_bdd_pt : ∀ (ξ : Fin m → Ω), BddAbove (Set.range fun idx : RatIdx I u ↦
      |(m : ℝ)⁻¹ * (∑ j : Fin m, g idx (ξ j)) - ∫ x, g idx x ∂μ|) := fun ξ ↦ by
    refine ⟨M ^ p + 1, ?_⟩
    rintro _ ⟨idx, rfl⟩; dsimp only
    rw [hg_int1 idx, abs_le]
    have h1 : 0 ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, g idx (ξ j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hg_nn idx (ξ j))
    have h2 : (m : ℝ)⁻¹ * ∑ j : Fin m, g idx (ξ j) ≤ M ^ p := by
      calc
        (m : ℝ)⁻¹ * ∑ j : Fin m, g idx (ξ j) ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, M ^ p :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hg_bd idx (ξ j)) (by positivity)
        _ = M ^ p := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    constructor <;> linarith only [h1, h2]
  have hRp_le_Z : ∀ ξ, Rp ξ ≤ 1 + Z ξ := fun ξ ↦ by
    refine ciSup_le fun idx ↦ ?_
    have hle : |(m : ℝ)⁻¹ * (∑ j : Fin m, g idx (ξ j)) - 1| ≤ Z ξ := by
      rw [← hg_int1 idx]
      exact le_ciSup (hZ_bdd_pt ξ) idx
    linarith only [(abs_le.mp hle).2]
  have hW_pt : ∀ ξ, W ξ ≤ ε / 10 + (ε / 10) * Rp ξ + (ε / 10) * Real.sqrt (Rp ξ) := fun ξ ↦ by
    have hrad := rademacher_iSup_trunc_bound hm_ge1 hN hp hM_pos hε0 hε1
      (fun i j ↦ D i (ξ j)) (fun i j ↦ hD_ub i (ξ j)) a ha_l1
    have hterm : β * Real.sqrt (Rp ξ) ≤ (ε / 10) * Real.sqrt (Rp ξ) :=
      mul_le_mul_of_nonneg_right hβ_le (Real.sqrt_nonneg _)
    dsimp [W, Rp, g] at *
    dsimp [β, L, M, C₂, C₁, γ] at hterm
    linarith only [hrad, hterm]
  have hsqrt_Rp_int : Integrable (fun ξ ↦ Real.sqrt (Rp ξ)) μm := by
    refine Integrable.mono' (hRp_int.add (integrable_const (1 : ℝ)))
      (Real.continuous_sqrt.comp_aestronglyMeasurable hRp_meas.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : 0 ≤ (Real.sqrt (Rp ξ) - 1) ^ 2 := sq_nonneg _
    have hsq' : (Real.sqrt (Rp ξ)) ^ 2 = Rp ξ := Real.sq_sqrt (hRp_nn ξ)
    simp only [Pi.add_apply]; nlinarith only [hsq, hsq']
  have hEW_le : ∫ ξ, W ξ ∂μm ≤
      ε / 10 + (ε / 10) * (∫ ξ, Rp ξ ∂μm) + (ε / 10) * Real.sqrt (∫ ξ, Rp ξ ∂μm) := by
    have hrhs_int :
        Integrable (fun ξ ↦ ε / 10 + (ε / 10) * Rp ξ + (ε / 10) * Real.sqrt (Rp ξ)) μm :=
      ((integrable_const _).add (hRp_int.const_mul _)).add (hsqrt_Rp_int.const_mul _)
    have hint_le := integral_mono hW_int hrhs_int hW_pt
    have hlin : ∫ ξ, (ε / 10 + (ε / 10) * Rp ξ + (ε / 10) * Real.sqrt (Rp ξ)) ∂μm =
        ε / 10 + (ε / 10) * (∫ ξ, Rp ξ ∂μm) + (ε / 10) * (∫ ξ, Real.sqrt (Rp ξ) ∂μm) := by
      have h1 : Integrable (fun ξ ↦ ε / 10 + (ε / 10) * Rp ξ) μm :=
        (integrable_const _).add (hRp_int.const_mul _)
      rw [integral_add h1 (hsqrt_Rp_int.const_mul _),
        integral_add (integrable_const _) (hRp_int.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    rw [hlin] at hint_le
    have hjensen := integral_sqrt_le_sqrt_integral μm hRp_int hRp_nn
    have hmul := mul_le_mul_of_nonneg_left hjensen (by positivity : 0 ≤ ε / 10)
    linarith only [hint_le, hmul]
  have hER_le : ∫ ξ, Rp ξ ∂μm ≤ 1 + ∫ ξ, Z ξ ∂μm := by
    have h1 := integral_mono hRp_int ((integrable_const (1 : ℝ)).add hZ_int) hRp_le_Z
    simp only [Pi.add_apply] at h1
    rw [integral_add (integrable_const (1 : ℝ)) hZ_int, integral_const, probReal_univ, one_smul]
      at h1
    exact h1
  have hEZ_nn : 0 ≤ ∫ ξ, Z ξ ∂μm := integral_nonneg fun ξ ↦ by
    let idx₀ : RatIdx I u := Classical.arbitrary (RatIdx I u)
    exact le_trans (abs_nonneg _) (le_ciSup (hZ_bdd_pt ξ) idx₀)
  have hER_nn : 0 ≤ ∫ ξ, Rp ξ ∂μm := integral_nonneg hRp_nn
  have hsqrt_lin : Real.sqrt (∫ ξ, Rp ξ ∂μm) ≤ (1 + ∫ ξ, Rp ξ ∂μm) / 2 := by
    have hsq : 0 ≤ (Real.sqrt (∫ ξ, Rp ξ ∂μm) - 1) ^ 2 := sq_nonneg _
    have hsq' : (Real.sqrt (∫ ξ, Rp ξ ∂μm)) ^ 2 = ∫ ξ, Rp ξ ∂μm := Real.sq_sqrt hER_nn
    nlinarith only [hsq, hsq']
  have hEZ_lt : ∫ ξ, Z ξ ∂μm < ε := by
    have h1 : ∫ ξ, Z ξ ∂μm ≤ (ε / 5) * (1 + (∫ ξ, Rp ξ ∂μm) + Real.sqrt (∫ ξ, Rp ξ ∂μm)) := by
      linarith only [hsymm, hEW_le]
    have h2 : 1 + (∫ ξ, Rp ξ ∂μm) + Real.sqrt (∫ ξ, Rp ξ ∂μm) ≤ 3 + (3 / 2) * ∫ ξ, Z ξ ∂μm := by
      linarith only [hER_le, hsqrt_lin]
    have h3 : ∫ ξ, Z ξ ∂μm ≤ (ε / 5) * (3 + (3 / 2) * ∫ ξ, Z ξ ∂μm) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h4 : (3 / 10) * ε * ∫ ξ, Z ξ ∂μm ≤ (3 / 10) * ∫ ξ, Z ξ ∂μm := by
      have hmul := mul_le_mul_of_nonneg_right hε1.le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) hEZ_nn)
      linarith only [hmul]
    linarith only [h3, h4, hε0]
  have hex : ∃ ξ : Fin m → Ω, Z ξ < ε := by
    by_contra hall
    push Not at hall
    have hle : ε ≤ ∫ ξ, Z ξ ∂μm := by
      have h := integral_mono (integrable_const ε) hZ_int hall
      simpa using h
    linarith only [hle, hEZ_lt]
  rcases hex with ⟨ξ, hξ⟩
  refine ⟨ξ, hdens hm_ge1 ξ fun idx ↦ ?_⟩
  have hle : |(m : ℝ)⁻¹ * (∑ j : Fin m, g idx (ξ j)) - 1| ≤ Z ξ := by
    rw [← hg_int1 idx]
    exact le_ciSup (hZ_bdd_pt ξ) idx
  exact hle.trans hξ.le

end PaperLib.UniversalDiscretization
