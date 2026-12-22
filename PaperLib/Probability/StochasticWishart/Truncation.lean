module

public import PaperLib.Probability.StochasticWishart.TruncationEntry
public import PaperLib.Probability.StochasticWishart.TruncationExpectation
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.StochasticWishart.WalkAction
import PaperLib.Probability.StochasticWishart.WalkMomentBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Trace-Power Stability under Truncation and Recentering for Stochastic Wishart Matrices

This module proves the variance stability of real-part Wishart trace statistics under entrywise
recentering and combines it with entrywise agreement (`TruncationEntry`) and expectation
stability (`TruncationExpectation`) to obtain the in-probability equivalence of untruncated
centered trace statistics and recentered truncated centered trace statistics. Both
`TruncationEntry` and `TruncationExpectation` are publicly re-exported.

## Main declarations

- `ProbabilityTheory.tendsto_abs_integral_wishartTraceStat_truncArray_sub_recentered`:
  expectation difference `|𝔼[Re Tr((W^{tr})^p)] - 𝔼[Re Tr((\widetilde{W})^p)]| → 0`.
- `ProbabilityTheory.tendsto_variance_wishartTraceStat_truncArray_sub_recentered`,
  `ProbabilityTheory.tendsto_prob_abs_centeredWishartTraceStat_trunc_sub_recentered`:
  variance and in-probability stability
  `Var(Re Tr((W^{tr})^p) - Re Tr((\widetilde{W})^p)) → 0`.
- `ProbabilityTheory.tendsto_prob_abs_centeredWishartTraceStat_sub_recentered`,
  `ProbabilityTheory.tendsto_prob_abs_centeredWishartTraceStat_sub_recentered_of_le_two`,
  `ProbabilityTheory.tendsto_measure_abs_centeredWishartTraceStat_sub_recentered`:
  in-probability equivalence of centered untruncated and recentered truncated trace statistics.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

section RecenteringMomentBounds

private noncomputable def walkShiftedTerm {m n p : ℕ} {Ω 𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace Ω] (Z : ℕ → ℕ → Ω → 𝔽) (P : Measure Ω) (L τ : ℝ)
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) (w : BipartiteClosedWalk (Fin m) (Fin n) p)
    (S : Finset (Fin (2 * p))) (ω : Ω) : ℝ :=
  dysonRe (List.ofFn fun k : Fin (2 * p) ↦
    walkStep (decide (k.val % 2 = 0))
      (if k ∈ S then truncShift Z P L τ (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2)
       else recenteredTruncArray Z P L τ (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod

private lemma abs_integral_walkTuple_shifted_le
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ_ind : IsIndependentDysonArray Z P)
    (hZ : HasDysonEntryMoments Z P ε M) {L : ℝ} (hL : 1 ≤ L) {m n : ℕ}
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) {p q : ℕ} (hp : 0 < p)
    (S₀ : Fin q → Finset (Fin (2 * p))) (hS₀ : ∀ i, (S₀ i).Nonempty)
    (w : Fin q → BipartiteClosedWalk (Fin m) (Fin n) p) :
    let τ := truncTau ε
    let K := ∑ i : Fin q, (S₀ i).card
    let C₀ : ℝ := (max M 1) ^ (2 * q * p) * (1 + 8 * (2 + M)) ^ (2 * q * p) * 2 ^ (4 * q * p)
    let v := (Finset.univ.biUnion fun i ↦ (w i).vertexFinset).card
    (L⁻¹ ^ p) ^ q * |∫ ω, ∏ i : Fin q, walkShiftedTerm Z P L τ ρ γ (w i) (S₀ i) ω ∂P| ≤
      if 2 * v ≤ 2 * q * p + K then C₀ * L ^ ((q : ℝ) * (1 / 2 - (3 + ε) * τ) - (v : ℝ))
      else 0 := by
  classical
  intro τ K C₀ v
  have hτ_pos : 0 < τ := truncTau_pos hZ.1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hK_lo : q ≤ K := by
    calc
      q = ∑ _i : Fin q, 1 := by simp
      _ ≤ ∑ i : Fin q, (S₀ i).card := Finset.sum_le_sum fun i _ ↦ (hS₀ i).card_pos
  have hK_hi : K ≤ 2 * q * p := by
    calc
      K ≤ ∑ _i : Fin q, (2 * p) := Finset.sum_le_sum fun i _ ↦
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * p))
      _ = 2 * q * p := by simp [Finset.sum_const]; ring
  have hC₀_nn : 0 ≤ C₀ := by
    have hM1 : 0 ≤ 1 + 8 * (2 + M) := by linarith [hZ.2.1]
    positivity
  let Z_til := recenteredTruncArray Z P L τ
  let μ := truncShift Z P L τ
  let s : Fin (2 * p) → Bool := fun k ↦ decide (k.val % 2 = 0)
  let U : Fin q → Finset (Fin (2 * p)) := fun i ↦ (S₀ i)ᶜ
  let E_U := Finset.univ.biUnion fun i ↦ (U i).image (w i).edgeAt
  let m_U : Fin m × Fin n → ℕ := fun ed ↦
    ((Finset.univ.sigma U).filter fun x ↦ (w x.1).edgeAt x.2 = ed).card
  let e : Fin q → Fin (2 * p) → ℕ × ℕ := fun i k ↦
    (ρ ((w i).edgeAt k).1, γ ((w i).edgeAt k).2)
  have hZ_til_ind := hZ_ind.recenteredTruncArray L τ
  have hZ_til_bd := hZ.isBoundedDysonArray_recenteredTruncArray hL hτ_pos.le
  have hT_eq : ∀ ω, (∏ i : Fin q, walkShiftedTerm Z P L τ ρ γ (w i) (S₀ i) ω) =
      ∏ i : Fin q, dysonRe (List.ofFn fun k : Fin (2 * p) ↦
        walkStep (s k) (if k ∈ U i then Z_til (e i k).1 (e i k).2 ω
          else μ (e i k).1 (e i k).2)).prod := fun ω ↦ by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [walkShiftedTerm]; congr 2; apply List.ofFn_inj.mpr; ext k
    by_cases hk : k ∈ S₀ i
    · have hnk : k ∉ U i := by simp [U, hk]
      simp [hk, hnk, e, s, Z_til, μ]
    · have huk : k ∈ U i := by simp [U, hk]
      simp [hk, huk, e, s, Z_til, μ]
  simp_rw [hT_eq]
  by_cases hmult : ∀ ed ∈ E_U, 2 ≤ m_U ed
  · have hE_euler := walk_family_euler_shifted_bound hp w S₀ hS₀
      (fun ed hed ↦ hmult ed hed)
    dsimp only at hE_euler
    have hV_le : 2 * v ≤ 2 * q * p + K := by
      simpa [v, Fintype.card_fin, mul_assoc] using hE_euler.1
    have hEx_le : ∑ ed ∈ E_U, (m_U ed - 4) + 2 * v ≤ 2 * q * p + K := by
      simpa [v, Fintype.card_fin, mul_assoc] using hE_euler.2
    have hZ_til_pow :
        ∀ ab : ℕ × ℕ, Integrable (fun ω ↦ ‖Z_til ab.1 ab.2 ω‖ ^ (q * (2 * p))) P :=
      fun ab ↦ (Integrable.of_bound
        ((continuous_norm.pow _).measurable.comp
          (hZ_til_ind.2.1 ab.1 ab.2)).aestronglyMeasurable
        ((2 * L ^ τ) ^ (q * (2 * p))) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hZ.norm_recenteredTruncArray_le hL hτ_pos.le _ _ ω) _))
    have habs := abs_integral_prod_dysonRe_le (X := fun ab ω ↦ Z_til ab.1 ab.2 ω)
      hZ_til_ind hZ_til_pow (fun _ k ↦ s k) e U (fun i k ↦ μ (e i k).1 (e i k).2)
    let idxSet := Finset.univ.sigma U
    let E_all := idxSet.image fun x ↦ e x.1 x.2
    let mult : ℕ × ℕ → ℕ := fun ab ↦ (idxSet.filter fun x ↦ e x.1 x.2 = ab).card
    have hshift_prod : (∏ i : Fin q, ∏ k ∈ (U i)ᶜ, ‖μ (e i k).1 (e i k).2‖) ≤
        (max M 1) ^ (2 * q * p) * L ^ (-((K : ℝ) * (τ * (3 + ε)))) := by
      have hcomp : ∀ i : Fin q, (U i)ᶜ = S₀ i := fun i ↦ compl_compl (S₀ i)
      have h1 : (∏ i : Fin q, ∏ k ∈ (U i)ᶜ, ‖μ (e i k).1 (e i k).2‖) ≤
          ∏ i : Fin q, ∏ _k ∈ S₀ i, (max M 1 * L ^ (-(τ * (3 + ε)))) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          fun i _ ↦ ?_
        rw [hcomp i]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
        exact (hZ.norm_truncShift_le hL_pos τ _ _).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL_pos.le _))
      calc
        (∏ i : Fin q, ∏ k ∈ (U i)ᶜ, ‖μ (e i k).1 (e i k).2‖)
            ≤ (max M 1 * L ^ (-(τ * (3 + ε)))) ^ K := by
              refine h1.trans_eq ?_
              simp [Finset.prod_const, Finset.prod_pow_eq_pow_sum, K]
        _ = (max M 1) ^ K * L ^ (-((K : ℝ) * (τ * (3 + ε)))) := by
              rw [mul_pow, ← Real.rpow_natCast (L ^ (-(τ * (3 + ε)))),
                ← Real.rpow_mul hL_pos.le, neg_mul, mul_comm (K : ℝ)]
        _ ≤ (max M 1) ^ (2 * q * p) * L ^ (-((K : ℝ) * (τ * (3 + ε)))) := by
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_right _ _) hK_hi)
                (Real.rpow_nonneg hL_pos.le _)
    have hmom_prod : (∏ ab ∈ E_all, ∫ ω, ‖Z_til ab.1 ab.2 ω‖ ^ mult ab ∂P) ≤
        (1 + 8 * (2 + M)) ^ (2 * q * p) * 2 ^ (4 * q * p) *
          (L ^ τ) ^ (2 * q * p + K - 2 * v) := by
      have hE_card : E_all.card ≤ 2 * q * p := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_sigma]
        calc
          ∑ i : Fin q, (U i).card ≤ ∑ _i : Fin q, (2 * p) :=
              Finset.sum_le_sum fun i _ ↦
                (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * p))
          _ = 2 * q * p := by simp [Finset.sum_const]; ring
      have h1M : 1 ≤ 1 + 8 * (2 + M) := by linarith [hZ.2.1]
      have h_each : (∏ ab ∈ E_all, ∫ ω, ‖Z_til ab.1 ab.2 ω‖ ^ mult ab ∂P) ≤
          ∏ ab ∈ E_all, ((1 + 8 * (2 + M)) * (2 * L ^ τ) ^ (mult ab - 4)) :=
        Finset.prod_le_prod₀ (fun ab _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
          fun ab _ ↦ hZ.integral_norm_pow_recenteredTruncArray_le hL hτ_pos.le _ _ _
      have hsum_mult : ∑ ab ∈ E_all, (mult ab - 4) = ∑ ed ∈ E_U, (m_U ed - 4) := by
        have he_inj : Function.Injective (fun ed : Fin m × Fin n ↦ (ρ ed.1, γ ed.2)) :=
          fun a b hab ↦ Prod.ext (ρ.injective (congrArg Prod.fst hab))
            (γ.injective (congrArg Prod.snd hab))
        have hE_img : E_all = E_U.image (fun ed ↦ (ρ ed.1, γ ed.2)) := by
          ext ab
          simp only [E_all, E_U, idxSet, Finset.mem_image, Finset.mem_biUnion,
            Finset.mem_sigma, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, k⟩, hk, rfl⟩
            exact ⟨(w i).edgeAt k, ⟨i, k, hk, rfl⟩, rfl⟩
          · rintro ⟨ed, ⟨i, k, hk, rfl⟩, rfl⟩
            exact ⟨⟨i, k⟩, hk, rfl⟩
        rw [hE_img, Finset.sum_image (fun a _ b _ h ↦ he_inj h)]
        refine Finset.sum_congr rfl fun ed _ ↦ ?_
        congr 1
        refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
        · rintro ⟨i, k⟩ hx
          simp only [Finset.mem_filter, idxSet, Finset.mem_sigma, Finset.mem_univ,
            true_and] at hx ⊢
          exact ⟨hx.1, he_inj hx.2⟩
        · rintro ⟨i, k⟩ hx
          simp only [Finset.mem_filter, idxSet, Finset.mem_sigma, Finset.mem_univ,
            true_and] at hx ⊢
          exact ⟨⟨i, k⟩, ⟨hx.1, congrArg (fun ed ↦ (ρ ed.1, γ ed.2)) hx.2⟩, rfl⟩
      have hsum_le : ∑ ab ∈ E_all, (mult ab - 4) ≤ 2 * q * p + K - 2 * v := by
        rw [hsum_mult]; omega
      have hrhs_le : 2 * q * p + K - 2 * v ≤ 4 * q * p :=
        (Nat.sub_le _ _).trans ((Nat.add_le_add_left hK_hi _).trans_eq (by ring))
      have hLτ : 1 ≤ L ^ τ := Real.one_le_rpow hL hτ_pos.le
      calc
        (∏ ab ∈ E_all, ∫ ω, ‖Z_til ab.1 ab.2 ω‖ ^ mult ab ∂P)
            ≤ (∏ _ab ∈ E_all, (1 + 8 * (2 + M))) *
                (∏ ab ∈ E_all, (2 * L ^ τ) ^ (mult ab - 4)) := by
              rw [← Finset.prod_mul_distrib]; exact h_each
        _ = (1 + 8 * (2 + M)) ^ E_all.card * (2 * L ^ τ) ^ (∑ ab ∈ E_all, (mult ab - 4)) := by
              rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
        _ ≤ (1 + 8 * (2 + M)) ^ (2 * q * p) * (2 * L ^ τ) ^ (2 * q * p + K - 2 * v) := by
              exact mul_le_mul (pow_le_pow_right₀ h1M hE_card)
                (pow_le_pow_right₀ (by linarith) hsum_le) (pow_nonneg (by linarith) _)
                (pow_nonneg (by linarith) _)
        _ = (1 + 8 * (2 + M)) ^ (2 * q * p) *
              (2 ^ (2 * q * p + K - 2 * v) * (L ^ τ) ^ (2 * q * p + K - 2 * v)) := by
              rw [mul_pow]
        _ ≤ (1 + 8 * (2 + M)) ^ (2 * q * p) *
              (2 ^ (4 * q * p) * (L ^ τ) ^ (2 * q * p + K - 2 * v)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) hrhs_le) (pow_nonneg (by positivity) _))
                (pow_nonneg (by linarith) _)
        _ = (1 + 8 * (2 + M)) ^ (2 * q * p) * 2 ^ (4 * q * p) *
              (L ^ τ) ^ (2 * q * p + K - 2 * v) := by
              ring
    have hexp_le : (L⁻¹ ^ p) ^ q * L ^ (-((K : ℝ) * (τ * (3 + ε)))) *
        (L ^ τ) ^ (2 * q * p + K - 2 * v) ≤
        L ^ ((q : ℝ) * (1 / 2 - (3 + ε) * τ) - (v : ℝ)) := by
      have hL_inv : (L⁻¹ ^ p) ^ q = L ^ (-((q : ℝ) * (p : ℝ))) := by
        rw [← pow_mul, inv_pow, ← Real.rpow_natCast L (p * q), ← Real.rpow_neg hL_pos.le]
        congr 1; push_cast; ring
      have hL_τ : (L ^ τ) ^ (2 * q * p + K - 2 * v) =
          L ^ (τ * ((2 * q * p + K - 2 * v : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (L ^ τ), ← Real.rpow_mul hL_pos.le]
      rw [hL_inv, hL_τ, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
      refine Real.rpow_le_rpow_of_exponent_le hL ?_
      have hcast_sub : ((2 * q * p + K - 2 * v : ℕ) : ℝ) =
          2 * (q : ℝ) * (p : ℝ) + (K : ℝ) - 2 * (v : ℝ) := by
        rw [Nat.cast_sub hV_le]; push_cast; ring
      rw [hcast_sub]
      have hτ_half : τ < 1 / 2 := truncTau_lt_half hZ.1
      have h12 : 0 ≤ 1 - 2 * τ := by linarith
      have hK_real : (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_lo
      have hneg : 1 / 2 - (3 + ε) * τ < 0 := half_sub_three_add_mul_truncTau_neg hZ.1
      have hv_real : 2 * (v : ℝ) ≤ 2 * (q : ℝ) * (p : ℝ) + (K : ℝ) := by
        exact_mod_cast hV_le
      have hprod1 : 0 ≤ (1 - 2 * τ) * ((q : ℝ) * (p : ℝ) + (K : ℝ) / 2 - (v : ℝ)) :=
        mul_nonneg h12 (by linarith)
      have hprod2 : 0 ≤ ((K : ℝ) - (q : ℝ)) * ((3 + ε) * τ - 1 / 2) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    simp only [hV_le, ↓reduceIte]
    calc
      (L⁻¹ ^ p) ^ q * |∫ ω, ∏ i : Fin q, dysonRe (List.ofFn fun k ↦
          walkStep (s k) (if k ∈ U i then Z_til (e i k).1 (e i k).2 ω
            else μ (e i k).1 (e i k).2)).prod ∂P|
          ≤ (L⁻¹ ^ p) ^ q * ((∏ i : Fin q, ∏ k ∈ (U i)ᶜ, ‖μ (e i k).1 (e i k).2‖) *
              ∏ ab ∈ E_all, ∫ ω, ‖Z_til ab.1 ab.2 ω‖ ^ mult ab ∂P) :=
            mul_le_mul_of_nonneg_left habs
              (pow_nonneg (pow_nonneg (inv_nonneg.mpr hL_pos.le) _) _)
      _ ≤ (L⁻¹ ^ p) ^ q * (((max M 1) ^ (2 * q * p) * L ^ (-((K : ℝ) * (τ * (3 + ε))))) *
              ((1 + 8 * (2 + M)) ^ (2 * q * p) * 2 ^ (4 * q * p) *
                (L ^ τ) ^ (2 * q * p + K - 2 * v))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hshift_prod hmom_prod
              (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
                pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (pow_nonneg (by positivity) _) (Real.rpow_nonneg hL_pos.le _)))
              (pow_nonneg (pow_nonneg (inv_nonneg.mpr hL_pos.le) _) _)
      _ = C₀ * ((L⁻¹ ^ p) ^ q * L ^ (-((K : ℝ) * (τ * (3 + ε)))) *
              (L ^ τ) ^ (2 * q * p + K - 2 * v)) := by
            dsimp [C₀]; ring
      _ ≤ C₀ * L ^ ((q : ℝ) * (1 / 2 - (3 + ε) * τ) - (v : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le hC₀_nn
  · push Not at hmult
    rcases hmult with ⟨ed₀, hed₀, hlt2⟩
    rcases Finset.mem_biUnion.mp hed₀ with ⟨i₀, _, hed₀_im⟩
    rcases Finset.mem_image.mp hed₀_im with ⟨k₀, hk₀U, rfl⟩
    have hm_pos : 0 < m_U ((w i₀).edgeAt k₀) := Finset.card_pos.mpr
      ⟨⟨i₀, k₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hk₀U⟩, rfl⟩⟩
    have hm1 : m_U ((w i₀).edgeAt k₀) = 1 := by omega
    have huniq : ∃ i₁ : Fin q, ∃ k₁ ∈ U i₁,
        (∀ i k, k ∈ U i → e i k = e i₁ k₁ → i = i₁ ∧ k = k₁) ∧
        ∫ ω, Z_til (e i₁ k₁).1 (e i₁ k₁).2 ω ∂P = 0 := by
      refine ⟨i₀, k₀, hk₀U, fun i k hk he_eq ↦ ?_,
        integral_recenteredTruncArray_eq_zero hZ.2.2.1 L τ _ _⟩
      have hed_eq : (w i).edgeAt k = (w i₀).edgeAt k₀ := Prod.ext
        (ρ.injective (congrArg Prod.fst he_eq)) (γ.injective (congrArg Prod.snd he_eq))
      have hmem1 : (⟨i, k⟩ : Σ _ : Fin q, Fin (2 * p)) ∈
          (Finset.univ.sigma U).filter fun x ↦ (w x.1).edgeAt x.2 = (w i₀).edgeAt k₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hk⟩, hed_eq⟩
      have hmem0 : (⟨i₀, k₀⟩ : Σ _ : Fin q, Fin (2 * p)) ∈
          (Finset.univ.sigma U).filter fun x ↦ (w x.1).edgeAt x.2 = (w i₀).edgeAt k₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hk₀U⟩, rfl⟩
      rcases Finset.card_eq_one.mp hm1 with ⟨x, hx⟩
      rw [hx, Finset.mem_singleton] at hmem1 hmem0
      have hsig : (⟨i, k⟩ : Σ _ : Fin q, Fin (2 * p)) = ⟨i₀, k₀⟩ := hmem1.trans hmem0.symm
      exact ⟨congrArg Sigma.fst hsig, eq_of_heq (Sigma.ext_iff.mp hsig).2⟩
    have hZ_til_int : ∀ ab : ℕ × ℕ, Integrable (Z_til ab.1 ab.2) P := fun ab ↦
      Integrable.of_bound (aestronglyMeasurable_dyson (hZ_til_bd.2.1 ab.1 ab.2))
        (2 * L ^ τ) (Filter.Eventually.of_forall fun ω ↦ hZ_til_bd.2.2 ab.1 ab.2 ω)
    have hZ_til_pow :
        ∀ ab : ℕ × ℕ, Integrable (fun ω ↦ ‖Z_til ab.1 ab.2 ω‖ ^ (q * (2 * p))) P :=
      fun ab ↦ (Integrable.of_bound
        ((continuous_norm.pow _).measurable.comp
          (hZ_til_ind.2.1 ab.1 ab.2)).aestronglyMeasurable
        ((2 * L ^ τ) ^ (q * (2 * p))) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hZ.norm_recenteredTruncArray_le hL hτ_pos.le _ _ ω) _))
    rw [integral_prod_dysonRe_eq_zero_of_unique_edge (X := fun ab ω ↦ Z_til ab.1 ab.2 ω)
      hZ_til_ind hZ_til_int hZ_til_pow (fun _ k ↦ s k) e U (fun i k ↦ μ (e i k).1 (e i k).2)
      huniq, abs_zero, mul_zero]
    split_ifs
    · exact mul_nonneg hC₀_nn (Real.rpow_nonneg hL_pos.le _)
    · exact le_rfl

private lemma sum_rv_cv_shifted_bound_le {q p m n K : ℕ} {L C C₀ α : ℝ}
    (hL : 1 ≤ L) (hm : (m : ℝ) ≤ C * L) (hn : (n : ℝ) ≤ C * L) (hC₀ : 0 ≤ C₀) :
    ∑ rv : Fin (q * p + 1), ∑ cv : Fin (q * p + 1),
      ((q * p : ℝ) ^ (2 * q * p) * (m : ℝ) ^ rv.val * (n : ℝ) ^ cv.val) *
        (if 2 * (rv.val + cv.val) ≤ 2 * q * p + K then
          C₀ * L ^ (α - ((rv.val + cv.val : ℕ) : ℝ)) else 0) ≤
      ((q * p + 1 : ℝ) ^ 2 * ((q * p : ℝ) ^ (2 * q * p) * (max C 1) ^ (2 * q * p) * C₀)) *
        L ^ α := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  calc
    ∑ rv : Fin (q * p + 1), ∑ cv : Fin (q * p + 1),
        ((q * p : ℝ) ^ (2 * q * p) * (m : ℝ) ^ rv.val * (n : ℝ) ^ cv.val) *
          (if 2 * (rv.val + cv.val) ≤ 2 * q * p + K then
            C₀ * L ^ (α - ((rv.val + cv.val : ℕ) : ℝ)) else 0)
        ≤ ∑ _rv : Fin (q * p + 1), ∑ _cv : Fin (q * p + 1),
            ((q * p : ℝ) ^ (2 * q * p) * (max C 1) ^ (2 * q * p) * C₀ * L ^ α) := by
          refine Finset.sum_le_sum fun rv _ ↦ Finset.sum_le_sum fun cv _ ↦ ?_
          split_ifs
          · have hm_le : (m : ℝ) ^ rv.val ≤ (max C 1) ^ (q * p) * L ^ rv.val := by
              have h1 : (m : ℝ) ≤ max C 1 * L :=
                hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL_pos.le)
              calc
                (m : ℝ) ^ rv.val ≤ (max C 1 * L) ^ rv.val :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
                _ = (max C 1) ^ rv.val * L ^ rv.val := mul_pow _ _ _
                _ ≤ (max C 1) ^ (q * p) * L ^ rv.val := mul_le_mul_of_nonneg_right
                      (pow_le_pow_right₀ (le_max_right _ _) (Nat.lt_succ_iff.mp rv.isLt))
                      (pow_nonneg hL_pos.le _)
            have hn_le : (n : ℝ) ^ cv.val ≤ (max C 1) ^ (q * p) * L ^ cv.val := by
              have h1 : (n : ℝ) ≤ max C 1 * L :=
                hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL_pos.le)
              calc
                (n : ℝ) ^ cv.val ≤ (max C 1 * L) ^ cv.val :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
                _ = (max C 1) ^ cv.val * L ^ cv.val := mul_pow _ _ _
                _ ≤ (max C 1) ^ (q * p) * L ^ cv.val := mul_le_mul_of_nonneg_right
                      (pow_le_pow_right₀ (le_max_right _ _) (Nat.lt_succ_iff.mp cv.isLt))
                      (pow_nonneg hL_pos.le _)
            have hL_cancel :
                L ^ rv.val * L ^ cv.val * L ^ (α - ((rv.val + cv.val : ℕ) : ℝ)) = L ^ α := by
              rw [← pow_add, ← Real.rpow_natCast L (rv.val + cv.val), ← Real.rpow_add hL_pos]
              congr 1; ring
            have hmn : (q * p : ℝ) ^ (2 * q * p) * (m : ℝ) ^ rv.val * (n : ℝ) ^ cv.val ≤
                (q * p : ℝ) ^ (2 * q * p) * ((max C 1) ^ (q * p) * L ^ rv.val) *
                  ((max C 1) ^ (q * p) * L ^ cv.val) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by positivity)) hn_le
                (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
            calc
              ((q * p : ℝ) ^ (2 * q * p) * (m : ℝ) ^ rv.val * (n : ℝ) ^ cv.val) *
                  (C₀ * L ^ (α - ((rv.val + cv.val : ℕ) : ℝ)))
                  ≤ ((q * p : ℝ) ^ (2 * q * p) * ((max C 1) ^ (q * p) * L ^ rv.val) *
                      ((max C 1) ^ (q * p) * L ^ cv.val)) *
                      (C₀ * L ^ (α - ((rv.val + cv.val : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_right hmn (mul_nonneg hC₀ (Real.rpow_nonneg hL_pos.le _))
              _ = (q * p : ℝ) ^ (2 * q * p) * ((max C 1) ^ (q * p) * (max C 1) ^ (q * p)) * C₀ *
                    (L ^ rv.val * L ^ cv.val * L ^ (α - ((rv.val + cv.val : ℕ) : ℝ))) := by ring
              _ = (q * p : ℝ) ^ (2 * q * p) * (max C 1) ^ (2 * q * p) * C₀ * L ^ α := by
                    rw [← pow_add, show q * p + q * p = 2 * q * p by ring, hL_cancel]
          · rw [mul_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hC₀)
              (Real.rpow_nonneg hL_pos.le _)
    _ = ((q * p + 1 : ℝ) ^ 2 * ((q * p : ℝ) ^ (2 * q * p) * (max C 1) ^ (2 * q * p) * C₀)) *
          L ^ α := by
        simp [Finset.sum_const, Finset.card_univ, sq]; ring

private lemma prod_sum_walk_pair {q : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (F : α → β → ℝ) :
    (∑ a : α, ∑ b : β, F a b) ^ q =
      ∑ b : Fin q → β, ∑ a : Fin q → α, ∏ i : Fin q, F (a i) (b i) := by
  have hinner : (∑ a : α, ∑ b : β, F a b) = ∑ x : α × β, F x.1 x.2 :=
    (Fintype.sum_prod_type (fun x : α × β ↦ F x.1 x.2)).symm
  have hprod_sum : (∏ _i : Fin q, ∑ x : α × β, F x.1 x.2) =
      ∑ f : Fin q → α × β, ∏ i : Fin q, F (f i).1 (f i).2 :=
    Fintype.prod_sum fun (_ : Fin q) (x : α × β) ↦ F x.1 x.2
  rw [hinner, ← Fin.prod_const q, hprod_sum,
    ← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ ↦ α) (fun _ ↦ β)).symm,
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private lemma abs_integral_pow_wishartTraceStat_truncArray_sub_recentered_le
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ_ind : IsIndependentDysonArray Z P)
    (hZ : HasDysonEntryMoments Z P ε M) {L : ℝ} (hL : 1 ≤ L) {m n : ℕ} {C : ℝ}
    (hm : (m : ℝ) ≤ C * L) (hn : (n : ℝ) ≤ C * L)
    (ρ : Fin m ↪ ℕ) (γ : Fin n ↪ ℕ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    |∫ ω, (wishartTraceStat L (submatrixArray (truncArray Z L (truncTau ε)) ρ γ ω) p -
        wishartTraceStat L
          (submatrixArray (recenteredTruncArray Z P L (truncTau ε)) ρ γ ω) p) ^ q ∂P| ≤
      ((2 ^ (2 * p) : ℝ) ^ q * ((q * p + 1 : ℝ) ^ 2 *
        ((q * p : ℝ) ^ (2 * q * p) * (max C 1) ^ (2 * q * p) *
          (max M 1) ^ (2 * q * p) * (1 + 8 * (2 + M)) ^ (2 * q * p) * 2 ^ (4 * q * p)))) *
        L ^ ((q : ℝ) * (1 / 2 - (3 + ε) * truncTau ε)) := by
  classical
  let τ := truncTau ε
  have hτ_pos : 0 < τ := truncTau_pos hZ.1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let Z_tr := truncArray Z L τ
  let Z_til := recenteredTruncArray Z P L τ
  let μ := truncShift Z P L τ
  let Walk := BipartiteClosedWalk (Fin m) (Fin n) p
  let NonemptyS := {S : Finset (Fin (2 * p)) // S.Nonempty}
  let s : Fin (2 * p) → Bool := fun k ↦ decide (k.val % 2 = 0)
  have hZ_til_ind := hZ_ind.recenteredTruncArray L τ
  have hT_meas : ∀ w S, Measurable (walkShiftedTerm Z P L τ ρ γ w S) := fun w S ↦
    continuous_dysonRe.measurable.comp (measurable_list_ofFn_prod_dyson fun k ↦
      measurable_walkStep (s k) (by
        by_cases hk : k ∈ S
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          exact hZ_til_ind.2.1 _ _))
  have hT_bd : ∀ w S ω, |walkShiftedTerm Z P L τ ρ γ w S ω| ≤ (2 * L ^ τ) ^ (2 * p) :=
    fun w S ω ↦ by
      refine (abs_dysonRe_list_prod_le _).trans ?_
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def, norm_walkStep]
      calc
        ∏ k : Fin (2 * p), ‖if k ∈ S then μ (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2)
            else Z_til (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω‖
            ≤ ∏ _k : Fin (2 * p), (2 * L ^ τ) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun k _ ↦ by
                split_ifs
                · exact (hZ.norm_truncShift_le_one L τ _ _).trans
                    (by linarith [Real.one_le_rpow hL hτ_pos.le])
                · exact hZ.norm_recenteredTruncArray_le hL hτ_pos.le _ _ ω
        _ = (2 * L ^ τ) ^ (2 * p) := by simp
  have hdiff_walk : ∀ w ω,
      dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          walkStep (s k) (Z_tr (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod -
        dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          walkStep (s k) (Z_til (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod =
        ∑ S : NonemptyS, walkShiftedTerm Z P L τ ρ γ w S.val ω := by
    intro w ω
    have hstep : (fun k : Fin (2 * p) ↦
        walkStep (s k) (Z_tr (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)) =
        fun k ↦ walkStep (s k) (Z_til (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω) +
          walkStep (s k) (μ (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2)) := by
      ext k
      dsimp only [Z_tr, Z_til, μ]
      rw [← walkStep_add, truncArray_eq_recenteredTruncArray_add]
    rw [hstep, ← map_sub dysonRe, list_ofFn_prod_add_sub, map_sum]
    have hite : ∀ S : Finset (Fin (2 * p)),
        dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          if k ∈ S then walkStep (s k) (μ (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2))
          else walkStep (s k) (Z_til (ρ (w.edgeAt k).1) (γ (w.edgeAt k).2) ω)).prod =
        walkShiftedTerm Z P L τ ρ γ w S ω := fun S ↦ by
      dsimp [walkShiftedTerm]
      congr 2
      apply List.ofFn_inj.mpr
      ext k
      exact (apply_ite (walkStep (s k)) _ _ _).symm
    rw [Finset.sum_congr rfl fun S _ ↦ hite S]
    exact Finset.sum_subtype ((Finset.univ : Finset (Finset (Fin (2 * p)))).erase ∅)
      (p := Finset.Nonempty)
      (fun S ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
        Finset.ne_empty_iff_nonempty])
      (fun S ↦ walkShiftedTerm Z P L τ ρ γ w S ω)
  have hexpand : ∀ ω,
      (wishartTraceStat L (submatrixArray Z_tr ρ γ ω) p -
        wishartTraceStat L (submatrixArray Z_til ρ γ ω) p) ^ q =
      (L⁻¹ ^ p) ^ q * ∑ S : Fin q → NonemptyS, ∑ w : Fin q → Walk,
        ∏ i : Fin q, walkShiftedTerm Z P L τ ρ γ (w i) (S i).val ω := by
    intro ω
    rw [wishartTraceStat_submatrixArray_eq_walk_sum Z_tr ρ γ L hp,
      wishartTraceStat_submatrixArray_eq_walk_sum Z_til ρ γ L hp,
      ← mul_sub, ← Finset.sum_sub_distrib, mul_pow]
    congr 1
    rw [Finset.sum_congr rfl fun w _ ↦ hdiff_walk w ω]
    exact prod_sum_walk_pair fun w (S : NonemptyS) ↦ walkShiftedTerm Z P L τ ρ γ w S.val ω
  have hint_prod : ∀ (S : Fin q → NonemptyS) (w : Fin q → Walk),
      Integrable (fun ω ↦ ∏ i : Fin q, walkShiftedTerm Z P L τ ρ γ (w i) (S i).val ω) P :=
    fun S w ↦ by
      refine Integrable.of_bound
        ((Finset.measurable_prod _ fun i _ ↦ hT_meas _ _).aestronglyMeasurable)
        (((2 * L ^ τ) ^ (2 * p)) ^ q) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, Finset.abs_prod]
      calc
        ∏ i : Fin q, |walkShiftedTerm Z P L τ ρ γ (w i) (S i).val ω|
            ≤ ∏ _i : Fin q, (2 * L ^ τ) ^ (2 * p) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hT_bd _ _ ω
        _ = ((2 * L ^ τ) ^ (2 * p)) ^ q := by simp
  have hint_S : ∀ S : Fin q → NonemptyS,
      Integrable (fun ω ↦ ∑ w : Fin q → Walk,
        ∏ i : Fin q, walkShiftedTerm Z P L τ ρ γ (w i) (S i).val ω) P :=
    fun S ↦ integrable_finsetSum _ fun w _ ↦ hint_prod S w
  have hmain_split : |∫ ω, (wishartTraceStat L (submatrixArray Z_tr ρ γ ω) p -
        wishartTraceStat L (submatrixArray Z_til ρ γ ω) p) ^ q ∂P| ≤
      (L⁻¹ ^ p) ^ q * ∑ S : Fin q → NonemptyS, ∑ w : Fin q → Walk,
        |∫ ω, ∏ i : Fin q, walkShiftedTerm Z P L τ ρ γ (w i) (S i).val ω ∂P| := by
    simp_rw [hexpand]
    rw [integral_const_mul, abs_mul,
      abs_of_nonneg (pow_nonneg (pow_nonneg (inv_nonneg.mpr hL_pos.le) _) _),
      integral_finsetSum _ fun S _ ↦ hint_S S]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (pow_nonneg (inv_nonneg.mpr hL_pos.le) _) _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
    rw [integral_finsetSum _ fun w _ ↦ hint_prod S w]
    exact Finset.abs_sum_le_sum_abs _ _
  have hS_bound : ∀ S : Fin q → NonemptyS,
      (L⁻¹ ^ p) ^ q * ∑ w : Fin q → Walk,
          |∫ ω, ∏ i : Fin q, walkShiftedTerm Z P L τ ρ γ (w i) (S i).val ω ∂P| ≤
        ((q * p + 1 : ℝ) ^ 2 * ((q * p : ℝ) ^ (2 * q * p) * (max C 1) ^ (2 * q * p) *
          (max M 1) ^ (2 * q * p) * (1 + 8 * (2 + M)) ^ (2 * q * p) * 2 ^ (4 * q * p))) *
          L ^ ((q : ℝ) * (1 / 2 - (3 + ε) * τ)) := by
    intro S
    let S₀ : Fin q → Finset (Fin (2 * p)) := fun i ↦ (S i).val
    let K : ℕ := ∑ i : Fin q, (S₀ i).card
    let C₀ : ℝ := (max M 1) ^ (2 * q * p) * (1 + 8 * (2 + M)) ^ (2 * q * p) * 2 ^ (4 * q * p)
    have hC₀_nn : 0 ≤ C₀ := by
      have hM1 : 0 ≤ 1 + 8 * (2 + M) := by linarith [hZ.2.1]
      positivity
    let B : ℕ → ℝ := fun v ↦
      if 2 * v ≤ 2 * q * p + K then
        C₀ * L ^ ((q : ℝ) * (1 / 2 - (3 + ε) * τ) - (v : ℝ))
      else 0
    have hB0 : ∀ v, 0 ≤ B v := fun v ↦ by
      dsimp [B]; split_ifs
      · exact mul_nonneg hC₀_nn (Real.rpow_nonneg hL_pos.le _)
      · exact le_rfl
    have hw_bound : ∀ w : Fin q → Walk,
        (L⁻¹ ^ p) ^ q * |∫ ω, ∏ i : Fin q, walkShiftedTerm Z P L τ ρ γ (w i) (S i).val ω ∂P| ≤
          B (Finset.univ.biUnion fun i ↦ (w i).vertexFinset).card := fun w ↦
      abs_integral_walkTuple_shifted_le hZ_ind hZ hL ρ γ hp S₀ (fun i ↦ (S i).property) w
    calc
      (L⁻¹ ^ p) ^ q * ∑ w : Fin q → Walk,
          |∫ ω, ∏ i : Fin q, walkShiftedTerm Z P L τ ρ γ (w i) (S i).val ω ∂P|
          = ∑ w : Fin q → Walk, (L⁻¹ ^ p) ^ q *
              |∫ ω, ∏ i : Fin q, walkShiftedTerm Z P L τ ρ γ (w i) (S i).val ω ∂P| := by
            rw [Finset.mul_sum]
      _ ≤ ∑ rv : Fin (q * p + 1), ∑ cv : Fin (q * p + 1),
            ((q * p : ℝ) ^ (2 * q * p) * (m : ℝ) ^ rv.val * (n : ℝ) ^ cv.val) *
              B (rv.val + cv.val) :=
          sum_walkFamily_le_of_bound _ B hB0 hw_bound
      _ ≤ ((q * p + 1 : ℝ) ^ 2 *
            ((q * p : ℝ) ^ (2 * q * p) * (max C 1) ^ (2 * q * p) * C₀)) *
            L ^ ((q : ℝ) * (1 / 2 - (3 + ε) * τ)) :=
          sum_rv_cv_shifted_bound_le hL hm hn hC₀_nn
      _ = ((q * p + 1 : ℝ) ^ 2 * ((q * p : ℝ) ^ (2 * q * p) * (max C 1) ^ (2 * q * p) *
            (max M 1) ^ (2 * q * p) * (1 + 8 * (2 + M)) ^ (2 * q * p) * 2 ^ (4 * q * p))) *
            L ^ ((q : ℝ) * (1 / 2 - (3 + ε) * τ)) := by
          dsimp [C₀]; ring
  have hcard_S : (Fintype.card (Fin q → NonemptyS) : ℝ) ≤ (2 ^ (2 * p) : ℝ) ^ q := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ q
    have hsub : (Fintype.card NonemptyS : ℝ) ≤ (Fintype.card (Finset (Fin (2 * p))) : ℝ) := by
      exact_mod_cast Fintype.card_subtype_le (fun S : Finset (Fin (2 * p)) ↦ S.Nonempty)
    simpa [Fintype.card_finset, Fintype.card_fin] using hsub
  have hRHS_nn : 0 ≤ ((q * p + 1 : ℝ) ^ 2 * ((q * p : ℝ) ^ (2 * q * p) *
      (max C 1) ^ (2 * q * p) * (max M 1) ^ (2 * q * p) * (1 + 8 * (2 + M)) ^ (2 * q * p) *
      2 ^ (4 * q * p))) * L ^ ((q : ℝ) * (1 / 2 - (3 + ε) * τ)) := by
    have hM1 : 0 ≤ 1 + 8 * (2 + M) := by linarith [hZ.2.1]
    positivity
  calc
    |∫ ω, (wishartTraceStat L (submatrixArray Z_tr ρ γ ω) p -
          wishartTraceStat L (submatrixArray Z_til ρ γ ω) p) ^ q ∂P|
        ≤ ∑ S : Fin q → NonemptyS,
            (L⁻¹ ^ p) ^ q * ∑ w : Fin q → Walk,
              |∫ ω, ∏ i : Fin q, walkShiftedTerm Z P L τ ρ γ (w i) (S i).val ω ∂P| := by
          rw [Finset.mul_sum] at hmain_split; exact hmain_split
    _ ≤ ∑ _S : Fin q → NonemptyS,
          ((q * p + 1 : ℝ) ^ 2 * ((q * p : ℝ) ^ (2 * q * p) * (max C 1) ^ (2 * q * p) *
            (max M 1) ^ (2 * q * p) * (1 + 8 * (2 + M)) ^ (2 * q * p) * 2 ^ (4 * q * p))) *
            L ^ ((q : ℝ) * (1 / 2 - (3 + ε) * τ)) := Finset.sum_le_sum fun S _ ↦ hS_bound S
    _ = (Fintype.card (Fin q → NonemptyS) : ℝ) *
          (((q * p + 1 : ℝ) ^ 2 * ((q * p : ℝ) ^ (2 * q * p) * (max C 1) ^ (2 * q * p) *
            (max M 1) ^ (2 * q * p) * (1 + 8 * (2 + M)) ^ (2 * q * p) * 2 ^ (4 * q * p))) *
            L ^ ((q : ℝ) * (1 / 2 - (3 + ε) * τ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((2 ^ (2 * p) : ℝ) ^ q) *
          (((q * p + 1 : ℝ) ^ 2 * ((q * p : ℝ) ^ (2 * q * p) * (max C 1) ^ (2 * q * p) *
            (max M 1) ^ (2 * q * p) * (1 + 8 * (2 + M)) ^ (2 * q * p) * 2 ^ (4 * q * p))) *
            L ^ ((q : ℝ) * (1 / 2 - (3 + ε) * τ))) :=
          mul_le_mul_of_nonneg_right hcard_S hRHS_nn
    _ = _ := by ring

public theorem tendsto_abs_integral_wishartTraceStat_truncArray_sub_recentered
    {ι Ω 𝔽 : Type*} {l : Filter ι} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ_ind : IsIndependentDysonArray Z P)
    (hZ : HasDysonEntryMoments Z P ε M) {L : ι → ℝ} (hL : Tendsto L l atTop)
    {m n : ι → ℕ} (hm : ∃ C, ∀ᶠ i in l, (m i : ℝ) ≤ C * L i)
    (hn : ∃ C, ∀ᶠ i in l, (n i : ℝ) ≤ C * L i)
    (ρ : ∀ i, Fin (m i) ↪ ℕ) (γ : ∀ i, Fin (n i) ↪ ℕ) (p : ℕ) :
    Tendsto (fun i ↦
      |∫ ω, wishartTraceStat (L i)
          (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) p ∂P -
        ∫ ω, wishartTraceStat (L i)
          (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i) ω) p ∂P|)
      l (𝓝 0) := by
  by_cases hp : p = 0
  · subst hp
    simpa [wishartTraceStat_zero] using tendsto_const_nhds
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  rcases hm with ⟨C₁, hC₁⟩
  rcases hn with ⟨C₂, hC₂⟩
  let C := max (max C₁ C₂) 0
  let Kconst : ℝ := (2 ^ (2 * p) : ℝ) ^ 1 * ((1 * p + 1 : ℝ) ^ 2 *
    ((1 * p : ℝ) ^ (2 * 1 * p) * (max C 1) ^ (2 * 1 * p) *
      (max M 1) ^ (2 * 1 * p) * (1 + 8 * (2 + M)) ^ (2 * 1 * p) * 2 ^ (4 * 1 * p)))
  have hpow0 : Tendsto (fun i ↦ Kconst * (L i) ^ (1 / 2 - (3 + ε) * truncTau ε)) l (𝓝 0) := by
    have hneg : 1 / 2 - (3 + ε) * truncTau ε < 0 := half_sub_three_add_mul_truncTau_neg hZ.1
    simpa only [Function.comp_apply, neg_neg, mul_zero] using
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hneg)).comp hL).const_mul Kconst
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hpow0
  filter_upwards [hL.eventually_ge_atTop 1, hC₁, hC₂] with i hiL him hin
  have hLpos : 0 < L i := by linarith
  have hm' : (m i : ℝ) ≤ C * L i :=
    him.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hLpos.le)
  have hn' : (n i : ℝ) ≤ C * L i :=
    hin.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hLpos.le)
  have hbd_tr := isBoundedDysonArray_truncArray hZ.2.2.1 (Real.rpow_nonneg hLpos.le (truncTau ε))
  have hbd_til := hZ.isBoundedDysonArray_recenteredTruncArray hiL (truncTau_pos hZ.1).le
  have hint_tr : Integrable (fun ω ↦ wishartTraceStat (L i)
      (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) p) P :=
    (memLp_wishartTraceStat_submatrixArray_of_bound hbd_tr.2.1 hbd_tr.2.2 1
      (ρ i) (γ i) (L i) p).integrable le_rfl
  have hint_til : Integrable (fun ω ↦ wishartTraceStat (L i)
      (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i) ω) p) P :=
    (memLp_wishartTraceStat_submatrixArray_of_bound hbd_til.2.1 hbd_til.2.2 1
      (ρ i) (γ i) (L i) p).integrable le_rfl
  rw [← integral_sub hint_tr hint_til]
  simpa [Kconst] using abs_integral_pow_wishartTraceStat_truncArray_sub_recentered_le
    hZ_ind hZ hiL hm' hn' (ρ i) (γ i) hp_pos (q := 1) one_pos

public theorem tendsto_variance_wishartTraceStat_truncArray_sub_recentered
    {ι Ω 𝔽 : Type*} {l : Filter ι} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ_ind : IsIndependentDysonArray Z P)
    (hZ : HasDysonEntryMoments Z P ε M) {L : ι → ℝ} (hL : Tendsto L l atTop)
    {m n : ι → ℕ} (hm : ∃ C, ∀ᶠ i in l, (m i : ℝ) ≤ C * L i)
    (hn : ∃ C, ∀ᶠ i in l, (n i : ℝ) ≤ C * L i)
    (ρ : ∀ i, Fin (m i) ↪ ℕ) (γ : ∀ i, Fin (n i) ↪ ℕ) (p : ℕ) :
    Tendsto (fun i ↦ Var[fun ω ↦
      wishartTraceStat (L i) (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) p -
      wishartTraceStat (L i)
        (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i) ω) p; P])
      l (𝓝 0) := by
  by_cases hp : p = 0
  · subst hp
    have hzero : ∀ i, Var[fun ω ↦
        wishartTraceStat (L i)
          (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) 0 -
        wishartTraceStat (L i)
          (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i) ω) 0; P] =
        0 := fun i ↦ by
      simp only [wishartTraceStat_zero, sub_self]
      exact variance_zero P
    simp only [hzero, tendsto_const_nhds]
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  rcases hm with ⟨C₁, hC₁⟩
  rcases hn with ⟨C₂, hC₂⟩
  let C := max (max C₁ C₂) 0
  let Kconst : ℝ := (2 ^ (2 * p) : ℝ) ^ 2 * ((2 * p + 1 : ℝ) ^ 2 *
    ((2 * p : ℝ) ^ (2 * 2 * p) * (max C 1) ^ (2 * 2 * p) *
      (max M 1) ^ (2 * 2 * p) * (1 + 8 * (2 + M)) ^ (2 * 2 * p) * 2 ^ (4 * 2 * p)))
  have hpow0 : Tendsto (fun i ↦ Kconst * (L i) ^ (2 * (1 / 2 - (3 + ε) * truncTau ε)))
      l (𝓝 0) := by
    have hneg : 2 * (1 / 2 - (3 + ε) * truncTau ε) < 0 := by
      linarith [half_sub_three_add_mul_truncTau_neg hZ.1]
    simpa only [Function.comp_apply, neg_neg, mul_zero] using
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hneg)).comp hL).const_mul Kconst
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ variance_nonneg _ _) ?_ hpow0
  filter_upwards [hL.eventually_ge_atTop 1, hC₁, hC₂] with i hiL him hin
  have hLpos : 0 < L i := by linarith
  have hm' : (m i : ℝ) ≤ C * L i :=
    him.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hLpos.le)
  have hn' : (n i : ℝ) ≤ C * L i :=
    hin.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hLpos.le)
  have hbd_tr := isBoundedDysonArray_truncArray hZ.2.2.1 (Real.rpow_nonneg hLpos.le (truncTau ε))
  have hbd_til := hZ.isBoundedDysonArray_recenteredTruncArray hiL (truncTau_pos hZ.1).le
  have hmlp_tr := memLp_wishartTraceStat_submatrixArray_of_bound (P := P) hbd_tr.2.1 hbd_tr.2.2 2
    (ρ i) (γ i) (L i) p
  have hmlp_til := memLp_wishartTraceStat_submatrixArray_of_bound (P := P) hbd_til.2.1 hbd_til.2.2 2
    (ρ i) (γ i) (L i) p
  have hvar := variance_le_expectation_sq (hmlp_tr.sub hmlp_til).aestronglyMeasurable
  have habs := abs_integral_pow_wishartTraceStat_truncArray_sub_recentered_le
    hZ_ind hZ hiL hm' hn' (ρ i) (γ i) hp_pos (q := 2) two_pos
  have hnn : 0 ≤ ∫ ω, (wishartTraceStat (L i)
      (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) p -
      wishartTraceStat (L i)
        (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i) ω) p) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [abs_of_nonneg hnn] at habs
  exact hvar.trans (by simpa [Kconst] using habs)

public theorem tendsto_prob_abs_centeredWishartTraceStat_trunc_sub_recentered
    {ι Ω 𝔽 : Type*} {l : Filter ι} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ_ind : IsIndependentDysonArray Z P)
    (hZ : HasDysonEntryMoments Z P ε M) {L : ι → ℝ} (hL : Tendsto L l atTop)
    {m n : ι → ℕ} (hm : ∃ C, ∀ᶠ i in l, (m i : ℝ) ≤ C * L i)
    (hn : ∃ C, ∀ᶠ i in l, (n i : ℝ) ≤ C * L i)
    (ρ : ∀ i, Fin (m i) ↪ ℕ) (γ : ∀ i, Fin (n i) ↪ ℕ) (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ P.real {ω | δ ≤
      |centeredWishartTraceStat P (L i)
          (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i)) p ω -
        centeredWishartTraceStat P (L i)
          (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i)) p ω|})
      l (𝓝 0) := by
  have hvar := tendsto_variance_wishartTraceStat_truncArray_sub_recentered
    hZ_ind hZ hL hm hn ρ γ p
  have hdiv : Tendsto (fun i ↦ Var[fun ω ↦
      wishartTraceStat (L i) (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) p -
      wishartTraceStat (L i)
        (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i) ω) p; P] /
      δ ^ 2) l (𝓝 0) := by
    simpa only [zero_div] using hvar.div_const (δ ^ 2)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdiv
  filter_upwards [hL.eventually_ge_atTop 1] with i hiL
  have hLpos : 0 < L i := by linarith
  have hbd_tr := isBoundedDysonArray_truncArray hZ.2.2.1 (Real.rpow_nonneg hLpos.le (truncTau ε))
  have hbd_til := hZ.isBoundedDysonArray_recenteredTruncArray hiL (truncTau_pos hZ.1).le
  have hmlp_tr := memLp_wishartTraceStat_submatrixArray_of_bound (P := P) hbd_tr.2.1 hbd_tr.2.2 2
    (ρ i) (γ i) (L i) p
  have hmlp_til := memLp_wishartTraceStat_submatrixArray_of_bound (P := P) hbd_til.2.1 hbd_til.2.2 2
    (ρ i) (γ i) (L i) p
  have hint_tr := hmlp_tr.integrable (by norm_num)
  have hint_til := hmlp_til.integrable (by norm_num)
  let Δ : Ω → ℝ := fun ω ↦
    wishartTraceStat (L i) (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) p -
    wishartTraceStat (L i)
      (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i) ω) p
  have heq : {ω | δ ≤ |centeredWishartTraceStat P (L i)
        (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i)) p ω -
      centeredWishartTraceStat P (L i)
        (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i)) p ω|} =
      {ω | δ ≤ |Δ ω - ∫ ω', Δ ω' ∂P|} := by
    ext1 ω
    simp only [mem_ofPred_eq, centeredWishartTraceStat_def, Δ, integral_sub hint_tr hint_til]
    ring_nf
  rw [heq, measureReal_def]
  have hcheb := meas_ge_le_variance_div_sq (hmlp_tr.sub hmlp_til) hδ
  have hfin : (ENNReal.ofReal (Var[Δ; P] / δ ^ 2)).toReal = Var[Δ; P] / δ ^ 2 :=
    ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg δ))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq hfin

end RecenteringMomentBounds

section CenteredTraceStability

public theorem tendsto_prob_abs_centeredWishartTraceStat_sub_recentered
    {ι Ω 𝔽 : Type*} {l : Filter ι} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M M₂ : ℝ} (hZ_ind : IsIndependentDysonArray Z P)
    (hZ : HasDysonEntryMoments Z P ε M) {p : ℕ}
    (h2p : ∀ a b, Integrable (fun ω ↦ ‖Z a b ω‖ ^ (2 * p)) P ∧ ∫ ω, ‖Z a b ω‖ ^ (2 * p) ∂P ≤ M₂)
    {L : ι → ℝ} (hL : Tendsto L l atTop)
    {m n : ι → ℕ} (hm : ∃ C, ∀ᶠ i in l, (m i : ℝ) ≤ C * L i)
    (hn : ∃ C, ∀ᶠ i in l, (n i : ℝ) ≤ C * L i)
    (ρ : ∀ i, Fin (m i) ↪ ℕ) (γ : ∀ i, Fin (n i) ↪ ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ P.real {ω | δ ≤
      |centeredWishartTraceStat P (L i) (submatrixArray Z (ρ i) (γ i)) p ω -
        centeredWishartTraceStat P (L i)
          (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i)) p ω|})
      l (𝓝 0) := by
  have h1 := tendsto_prob_wishartTraceStat_ne_truncArray hZ hL hm hn ρ γ p
  have h2 := tendsto_abs_integral_wishartTraceStat_sub_truncArray hZ_ind hZ h2p hL hm hn ρ γ
  have h3 := tendsto_prob_abs_centeredWishartTraceStat_trunc_sub_recentered
    hZ_ind hZ hL hm hn ρ γ p (δ := δ / 3) (by linarith)
  have hsum0 : Tendsto (fun i ↦
      P.real {ω | wishartTraceStat (L i) (submatrixArray Z (ρ i) (γ i) ω) p ≠
        wishartTraceStat (L i)
          (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) p} +
      P.real {ω | δ / 3 ≤ |centeredWishartTraceStat P (L i)
          (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i)) p ω -
        centeredWishartTraceStat P (L i)
          (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i)) p ω|})
      l (𝓝 0) := by
    simpa only [add_zero] using h1.add h3
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum0
  filter_upwards [h2.eventually_lt_const (show (0 : ℝ) < δ / 3 by linarith)] with i hi2
  have hsub : {ω | δ ≤ |centeredWishartTraceStat P (L i) (submatrixArray Z (ρ i) (γ i)) p ω -
        centeredWishartTraceStat P (L i)
          (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i)) p ω|} ⊆
      {ω | wishartTraceStat (L i) (submatrixArray Z (ρ i) (γ i) ω) p ≠
        wishartTraceStat (L i)
          (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) p} ∪
      {ω | δ / 3 ≤ |centeredWishartTraceStat P (L i)
          (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i)) p ω -
        centeredWishartTraceStat P (L i)
          (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i)) p ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_cases heq : wishartTraceStat (L i) (submatrixArray Z (ρ i) (γ i) ω) p =
        wishartTraceStat (L i) (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω) p
    · refine Or.inr ?_
      have htri : |centeredWishartTraceStat P (L i) (submatrixArray Z (ρ i) (γ i)) p ω -
          centeredWishartTraceStat P (L i)
            (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i)) p ω| ≤
          |∫ ω', wishartTraceStat (L i) (submatrixArray Z (ρ i) (γ i) ω') p ∂P -
            ∫ ω', wishartTraceStat (L i)
              (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω') p ∂P| +
          |centeredWishartTraceStat P (L i)
              (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i)) p ω -
            centeredWishartTraceStat P (L i)
              (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i)) p ω| := by
        have hdecomp : centeredWishartTraceStat P (L i) (submatrixArray Z (ρ i) (γ i)) p ω -
            centeredWishartTraceStat P (L i)
              (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i)) p ω =
            -(∫ ω', wishartTraceStat (L i) (submatrixArray Z (ρ i) (γ i) ω') p ∂P -
              ∫ ω', wishartTraceStat (L i)
                (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i) ω') p ∂P) +
            (centeredWishartTraceStat P (L i)
                (submatrixArray (truncArray Z (L i) (truncTau ε)) (ρ i) (γ i)) p ω -
              centeredWishartTraceStat P (L i)
                (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i))
                p ω) := by
          simp only [centeredWishartTraceStat_def, heq]; ring
        rw [hdecomp]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      linarith
    · exact Or.inl heq
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)

public theorem tendsto_measure_abs_centeredWishartTraceStat_sub_recentered
    {ι Ω 𝔽 : Type*} {l : Filter ι} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M M₂ : ℝ} (hZ_ind : IsIndependentDysonArray Z P)
    (hZ : HasDysonEntryMoments Z P ε M) {p : ℕ}
    (h2p : ∀ a b, Integrable (fun ω ↦ ‖Z a b ω‖ ^ (2 * p)) P ∧ ∫ ω, ‖Z a b ω‖ ^ (2 * p) ∂P ≤ M₂)
    {L : ι → ℝ} (hL : Tendsto L l atTop)
    {m n : ι → ℕ} (hm : ∃ C, ∀ᶠ i in l, (m i : ℝ) ≤ C * L i)
    (hn : ∃ C, ∀ᶠ i in l, (n i : ℝ) ≤ C * L i)
    (ρ : ∀ i, Fin (m i) ↪ ℕ) (γ : ∀ i, Fin (n i) ↪ ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ P {ω | δ ≤
      |centeredWishartTraceStat P (L i) (submatrixArray Z (ρ i) (γ i)) p ω -
        centeredWishartTraceStat P (L i)
          (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i)) p ω|})
      l (𝓝 0) := by
  have hreal := tendsto_prob_abs_centeredWishartTraceStat_sub_recentered
    hZ_ind hZ h2p hL hm hn ρ γ hδ
  have hof : Tendsto (fun i ↦ ENNReal.ofReal (P.real {ω | δ ≤
      |centeredWishartTraceStat P (L i) (submatrixArray Z (ρ i) (γ i)) p ω -
        centeredWishartTraceStat P (L i)
          (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i)) p ω|}))
      l (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine hof.congr fun i ↦ ?_
  rw [ofReal_measureReal]

public theorem tendsto_prob_abs_centeredWishartTraceStat_sub_recentered_of_le_two
    {ι Ω 𝔽 : Type*} {l : Filter ι} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {Z : ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hZ_ind : IsIndependentDysonArray Z P)
    (hZ : HasDysonEntryMoments Z P ε M) {p : ℕ} (hp : p ≤ 2)
    {L : ι → ℝ} (hL : Tendsto L l atTop)
    {m n : ι → ℕ} (hm : ∃ C, ∀ᶠ i in l, (m i : ℝ) ≤ C * L i)
    (hn : ∃ C, ∀ᶠ i in l, (n i : ℝ) ≤ C * L i)
    (ρ : ∀ i, Fin (m i) ↪ ℕ) (γ : ∀ i, Fin (n i) ↪ ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ P.real {ω | δ ≤
      |centeredWishartTraceStat P (L i) (submatrixArray Z (ρ i) (γ i)) p ω -
        centeredWishartTraceStat P (L i)
          (submatrixArray (recenteredTruncArray Z P (L i) (truncTau ε)) (ρ i) (γ i)) p ω|})
      l (𝓝 0) :=
  tendsto_prob_abs_centeredWishartTraceStat_sub_recentered hZ_ind hZ (M₂ := 1 + M)
    (fun a b ↦ ⟨hZ.integrable_norm_pow_of_le_four a b (by omega),
      hZ.integral_norm_pow_le_of_le_four a b (by omega)⟩)
    hL hm hn ρ γ hδ

end CenteredTraceStability

end ProbabilityTheory
