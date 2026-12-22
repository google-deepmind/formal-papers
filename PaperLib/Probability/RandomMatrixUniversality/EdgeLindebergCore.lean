module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeResolventBounds
public import PaperLib.Probability.RandomMatrixUniversality.TraceNormBound

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.Taylor.Basic

/-! # Core Lindeberg Infrastructure & Uniform Weak Local Law Bridge

Under standard Lean axioms, analytical and probabilistic infrastructure for Lindeberg replacement
arguments on random matrix ensembles:
1. `PaperLib.ProbabilityTheory.abs_integral_sub_integral_le_of_ae_abs_le`: localized 1D Lindeberg
   replacement on `[-B, B]`.
2. `PaperLib.ProbabilityTheory.weak_local_semicircle_law_of_opNorm` &
   `PaperLib.ProbabilityTheory.measureReal_weak_local_law_pi_bad_le`: uniform Weak Local
   Semicircle Law on `|z.re| ≤ E₀`, `N^(-γ) ≤ z.im ≤ η_max` (`0 ≤ γ < 1`) for bounded real
   symmetric asymptotic Wigner matrices and bounded product ensembles on `GoeUpTri N → ℝ`.
3. `PaperLib.ProbabilityTheory.wignerCoordMeasure`,
   `PaperLib.ProbabilityTheory.measurePreserving_coords_of_real_symm_wigner`,
   `PaperLib.ProbabilityTheory.hybridCoordMeasure`,
   `PaperLib.ProbabilityTheory.hybrid_telescoping_step`,
   `PaperLib.ProbabilityTheory.wigner_twoPoint_moment_package`, and continuity of resolvent maps.
-/

noncomputable section
open Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology
namespace PaperLib.ProbabilityTheory
/-! ### 1. Localized 1D Lindeberg replacement and asymptotics -/
section LocalizedLindeberg
/-- **Localized 1D Lindeberg replacement**: if two probability measures `μ, ν` on `ℝ` are
supported on `[-B, B]` a.e. and match moments `0..r`, then for any `g ∈ C^(r+1)` with
`|g⁽ʳ⁺¹⁾(t)| ≤ M` on `[-B, B]`,
`|∫ g dμ - ∫ g dν| ≤ (M / (r+1)!) * (∫ |t|^(r+1) dμ + ∫ |t|^(r+1) dν)`. -/
public theorem abs_integral_sub_integral_le_of_ae_abs_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : ℝ → ℝ} {r : ℕ}
    (hg : ContDiff ℝ (r + 1) g) {B M : ℝ}
    (hB : 0 ≤ B) (hμB : ∀ᵐ t ∂μ, |t| ≤ B) (hνB : ∀ᵐ t ∂ν, |t| ≤ B)
    (hM : ∀ t ∈ Icc (-B) B, |iteratedDeriv (r + 1) g t| ≤ M)
    (hmom : ∀ k ≤ r, ∫ t, t ^ k ∂μ = ∫ t, t ^ k ∂ν) :
    |∫ t, g t ∂μ - ∫ t, g t ∂ν| ≤
      M / ((r + 1).factorial : ℝ) * (∫ t, |t| ^ (r + 1) ∂μ + ∫ t, |t| ^ (r + 1) ∂ν) := by
  let T : ℝ → ℝ := fun t ↦ taylorWithinEval g r Set.univ 0 t
  have hPc : Continuous T := by
    simp only [T, taylor_within_apply, iteratedDerivWithin_univ]; fun_prop
  have hRb (t : ℝ) (ht : |t| ≤ B) : |g t - T t| ≤ M / ((r + 1).factorial : ℝ) * |t| ^ (r + 1) := by
    have h1 := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := r) (M := M) (x₀ := 0) (x := t)
      (fun _ _ ↦ hg.contDiffAt) fun x hx ↦ hM x <| by
        obtain ⟨hlo, hhi⟩ := abs_le.mp ht
        exact ⟨(le_min (by linarith) hlo).trans hx.1.le, hx.2.le.trans (max_le hB hhi)⟩
    simpa [T, sub_zero, div_mul_eq_mul_div] using h1
  have hint_pow (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) (k : ℕ) :
      Integrable (fun t : ℝ ↦ |t| ^ k) ρ :=
    Integrable.of_bound (continuous_abs.pow k).aestronglyMeasurable (B ^ k)
      (by filter_upwards [hρB] with t ht
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          exact pow_le_pow_left₀ (abs_nonneg _) ht k)
  have hint_poly (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) (k : ℕ) :
      Integrable (fun t : ℝ ↦ t ^ k) ρ := (hint_pow ρ hρB k).mono'
    (continuous_pow k).aestronglyMeasurable (.of_forall fun t ↦ by rw [Real.norm_eq_abs, abs_pow])
  have hPterm (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) (k : ℕ) :
      Integrable (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹ * (t - 0) ^ k) • iteratedDeriv k g 0) ρ :=
    ((hint_poly ρ hρB k).const_mul ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g 0)).congr
      (.of_forall fun t ↦ by simp only [sub_zero, smul_eq_mul]; ring)
  have hPint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) :
      Integrable T ρ := by
    dsimp only [T]; simp only [taylor_within_apply, iteratedDerivWithin_univ]
    exact integrable_finsetSum _ fun k _ ↦ hPterm ρ hρB k
  have hRint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) :
      Integrable (fun t ↦ g t - T t) ρ := Integrable.mono' ((hint_pow ρ hρB (r + 1)).const_mul _)
    (hg.continuous.sub hPc).aestronglyMeasurable
    (by filter_upwards [hρB] with t ht; rw [Real.norm_eq_abs]; exact hRb t ht)
  have hPeq : ∫ t, T t ∂μ = ∫ t, T t ∂ν := by
    dsimp only [T]; simp only [taylor_within_apply, iteratedDerivWithin_univ]
    rw [integral_finsetSum _ fun k _ ↦ hPterm μ hμB k,
      integral_finsetSum _ fun k _ ↦ hPterm ν hνB k]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hfn : (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹ * (t - 0) ^ k) • iteratedDeriv k g 0) =
        fun t ↦ (k.factorial : ℝ)⁻¹ * iteratedDeriv k g 0 * t ^ k :=
      funext fun t ↦ by simp only [sub_zero, smul_eq_mul]; ring
    rw [hfn, integral_const_mul, integral_const_mul,
      hmom k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hgint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) : Integrable g ρ :=
    ((hRint ρ hρB).add (hPint ρ hρB)).congr (.of_forall fun t ↦ by simp)
  have hsplit : ∫ t, g t ∂μ - ∫ t, g t ∂ν = (∫ t, (g t - T t) ∂μ) - ∫ t, (g t - T t) ∂ν := by
    rw [integral_sub (hgint μ hμB) (hPint μ hμB), integral_sub (hgint ν hνB) (hPint ν hνB), hPeq]
    ring
  have hb (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρB : ∀ᵐ t ∂ρ, |t| ≤ B) :
      |∫ t, (g t - T t) ∂ρ| ≤ M / ((r + 1).factorial : ℝ) * ∫ t, |t| ^ (r + 1) ∂ρ := by
    have h := norm_integral_le_of_norm_le ((hint_pow ρ hρB (r + 1)).const_mul _)
      (by filter_upwards [hρB] with t ht; rw [Real.norm_eq_abs]; exact hRb t ht)
    rwa [integral_const_mul, Real.norm_eq_abs] at h
  rw [hsplit]; exact (abs_sub _ _).trans (by rw [mul_add]; exact add_le_add (hb μ hμB) (hb ν hνB))

private lemma eventually_log_le_rpow {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    ∀ᶠ x : ℝ in Filter.atTop, C * Real.log x ≤ x ^ α := by
  have ht := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (inv_pos.mpr hC)),
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have h1 := Metric.mem_ball.mp hx
  have hnn : 0 ≤ Real.log x / x ^ α := div_nonneg (Real.log_nonneg hx1) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
  exact (mul_le_mul_of_nonneg_left ((div_lt_iff₀ (by positivity : 0 < x ^ α)).mp h1).le
    hC.le).trans_eq (by field_simp [hC.ne'])

end LocalizedLindeberg

/-! ### 2. Uniform Weak Local Semicircle Law via `TraceNormBound` + `WeakLocalLaw` -/

section UniformWeakLocalLaw

private lemma norm_inv_sub_smul_one_high_im {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {R E η : ℝ} (hR : 0 ≤ R) (hA_le : ‖A‖ ≤ R) (hη1 : 1 ≤ η) :
    let z : ℂ := ⟨E, η⟩
    ∀ i j : Fin N, ‖(A - z • 1)⁻¹ i j -
      (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z else 0)‖ ≤
        (R + 1) / η ^ 2 := by
  intro z i j
  have hη : 0 < η := zero_lt_one.trans_le hη1
  have hz_ne : z ≠ 0 := fun h ↦ hη.ne' (by simpa [z] using congr_arg Complex.im h)
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ).IsHermitian := Matrix.isHermitian_zero
  have hzero_inv : ((0 : Matrix (Fin N) (Fin N) ℂ) - z • 1)⁻¹ =
      (-z⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have hmul : ((-z⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ)) *
        ((0 : Matrix (Fin N) (Fin N) ℂ) - z • 1) = 1 := by
      simp [smul_smul, mul_inv_cancel₀ hz_ne]
    exact Matrix.inv_eq_left_inv hmul
  have hres : (A - z • 1)⁻¹ - (-z⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      -((0 - z • 1)⁻¹ * A * (A - z • 1)⁻¹) := by
    have h := h0.inv_add_sub_smul_one_sub (z := z) hA (by simp [z, hη.ne'])
    rw [zero_add] at h; rw [← hzero_inv]; exact h
  have hG_diff : ‖(A - z • 1)⁻¹ - (-z⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ R / η ^ 2 := by
    rw [hres, norm_neg]
    have h1 : ‖((0 : Matrix (Fin N) (Fin N) ℂ) - z • 1)⁻¹‖ ≤ η⁻¹ := by
      simpa [z, RCLike.im_to_complex, abs_of_pos hη] using
        h0.l2_opNorm_inv_sub_smul_one_le (z := z) (by simp [z, hη.ne'])
    have h2 : ‖(A - z • 1)⁻¹‖ ≤ η⁻¹ := by
      simpa [z, RCLike.im_to_complex, abs_of_pos hη] using
        hA.l2_opNorm_inv_sub_smul_one_le (z := z) (by simp [z, hη.ne'])
    calc ‖(0 - z • 1)⁻¹ * A * (A - z • 1)⁻¹‖
        ≤ ‖(0 - z • 1)⁻¹‖ * ‖A‖ * ‖(A - z • 1)⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ η⁻¹ * R * η⁻¹ := mul_le_mul (mul_le_mul h1 hA_le (norm_nonneg _) (by positivity)) h2
          (norm_nonneg _) (by positivity)
      _ = R / η ^ 2 := by rw [div_eq_mul_inv, sq, mul_inv]; ring
  have hm_diff : ‖resolventTransform (TauCeti.Probability.semicircleReal 0 1) z - (-z⁻¹)‖ ≤
      1 / η ^ 2 := by
    set m := resolventTransform (TauCeti.Probability.semicircleReal 0 1) z
    have hq : m ^ 2 + z * m + 1 = 0 :=
      resolventTransform_semicircleReal_sq_add_mul_add_one (z := z) hη
    have hfac : z * (m - (-z⁻¹)) = -m ^ 2 := by
      rw [sub_neg_eq_add, mul_add, mul_inv_cancel₀ hz_ne]; linear_combination hq
    have hmz : ‖m‖ ≤ η⁻¹ := by
      simpa [z, abs_of_pos hη] using
        norm_resolventTransform_le (μ := TauCeti.Probability.semicircleReal 0 1)
          (z := z) (by simp [z, hη.ne'])
    have hz_ge : η ≤ ‖z‖ := (le_abs_self η).trans (by simpa [z] using Complex.abs_im_le_norm z)
    have hnorm : ‖z‖ * ‖m - (-z⁻¹)‖ = ‖m‖ ^ 2 := by
      simpa [norm_mul, norm_neg, norm_pow] using congr_arg norm hfac
    have hstep : η * ‖m - (-z⁻¹)‖ ≤ η⁻¹ ^ 2 :=
      (mul_le_mul_of_nonneg_right hz_ge (norm_nonneg _)).trans
        (hnorm.le.trans (pow_le_pow_left₀ (norm_nonneg _) hmz 2))
    have h3 : ‖m - (-z⁻¹)‖ ≤ η⁻¹ ^ 3 := by
      rw [show η⁻¹ ^ 3 = η⁻¹ * η⁻¹ ^ 2 by ring, ← div_eq_inv_mul, le_div_iff₀ hη]; linarith
    refine h3.trans ?_; rw [one_div, inv_pow]; exact inv_anti₀ (sq_pos_of_pos hη) (by nlinarith)
  have hentry : ‖(A - z • 1)⁻¹ i j - (if i = j then (-z⁻¹) else 0)‖ ≤ R / η ^ 2 := by
    have h := (Matrix.norm_apply_le_l2_opNorm _ i j).trans hG_diff
    by_cases hij : i = j
    · subst hij; simpa [Matrix.sub_apply, Matrix.smul_apply] using h
    · simp only [hij, ite_false, sub_zero]
      simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij] using h
  by_cases hij : i = j
  · subst hij; simp only [ite_true] at hentry ⊢
    calc ‖(A - z • 1)⁻¹ i i - resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖
        = ‖((A - z • 1)⁻¹ i i - (-z⁻¹)) -
            (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z - (-z⁻¹))‖ := by
          congr 1; ring
      _ ≤ ‖(A - z • 1)⁻¹ i i - (-z⁻¹)‖ +
          ‖resolventTransform (TauCeti.Probability.semicircleReal 0 1) z - (-z⁻¹)‖ :=
          norm_sub_le _ _
      _ ≤ R / η ^ 2 + 1 / η ^ 2 := add_le_add hentry hm_diff
      _ = (R + 1) / η ^ 2 := by rw [add_div]
  · simp only [hij, ite_false] at hentry ⊢
    exact hentry.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg η))

private lemma resolvent_step_transfer {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {η_min δ : ℝ} (hη_min : 0 < η_min) (hδ : 0 ≤ δ) {z₁ z₂ : ℂ}
    (hz₁ : η_min ≤ z₁.im) (hz₂ : η_min ≤ z₂.im) (hdiff : ‖z₂ - z₁‖ ≤ δ) {b₁ b₂ : ℝ}
    (h1 : ∀ i j : Fin N, ‖(A - z₁ • 1)⁻¹ i j -
      (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₁ else 0)‖ ≤ b₁)
    (h2 : ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z₁ • 1)⁻¹ i i) -
      resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₁‖ ≤ b₂) :
    (∀ i j : Fin N, ‖(A - z₂ • 1)⁻¹ i j -
      (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₂ else 0)‖ ≤
        b₁ + 2 * δ / η_min ^ 2) ∧
    ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z₂ • 1)⁻¹ i i) -
      resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₂‖ ≤ b₂ + 2 * δ / η_min ^ 2 := by
  have hz₁p : 0 < z₁.im := hη_min.trans_le hz₁; have hz₂p : 0 < z₂.im := hη_min.trans_le hz₂
  have hG_lip : ‖(A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹‖ ≤ δ / η_min ^ 2 := by
    rw [hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq (by simpa using hz₂p.ne')
      (by simpa using hz₁p.ne'), norm_smul]
    have ha : ‖(A - z₂ • 1)⁻¹‖ ≤ η_min⁻¹ :=
      (hA.l2_opNorm_inv_sub_smul_one_le (z := z₂) (by simpa using hz₂p.ne')).trans
        (by rw [RCLike.im_to_complex, abs_of_pos hz₂p]; exact inv_anti₀ hη_min hz₂)
    have hb : ‖(A - z₁ • 1)⁻¹‖ ≤ η_min⁻¹ :=
      (hA.l2_opNorm_inv_sub_smul_one_le (z := z₁) (by simpa using hz₁p.ne')).trans
        (by rw [RCLike.im_to_complex, abs_of_pos hz₁p]; exact inv_anti₀ hη_min hz₁)
    calc ‖z₂ - z₁‖ * ‖(A - z₂ • 1)⁻¹ * (A - z₁ • 1)⁻¹‖
        ≤ δ * (η_min⁻¹ * η_min⁻¹) := mul_le_mul hdiff
          ((norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) (by positivity)))
          (norm_nonneg _) hδ
      _ = δ / η_min ^ 2 := by rw [div_eq_mul_inv, sq, mul_inv]
  have hm_lip : ‖resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₂ -
      resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₁‖ ≤ δ / η_min ^ 2 := by
    refine (tw_norm_resTrans_sc_sub_le₁ hz₂p hz₁p).trans ?_
    have hprod : η_min ^ 2 ≤ z₂.im * z₁.im := by rw [sq]; exact mul_le_mul hz₂ hz₁ hη_min.le hz₂p.le
    exact (div_le_div_of_nonneg_right hdiff (mul_pos hz₂p hz₁p).le).trans
      (div_le_div_of_nonneg_left hδ (sq_pos_of_pos hη_min) hprod)
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have hg := (Matrix.norm_apply_le_l2_opNorm _ i j).trans hG_lip
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      have heq : (A - z₂ • 1)⁻¹ i i -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₂ =
          ((A - z₁ • 1)⁻¹ i i - resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₁) +
          (((A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹) i i -
            (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₂ -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₁)) := by
        simp [Matrix.sub_apply]; ring
      rw [heq]; refine (norm_add_le _ _).trans
        (add_le_add (by simpa using h1 i i) ((norm_sub_le _ _).trans ?_))
      linarith [show 2 * δ / η_min ^ 2 = δ / η_min ^ 2 + δ / η_min ^ 2 by ring]
    · simp only [hij, ite_false, sub_zero]
      have heq : (A - z₂ • 1)⁻¹ i j = (A - z₁ • 1)⁻¹ i j +
          ((A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹) i j := by simp [Matrix.sub_apply]
      rw [heq]; refine (norm_add_le _ _).trans
        (add_le_add (by simpa [hij] using h1 i j) (hg.trans ?_))
      have : 0 ≤ δ / η_min ^ 2 := by positivity
      linarith [show 2 * δ / η_min ^ 2 = δ / η_min ^ 2 + δ / η_min ^ 2 by ring]
  · have havg : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, ((A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹) i i‖ ≤
        δ / η_min ^ 2 := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹) i i‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖((A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹) i i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (δ / η_min ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              (Matrix.norm_apply_le_l2_opNorm _ i i).trans hG_lip) (by positivity)
        _ = δ / η_min ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
    have heq : (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z₂ • 1)⁻¹ i i -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₂ =
        ((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z₁ • 1)⁻¹ i i -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₁) +
        ((N : ℂ)⁻¹ * ∑ i : Fin N, ((A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹) i i -
          (resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₂ -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₁)) := by
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]; ring
    rw [heq]; refine (norm_add_le _ _).trans (add_le_add h2 ((norm_sub_le _ _).trans ?_))
    linarith [show 2 * δ / η_min ^ 2 = δ / η_min ^ 2 + δ / η_min ^ 2 by ring]

private lemma vertical_bootstrap_of_opNorm {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {S : Matrix (Fin N) (Fin N) ℝ}
    (hS_sym : ∀ i j, S i j = S j i) {c₁ c₃ E₀ η_min η_top h Λ_max Δ Δ_off R_op : ℝ}
    (hc₁ : 0 < c₁) (hc₃ : 0 ≤ c₃) (hS_row : ∀ i, |∑ j, S i j - 1| ≤ c₃ / (N : ℝ))
    (hS_lo : ∀ i j, i ≠ j → c₁ / (N : ℝ) ≤ S i j) (hS_nn : ∀ i j, 0 ≤ S i j)
    (hE₀ : 0 ≤ E₀) (hη_min : 0 < η_min) (hη_le : η_min ≤ η_top) (hη_top1 : 1 ≤ η_top)
    (hh : 0 ≤ h) (hR_op : 0 ≤ R_op) (hA_op : ‖A‖ ≤ R_op)
    (hN_alpha : (c₃ + 2 * min c₁ (1 / 2)) / (N : ℝ) ≤ min c₁ (1 / 2) / 2)
    (hΛ : 0 ≤ Λ_max) (hΛ_small : Λ_max ≤ min c₁ (1 / 2) / 48) (hΔ : 0 ≤ Δ)
    (htop_Λ : (R_op + 1) / η_top ^ 2 ≤ Λ_max) (htop_D : (R_op + 1) / η_top ^ 2 ≤ η_top / 2)
    (hstep_Λ : 2 * h / η_min ^ 2 ≤ Λ_max / 2) (hstep_D : 2 * h / η_min ^ 2 ≤ η_min / 4)
    {E : ℝ} (hE : |E| ≤ E₀) {η : ℕ → ℝ} {K : ℕ} (hη0 : η 0 = η_top)
    (hη_range : ∀ k ≤ K, η_min ≤ η k ∧ η k ≤ η_top)
    (hη_dec : ∀ k < K, η (k + 1) ≤ η k ∧ η k - η (k + 1) ≤ h)
    (hclose : let α := min c₁ (1 / 2); let W_bd := (16 / α) * (Δ + 2 * c₃ / (N : ℝ))
      let R := (E₀ + η_top + 2) *
        (2 * (Δ + c₃ / (N : ℝ)) + 4 * (c₃ / (N : ℝ)) * Λ_max + W_bd ^ 2)
      max (5 * Real.sqrt R + W_bd) Δ_off ≤ Λ_max / 2)
    (hgood : ∀ k ≤ K, let z : ℂ := ⟨E, η k⟩
      (∀ i j : Fin N, ‖(A - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z else 0)‖ ≤
          Λ_max) →
      (∀ i : Fin N, ‖goeWignerSchurError A S z i‖ ≤ Δ) ∧
        (∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤ Δ_off)) :
    let α := min c₁ (1 / 2); let W_bd := (16 / α) * (Δ + 2 * c₃ / (N : ℝ))
    let R := (E₀ + η_top + 2) *
      (2 * (Δ + c₃ / (N : ℝ)) + 4 * (c₃ / (N : ℝ)) * Λ_max + W_bd ^ 2)
    ∀ k ≤ K, let z : ℂ := ⟨E, η k⟩
      (∀ i j : Fin N, ‖(A - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z else 0)‖ ≤
        max (5 * Real.sqrt R + W_bd) Δ_off) ∧
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt R := by
  intro α W_bd R
  have hα_pos : 0 < α := lt_min hc₁ (by norm_num); have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη_pos : 0 < η_top := hη_min.trans_le hη_le; have hR_nn : 0 ≤ R := by positivity
  have hD_im {z : ℂ} (hz : 0 < z.im) : z.im ≤ ‖semicircleStabilityDenom 0 1 z‖ :=
    (by rw [semicircleStabilityDenom_def]; simp
        linarith [im_resolventTransform_semicircleReal_pos hz] :
      z.im ≤ (semicircleStabilityDenom 0 1 z).im).trans
      ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  let Inv (k : ℕ) : Prop := let z : ℂ := ⟨E, η k⟩
    (∀ i j : Fin N, ‖(A - z • 1)⁻¹ i j -
      (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z else 0)‖ ≤
      max (5 * Real.sqrt R + W_bd) Δ_off) ∧
    ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
      resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt R ∧
    (4 * Real.sqrt R < ‖semicircleStabilityDenom 0 1 z‖ →
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i) -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
          2 * R / ‖semicircleStabilityDenom 0 1 z‖)
  have hstep_pt (k : ℕ) (hk : k ≤ K)
      (hΛk : ∀ i j : Fin N, ‖(A - (⟨E, η k⟩ : ℂ) • 1)⁻¹ i j -
        (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) ⟨E, η k⟩
          else 0)‖ ≤ Λ_max)
      (hbr : ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - (⟨E, η k⟩ : ℂ) • 1)⁻¹ i i) -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) ⟨E, η k⟩‖ ≤
          ‖semicircleStabilityDenom 0 1 ⟨E, η k⟩‖ / 2 ∨
        ‖semicircleStabilityDenom 0 1 ⟨E, η k⟩‖ ≤ 4 * Real.sqrt R) : Inv k := by
    set z : ℂ := ⟨E, η k⟩; have hzk : 0 < z.im := hη_min.trans_le (hη_range k hk).1
    obtain ⟨hZ, hoff⟩ := hgood k hk hΛk
    obtain ⟨hw_bd, hres_bd⟩ := norm_diag_sub_avg_and_residual_le_of_schur hN hA hS_sym hc₁ hc₃
      hS_row hS_lo hS_nn hzk hN_alpha hΛ hΛ_small (fun i ↦ by simpa using hΛk i i) hZ
    obtain ⟨hu5, huD⟩ := norm_sub_resolventTransform_semicircleReal_dichotomy hzk hR_nn
      (hres_bd.trans (mul_le_mul_of_nonneg_right
        (norm_resolventTransform_semicircleReal_inv_le hE hzk (hη_range k hk).2) (by positivity)))
      hbr
    refine ⟨fun i j ↦ ?_, hu5, huD⟩
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      exact ((show (A - z • 1)⁻¹ i i -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) z =
        ((A - z • 1)⁻¹ i i - (N : ℂ)⁻¹ * ∑ l : Fin N, (A - z • 1)⁻¹ l l) +
        ((N : ℂ)⁻¹ * ∑ l : Fin N, (A - z • 1)⁻¹ l l -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) z) by ring) ▸
        (norm_add_le _ _).trans (add_le_add (hw_bd i) hu5)).trans
        (by rw [add_comm]; exact le_max_left _ _)
    · rw [ite_eq_right hij, sub_zero]; exact (hoff i j hij).trans (le_max_right _ _)
  have hind : ∀ k ≤ K, Inv k := by
    intro k; induction k with
    | zero =>
      intro hk0; set z₀ : ℂ := ⟨E, η 0⟩
      have htop := norm_inv_sub_smul_one_high_im hA hR_op hA_op hη_top1 (E := E)
      have hΛ0 (i j : Fin N) : ‖(A - z₀ • 1)⁻¹ i j -
          (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₀
            else 0)‖ ≤ Λ_max := by
        simpa [z₀, hη0] using (htop i j).trans htop_Λ
      have hD0 : η_top ≤ ‖semicircleStabilityDenom 0 1 z₀‖ :=
        (by simp [z₀, hη0] : η_top = z₀.im) ▸ hD_im (by simp [z₀, hη0, hη_pos])
      have hu0 : ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z₀ • 1)⁻¹ i i) -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₀‖ ≤
          (R_op + 1) / η_top ^ 2 := by
        have heq : (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z₀ • 1)⁻¹ i i -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₀ =
            (N : ℂ)⁻¹ * ∑ i : Fin N, ((A - z₀ • 1)⁻¹ i i -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₀) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'),
            one_mul]
        rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
        calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((A - z₀ • 1)⁻¹ i i -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₀)‖
            ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(A - z₀ • 1)⁻¹ i i -
              resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₀‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, ((R_op + 1) / η_top ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
                simpa [z₀, hη0] using htop i i) (by positivity)
          _ = (R_op + 1) / η_top ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hNpos.ne']
      exact hstep_pt 0 hk0 hΛ0 (Or.inl (hu0.trans (htop_D.trans (by linarith))))
    | succ k ih =>
      intro hk1; obtain ⟨hΛk, hu5k, hDk⟩ := ih (Nat.le_of_succ_le hk1)
      set z₁ : ℂ := ⟨E, η k⟩; set z₂ : ℂ := ⟨E, η (k + 1)⟩
      have hz₂ : 0 < z₂.im := hη_min.trans_le (hη_range (k + 1) hk1).1
      have hdiff_z : ‖z₂ - z₁‖ ≤ h := (Complex.norm_le_abs_re_add_abs_im (z₂ - z₁)).trans (by
        simp only [Complex.sub_re, Complex.sub_im, z₁, z₂, sub_self, abs_zero, zero_add,
          abs_of_nonpos (sub_nonpos.mpr (hη_dec k hk1).1), neg_sub]; exact (hη_dec k hk1).2)
      have hΛ2 (i j : Fin N) : ‖(A - z₂ • 1)⁻¹ i j -
          (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z₂
            else 0)‖ ≤ Λ_max :=
        ((resolvent_step_transfer hN hA hη_min hh (hη_range k (Nat.le_of_succ_le hk1)).1
          (hη_range (k + 1) hk1).1 hdiff_z (fun a b ↦ (hΛk a b).trans hclose) hu5k).1 i j).trans
          (by linarith)
      refine hstep_pt (k + 1) hk1 hΛ2 ?_
      rcases le_or_gt ‖semicircleStabilityDenom 0 1 z₂‖ (4 * Real.sqrt R) with hsm | hbg
      · exact Or.inr hsm
      · left
        have hD_mono : ‖semicircleStabilityDenom 0 1 z₂‖ ≤ ‖semicircleStabilityDenom 0 1 z₁‖ := by
          rw [show z₂ = (E : ℂ) + (η (k + 1) : ℂ) * Complex.I from
            Complex.ext (by simp [z₂]) (by simp [z₂]),
            show z₁ = (E : ℂ) + (η k : ℂ) * Complex.I from
              Complex.ext (by simp [z₁]) (by simp [z₁])]
          exact tw_norm_scStabDen_mono_im₁ E hz₂ (hη_dec k hk1).1
        have hu1 := (hDk (hbg.trans_le hD_mono)).trans
          (div_le_div_of_nonneg_left (by positivity)
            (norm_semicircleStabilityDenom_pos hz₂) hD_mono)
        have h2R_le : 2 * R / ‖semicircleStabilityDenom 0 1 z₂‖ ≤
            ‖semicircleStabilityDenom 0 1 z₂‖ / 8 := by
          rw [div_le_div_iff₀ (norm_semicircleStabilityDenom_pos hz₂) (by norm_num)]
          have hsq := pow_le_pow_left₀ (by positivity) hbg.le 2
          rw [mul_pow, Real.sq_sqrt hR_nn] at hsq; nlinarith
        have hD2_ge : η_min ≤ ‖semicircleStabilityDenom 0 1 z₂‖ :=
          (hη_range (k + 1) hk1).1.trans (hD_im hz₂)
        exact ((resolvent_step_transfer hN hA hη_min hh
          (hη_range k (Nat.le_of_succ_le hk1)).1 (hη_range (k + 1) hk1).1 hdiff_z hΛk hu1).2).trans
          (by linarith)
  exact fun k hk ↦ ⟨(hind k hk).1, (hind k hk).2.1⟩

private lemma weak_local_law_grid_union_le {N : ℕ} (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {c₁ c₂ c₃ B E₀ η_min η_max η_top h Λ_max r R_op β D : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hB_nn : 0 ≤ B) (hbound : ∀ ω i j, ‖H ω i j‖ ≤ B)
    (hE₀ : 0 ≤ E₀) (hη_min : 0 < η_min) (hη_le : η_min ≤ η_top)
    (hη_top1 : 1 ≤ η_top) (hη_max : η_max ≤ η_top)
    (hh_pos : 0 < h) (hR_op : 0 ≤ R_op) (hr1 : 1 ≤ r)
    (hN_alpha : (c₃ + 2 * min c₁ (1 / 2)) / (N : ℝ) ≤ min c₁ (1 / 2) / 2)
    (hΛ_pos : 0 < Λ_max) (hΛ_small : Λ_max ≤ min c₁ (1 / 2) / 48)
    (hΛ_pt : Λ_max ≤ min (1 / 2) ((E₀ + η_top + 2)⁻¹ / 2))
    (htop_Λ : (R_op + 1) / η_top ^ 2 ≤ Λ_max) (htop_D : (R_op + 1) / η_top ^ 2 ≤ η_top / 2)
    (hstep_Λ : 2 * h / η_min ^ 2 ≤ Λ_max / 2) (hstep_D : 2 * h / η_min ^ 2 ≤ η_min / 4)
    {W_bd R Δ_off : ℝ} (hW_eq : W_bd = (16 / min c₁ (1 / 2)) *
      (weakLocalSchurThreshold N c₂ B η_min r + 2 * c₃ / (N : ℝ)))
    (hR_eq : R = (E₀ + η_top + 2) * (2 * (weakLocalSchurThreshold N c₂ B η_min r + c₃ / (N : ℝ)) +
      4 * (c₃ / (N : ℝ)) * Λ_max + W_bd ^ 2))
    (hDo_eq : Δ_off = 2 * r * (Real.sqrt (c₂ / ((N : ℝ) * η_min)) + B))
    (hclose : max (5 * Real.sqrt R + W_bd) Δ_off ≤ Λ_max / 2)
    (hfinal_le : max (5 * Real.sqrt R + W_bd) Δ_off + 4 * h / η_min ^ 2 ≤ (N : ℝ) ^ (-β))
    (hprob_op : P.real {ω | R_op < ‖H ω‖} ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D))
    (hgrid_small : 16 * (N : ℝ) ^ 2 * ((Nat.ceil (2 * E₀ / h) : ℝ) + 1) *
      ((Nat.ceil ((η_top - η_min) / h) : ℝ) + 1) * Real.exp (-r / 40) ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (-D)) :
    P.real {ω | ¬ ∀ z : ℂ, |z.re| ≤ E₀ → η_min ≤ z.im → z.im ≤ η_max →
      (∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z
          else 0)‖ ≤ (N : ℝ) ^ (-β)) ∧
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i) -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ (-β)} ≤
      (N : ℝ) ^ (-D) := by
  have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨hc₁, hc₁₂, hc₃, hherm, _, hindep, _, _, hrow, hlo, hub⟩ := hW_def
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set Δ := weakLocalSchurThreshold N c₂ B η_min r
  let S : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω, ‖H ω a b‖ ^ 2 ∂P
  have hS_sym (i j : Fin N) : S i j = S j i := integral_congr_ae (ae_of_all P fun ω ↦ by
    dsimp only; rw [← (hherm ω).apply i j, Complex.star_def, Complex.norm_conj])
  have hS_nn (i j : Fin N) : 0 ≤ S i j := integral_nonneg fun _ ↦ sq_nonneg _
  let M_E := Nat.ceil (2 * E₀ / h); let M_η := Nat.ceil ((η_top - η_min) / h)
  let Eg : Fin (M_E + 1) → ℝ := fun a ↦ min E₀ (-E₀ + (a.val : ℝ) * h)
  let ηg : ℕ → ℝ := fun k ↦ max η_min (η_top - (k : ℝ) * h)
  have hEg_bd (a : Fin (M_E + 1)) : |Eg a| ≤ E₀ :=
    abs_le.mpr ⟨le_min (by linarith only [hE₀])
      (by nlinarith only [Nat.cast_nonneg (α := ℝ) a.val, hh_pos]), min_le_left _ _⟩
  have hηg_range (k : ℕ) : η_min ≤ ηg k ∧ ηg k ≤ η_top :=
    ⟨le_max_left _ _, max_le hη_le (by nlinarith only [Nat.cast_nonneg (α := ℝ) k, hh_pos])⟩
  have hηg_dec (k : ℕ) : ηg (k + 1) ≤ ηg k ∧ ηg k - ηg (k + 1) ≤ h := by
    have hstep : η_top - ((k + 1 : ℕ) : ℝ) * h = (η_top - (k : ℝ) * h) - h := by push_cast; ring
    refine ⟨max_le (le_max_left _ _) ((by linarith only [hstep, hh_pos] : _ ≤ _).trans
      (le_max_right _ _)), ?_⟩
    rcases le_total η_min (η_top - (k : ℝ) * h) with h1 | h1
    · rw [show ηg k = η_top - (k : ℝ) * h from max_eq_right h1]
      linarith only [hstep, le_max_right η_min (η_top - ((k + 1 : ℕ) : ℝ) * h)]
    · rw [show ηg k = η_min from max_eq_left h1]
      linarith only [hh_pos, le_max_left η_min (η_top - ((k + 1 : ℕ) : ℝ) * h)]
  have hgrid {L x : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) :
      ∃ k : Fin (Nat.ceil (L / h) + 1), |x - min L ((k.val : ℝ) * h)| ≤ h := by
    let M := Nat.ceil (L / h); let k := min M ⌊x / h⌋₊
    refine ⟨⟨k, Nat.lt_succ_of_le (min_le_left _ _)⟩, ?_⟩
    by_cases hk : ⌊x / h⌋₊ ≤ M
    · have hkeq : k = ⌊x / h⌋₊ := min_eq_right hk
      have h3 := (le_div_iff₀ hh_pos).mp (hkeq ▸ Nat.floor_le (div_nonneg hx0 hh_pos.le))
      have h4 := (div_lt_iff₀ hh_pos).mp (hkeq ▸ Nat.lt_floor_add_one (x / h))
      rw [min_eq_right (h3.trans hxL), abs_of_nonneg (by linarith only [h3])]; linarith only [h4]
    · have hkeq : k = M := min_eq_left (le_of_not_ge hk)
      have hM : L / h ≤ (M : ℝ) := Nat.le_ceil _
      have h1 : (M : ℝ) ≤ x / h := le_trans (by exact_mod_cast (le_of_not_ge hk))
        (Nat.floor_le (div_nonneg hx0 hh_pos.le))
      have hEq : x = L := le_antisymm hxL
        (by linarith only [(div_le_div_iff_of_pos_right hh_pos).mp (hM.trans h1)])
      have hge : L ≤ ((⟨k, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (M + 1)).val : ℝ) * h := by
        dsimp only; rw [hkeq]; exact (div_le_iff₀ hh_pos).mp hM
      rw [min_eq_left hge, hEq, sub_self, abs_zero]; exact hh_pos.le
  let BadOp : Set Ω := {ω | R_op < ‖H ω‖}
  let BadPt (p : Fin (M_E + 1) × Fin (M_η + 1)) : Set Ω :=
    let z : ℂ := ⟨Eg p.1, ηg p.2.val⟩
    let Δ_oz : ℝ := 2 * r * (Real.sqrt (c₂ / ((N : ℝ) * z.im)) + B)
    {ω | (∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j -
          (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z
            else 0)‖ ≤ Λ_max) ∧
        ((∃ i : Fin N, weakLocalSchurThreshold N c₂ B z.im r < ‖goeWignerSchurError (H ω) S z i‖) ∨
          (∃ i j : Fin N, i ≠ j ∧ Δ_oz < ‖(H ω - z • 1)⁻¹ i j‖))}
  have hsub : {ω | ¬ ∀ z : ℂ, |z.re| ≤ E₀ → η_min ≤ z.im → z.im ≤ η_max →
      (∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z
          else 0)‖ ≤ (N : ℝ) ^ (-β)) ∧
      ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i) -
        resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ (-β)} ⊆
      BadOp ∪ ⋃ p, BadPt p := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, BadOp, Set.mem_ofPred_eq,
      not_lt] at hnot
    obtain ⟨hop, hpt⟩ := hnot
    apply hω; intro z hre hz_lo hz_hi_max
    have hz_hi : z.im ≤ η_top := hz_hi_max.trans hη_max
    obtain ⟨a, ha⟩ := hgrid (L := 2 * E₀) (x := z.re + E₀)
      (by linarith only [(abs_le.mp hre).1]) (by linarith only [(abs_le.mp hre).2])
    obtain ⟨b, hb⟩ := hgrid (L := η_top - η_min) (x := η_top - z.im)
      (by linarith only [hz_hi]) (by linarith only [hz_lo])
    have ha' : |z.re - Eg a| ≤ h := by
      rwa [show z.re - Eg a = z.re + E₀ - min (2 * E₀) ((a.val : ℝ) * h) by
        dsimp only [Eg]; rcases le_total (2 * E₀) ((a.val : ℝ) * h) with h1 | h1 <;>
          [rw [min_eq_left h1, min_eq_left (by linarith only [h1])];
           rw [min_eq_right h1, min_eq_right (by linarith only [h1])]] <;> ring]
    have hb' : |z.im - ηg b.val| ≤ h := by
      rw [show z.im - ηg b.val = -(η_top - z.im - min (η_top - η_min) ((b.val : ℝ) * h)) by
        dsimp only [ηg]; rcases le_total (η_top - η_min) ((b.val : ℝ) * h) with h1 | h1 <;>
          [rw [min_eq_left h1, max_eq_left (by linarith only [h1])];
           rw [min_eq_right h1, max_eq_right (by linarith only [h1])]] <;> ring, abs_neg]; exact hb
    have hΔ_nn : 0 ≤ Δ := by
      rw [show Δ = weakLocalSchurThreshold N c₂ B η_min r from rfl, weakLocalSchurThreshold_def]
      positivity
    have hboot := vertical_bootstrap_of_opNorm hN (hherm ω) hS_sym hc₁ hc₃ hrow hlo hS_nn
      hE₀ hη_min hη_le hη_top1 hh_pos.le hR_op hop hN_alpha hΛ_pos.le hΛ_small hΔ_nn htop_Λ htop_D
      hstep_Λ hstep_D (hEg_bd a) (by simp [ηg, hη_le]) (fun k _ ↦ hηg_range k)
      (fun k _ ↦ hηg_dec k) (by simpa only [← hW_eq, ← hR_eq] using hclose)
      (fun k hk hΛk ↦ by
        have hok := hpt (a, ⟨k, Nat.lt_succ_of_le hk⟩)
        simp only [BadPt, Set.mem_ofPred_eq, not_and, not_or, not_exists, not_lt] at hok
        obtain ⟨h1, h2⟩ := hok hΛk
        have hΔle : weakLocalSchurThreshold N c₂ B (ηg k) r ≤ Δ := by
          have := (hηg_range k).1
          rw [show Δ = weakLocalSchurThreshold N c₂ B η_min r from rfl,
            weakLocalSchurThreshold_def, weakLocalSchurThreshold_def]; gcongr
        have hΔole : 2 * r * (Real.sqrt (c₂ / ((N : ℝ) * ηg k)) + B) ≤ Δ_off := by
          have := (hηg_range k).1; rw [hDo_eq]; gcongr
        exact ⟨fun i ↦ (h1 i).trans hΔle, fun i j hij ↦ (h2 i j hij).trans hΔole⟩)
      b.val (Nat.le_of_lt_succ b.isLt)
    have hdiff : ‖z - (⟨Eg a, ηg b.val⟩ : ℂ)‖ ≤ 2 * h :=
      (Complex.norm_le_abs_re_add_abs_im _).trans
        (by simp only [Complex.sub_re, Complex.sub_im]; linarith only [ha', hb'])
    have htr := resolvent_step_transfer hN (hherm ω) hη_min (by positivity : 0 ≤ 2 * h)
      (hηg_range b.val).1 hz_lo hdiff (by simpa only [← hW_eq, ← hR_eq] using hboot.1)
      (by simpa only [← hW_eq, ← hR_eq] using hboot.2)
    rw [show 2 * (2 * h) / η_min ^ 2 = 4 * h / η_min ^ 2 by ring] at htr
    refine ⟨fun i j ↦ (htr.1 i j).trans hfinal_le, (htr.2).trans ?_⟩
    have hW_nn : 0 ≤ W_bd := by
      rw [hW_eq]; have hα0 : 0 < min c₁ (1 / 2) := lt_min hc₁ (by norm_num); positivity
    exact (add_le_add ((by linarith only [hW_nn] : 5 * Real.sqrt R ≤ 5 * Real.sqrt R + W_bd).trans
      (le_max_left _ _)) le_rfl).trans hfinal_le
  have hprob_grid : P.real (⋃ p, BadPt p) ≤
      16 * (N : ℝ) ^ 2 * ((M_E : ℝ) + 1) * ((M_η : ℝ) + 1) * Real.exp (-r / 40) := by
    refine ((measureReal_iUnion_fintype_le BadPt).trans (Finset.sum_le_sum fun p _ ↦
      measureReal_weak_local_law_point_bad_le hN hW hreal hB_nn hbound hΛ_pt hr1
        (hEg_bd p.1) (hη_min.trans_le (hηg_range p.2.val).1) (hηg_range p.2.val).2)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)
  refine ((measureReal_mono hsub).trans (measureReal_union_le BadOp (⋃ p, BadPt p))).trans ?_
  have h1 := hprob_grid.trans hgrid_small; linarith only [hprob_op, h1]

private lemma weak_local_law_grid_prob_small {N : ℕ} (hN1 : (1 : ℝ) ≤ N) {E₀ η_min η_top D : ℝ}
    (hE₀ : 0 ≤ E₀) (hη_min : 0 < η_min) (hη_le : η_min ≤ η_top)
    (hpref : 32 * (2 * E₀ + 2) * (η_top + 2) ≤ (N : ℝ)) :
    let h : ℝ := (N : ℝ) ^ (-(3 : ℝ)); let r : ℝ := 40 * (D + 14) * Real.log (N : ℝ)
    16 * (N : ℝ) ^ 2 * ((Nat.ceil (2 * E₀ / h) : ℝ) + 1) *
      ((Nat.ceil ((η_top - η_min) / h) : ℝ) + 1) * Real.exp (-r / 40) ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (-D) := by
  intro h r; have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hNpos _
  have hhinv : h⁻¹ = (N : ℝ) ^ (3 : ℝ) := by dsimp only [h]; rw [← Real.rpow_neg hNpos.le, neg_neg]
  have hN3_ge : (1 : ℝ) ≤ (N : ℝ) ^ (3 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hME : (Nat.ceil (2 * E₀ / h) : ℝ) + 1 ≤ (2 * E₀ + 2) * (N : ℝ) ^ (3 : ℝ) := by
    have hc : (Nat.ceil (2 * E₀ / h) : ℝ) ≤ 2 * E₀ / h + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have heq : 2 * E₀ / h = 2 * E₀ * (N : ℝ) ^ (3 : ℝ) := by rw [div_eq_mul_inv, hhinv]
    linarith only [hc, heq, hN3_ge]
  have hMη : (Nat.ceil ((η_top - η_min) / h) : ℝ) + 1 ≤ (η_top + 2) * (N : ℝ) ^ (3 : ℝ) := by
    have hc : (Nat.ceil ((η_top - η_min) / h) : ℝ) ≤ (η_top - η_min) / h + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (by linarith only [hη_le]) hh_pos.le)).le
    have hsub : (η_top - η_min) * (N : ℝ) ^ (3 : ℝ) ≤ η_top * (N : ℝ) ^ (3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hη_min]) (by positivity)
    linarith only [hc, show (η_top - η_min) / h = (η_top - η_min) * (N : ℝ) ^ (3 : ℝ) by
      rw [div_eq_mul_inv, hhinv], hsub, hN3_ge]
  have hexp : Real.exp (-r / 40) = (N : ℝ) ^ (-(D + 14)) := by
    dsimp only [r]; rw [show -(40 * (D + 14) * Real.log (N : ℝ)) / 40 = -(D + 14) * Real.log (N : ℝ)
      by ring, Real.rpow_def_of_pos hNpos, mul_comm]
  rw [hexp]
  have hprod : 16 * (N : ℝ) ^ 2 * ((Nat.ceil (2 * E₀ / h) : ℝ) + 1) *
      ((Nat.ceil ((η_top - η_min) / h) : ℝ) + 1) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (9 : ℝ) := by
    have h1 : 16 * (N : ℝ) ^ 2 * ((Nat.ceil (2 * E₀ / h) : ℝ) + 1) *
        ((Nat.ceil ((η_top - η_min) / h) : ℝ) + 1) ≤ 16 * (N : ℝ) ^ 2 *
          ((2 * E₀ + 2) * (N : ℝ) ^ (3 : ℝ)) * ((η_top + 2) * (N : ℝ) ^ (3 : ℝ)) := by gcongr
    have h2 : (N : ℝ) ^ 2 * (N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ (8 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1
      norm_num
    have h3 : (N : ℝ) * (N : ℝ) ^ (8 : ℝ) = (N : ℝ) ^ (9 : ℝ) := by
      rw [show (9 : ℝ) = 1 + 8 by norm_num, Real.rpow_add hNpos, Real.rpow_one]
    calc 16 * (N : ℝ) ^ 2 * ((Nat.ceil (2 * E₀ / h) : ℝ) + 1) *
          ((Nat.ceil ((η_top - η_min) / h) : ℝ) + 1)
        ≤ (1 / 2 : ℝ) * (32 * (2 * E₀ + 2) * (η_top + 2)) *
            ((N : ℝ) ^ 2 * (N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (3 : ℝ)) := by linarith only [h1]
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) * (N : ℝ) ^ (8 : ℝ) := by rw [h2]; gcongr
      _ = (1 / 2 : ℝ) * (N : ℝ) ^ (9 : ℝ) := by rw [mul_assoc, h3]
  calc 16 * (N : ℝ) ^ 2 * ((Nat.ceil (2 * E₀ / h) : ℝ) + 1) *
        ((Nat.ceil ((η_top - η_min) / h) : ℝ) + 1) * (N : ℝ) ^ (-(D + 14))
      ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (9 : ℝ) * (N : ℝ) ^ (-(D + 14)) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = (1 / 2 : ℝ) * (N : ℝ) ^ (-(D + 5)) := by
        rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
    _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [])) (by norm_num)
/-- **Uniform Weak Local Semicircle Law for bounded real symmetric asymptotic Wigner matrices**:
for any `0 < c₁ ≤ c₂`, `0 ≤ c₃`, `0 < φ < 1/2`, `0 < B₀`, `0 ≤ E₀`, `0 ≤ γ < 1`, `η_max`, `0 < D`,
letting `β := min ((1 - γ) / 8) (φ / 4)`, there exists `N₀` such that for all `N ≥ N₀` and any real
symmetric asymptotic Wigner matrix `(H, P)` with pointwise entry bound `‖H ω i j‖ ≤ B₀ * N^(-φ)`,
the entrywise and averaged weak local semicircle law with tolerance `N^(-β)` holds uniformly on
`|z.re| ≤ E₀`, `N^(-γ) ≤ z.im ≤ η_max` outside an event of probability at most `N^(-D)`. -/
public theorem weak_local_semicircle_law_of_opNorm {c₁ c₂ c₃ φ B₀ E₀ γ η_max D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2)
    (hB₀ : 0 < B₀) (hE₀ : 0 ≤ E₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hD : 0 < D) :
    let β : ℝ := min ((1 - γ) / 8) (φ / 4)
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ},
        IsAsymptoticWignerMatrix H P c₁ c₂ c₃ → IsRealSymmetricEnsemble H →
        (∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B₀ * (N : ℝ) ^ (-φ)) →
        P.real {ω | ¬ ∀ z : ℂ, |z.re| ≤ E₀ → (N : ℝ) ^ (-γ) ≤ z.im → z.im ≤ η_max →
          (∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j -
            (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z
              else 0)‖ ≤ (N : ℝ) ^ (-β)) ∧
          ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i) -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
              (N : ℝ) ^ (-β)} ≤ (N : ℝ) ^ (-D) := by
  intro β; have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hβ_pos : 0 < β := lt_min (by linarith only [hγ1]) (by positivity)
  have hβ1 : β ≤ (1 - γ) / 8 := min_le_left _ _; have hβ2 : β ≤ φ / 4 := min_le_right _ _
  set α : ℝ := min c₁ (1 / 2); have hα_pos : 0 < α := lt_min hc₁ (by norm_num)
  set R_op : ℝ := 8 * Real.sqrt c₂; have hR_op : 0 ≤ R_op := by positivity
  set η_top : ℝ := max (max η_max 1) (max (E₀ + 2) (max (48 * (R_op + 1) / α) (4 * (R_op + 1))))
  have hη_max : η_max ≤ η_top := (le_max_left _ _).trans (le_max_left _ _)
  have hη_top1 : 1 ≤ η_top := (le_max_right _ _).trans (le_max_left _ _)
  have hη_top_E : E₀ + 2 ≤ η_top := (le_max_left _ _).trans (le_max_right _ _)
  have hη_top_α : 48 * (R_op + 1) / α ≤ η_top :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hη_top_R : 4 * (R_op + 1) ≤ η_top :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set Λ_max : ℝ := min (α / 48) ((E₀ + η_top + 2)⁻¹ / 2)
  have hΛ_pos : 0 < Λ_max := lt_min (by positivity) (by positivity)
  have hΛ_small : Λ_max ≤ α / 48 := min_le_left _ _
  have hΛ_pt : Λ_max ≤ min (1 / 2) ((E₀ + η_top + 2)⁻¹ / 2) :=
    le_min (hΛ_small.trans (by linarith [min_le_right c₁ (1 / 2)])) (min_le_right _ _)
  have htop_Λ : (R_op + 1) / η_top ^ 2 ≤ Λ_max := by
    refine le_min ?_ ?_
    · rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by norm_num : (0 : ℝ) < 48)]
      have h1 := (div_le_iff₀ hα_pos).mp hη_top_α
      nlinarith [mul_nonneg hα_pos.le (by linarith : (0 : ℝ) ≤ η_top)]
    · rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) zero_lt_two, mul_comm _ (η_top ^ 2),
        le_mul_inv_iff₀ (by linarith : 0 < E₀ + η_top + 2)]; nlinarith
  have htop_D : (R_op + 1) / η_top ^ 2 ≤ η_top / 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) zero_lt_two]; nlinarith
  obtain ⟨N_op, hN_op⟩ := measureReal_l2_opNorm_gt_le hc₂ (t := 8 * Real.sqrt c₂)
    (by linarith [Real.sqrt_pos.mpr hc₂]) hφ0 hB₀.le (show 0 < D + 1 by linarith)
  let r_fn : ℝ → ℝ := fun x ↦ 40 * (D + 14) * Real.log x; set q : ℝ := min ((1 - γ) / 2) φ
  have hq1 : q ≤ (1 - γ) / 2 := min_le_left _ _; have hq2 : q ≤ φ := min_le_right _ _
  have hgap1 : 0 < q - 3 * β := by
    rcases le_total ((1 - γ) / 8) (φ / 4) with h | h
    · have hb : β = (1 - γ) / 8 := min_eq_left h
      rw [hb]; exact sub_pos.mpr (lt_min (by linarith only [hγ1]) (by linarith only [h, hγ1]))
    · have hb : β = φ / 4 := min_eq_right h
      rw [hb]; exact sub_pos.mpr (lt_min (by linarith only [h, hφ0]) (by linarith only [hφ0]))
  let C_schur : ℝ := B₀ + 2 * c₂ + c₂ + (B₀ * Real.sqrt c₂ + B₀ ^ 2) + 12 * c₂ * Real.sqrt 3 +
    8 * B₀ * (3 * Real.sqrt c₂ + Real.sqrt (6 * c₂)) + 18 * B₀ ^ 2 + 2 * c₃ +
    2 * (Real.sqrt c₂ + B₀) + 1
  let C_R : ℝ := (E₀ + η_top + 2) * (2 * C_schur + 4 * c₃ * Λ_max + ((16 / α) * C_schur) ^ 2)
  have hCs_pos : 0 < C_schur := by positivity
  have hCR_pos : 0 < C_R := by positivity
  let C_big : ℝ := max (2 / Λ_max) (max (10 * Real.sqrt C_R + (16 / α) * C_schur + C_schur + 10)
    (max (32 * (2 * E₀ + 2) * (η_top + 2) + 4) (4 * (c₃ + 2 * α) / α + 16 / Λ_max + 16)))
  have hlog_ev := eventually_log_le_rpow (α := (q - 3 * β) / 4) (C := 40 * (D + 14))
    (by positivity) (by positivity)
  have hC1_ev := (tendsto_rpow_atTop (show 0 < β / 2 by positivity)).eventually_ge_atTop (C_big + 1)
  have hstep8_ev :=
    (tendsto_rpow_atTop (show 0 < 3 - 3 * γ by linarith only [hγ1])).eventually_ge_atTop (8 : ℝ)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((hlog_ev.and hC1_ev).and (hstep8_ev.and (Filter.eventually_ge_atTop (max 3 (Real.exp 1)))))
  refine ⟨max N_op (max 3 (Nat.ceil X₀)), fun {N} hN {Ω} _ {P} {H} hW hreal hbound ↦ ?_⟩
  have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨_, _, _, hherm, _, hindep, _, _, hrow, hlo, hub⟩ := hW_def
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hN_op' : N_op ≤ N := (le_max_left _ _).trans hN
  have hN3_nat : 3 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos_nat
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hNpos_nat
  have hNX : X₀ ≤ (N : ℝ) := (Nat.le_ceil X₀).trans
    (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  obtain ⟨⟨hlogN, hC1N⟩, ⟨hstep8N, hN3e⟩⟩ := hX₀ (N : ℝ) hNX
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN3e
  have hCbig_le : C_big ≤ (N : ℝ) ^ (β / 2) := by linarith only [hC1N]
  have hpow_mono {a b : ℝ} (hab : a ≤ b) : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hN1 hab
  set η_min : ℝ := (N : ℝ) ^ (-γ); set B : ℝ := B₀ * (N : ℝ) ^ (-φ)
  set r : ℝ := r_fn (N : ℝ); set h : ℝ := (N : ℝ) ^ (-(3 : ℝ))
  have hη_min : 0 < η_min := Real.rpow_pos_of_pos hNpos _
  have hη_le : η_min ≤ η_top :=
    (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [hγ0])).trans hη_top1
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hNpos _; have hB_nn : 0 ≤ B := by positivity
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hN3e)
  have hr1 : 1 ≤ r := by
    dsimp only [r, r_fn]; exact one_le_mul_of_one_le_of_one_le (by linarith only [hD]) hlog1
  have hinv_Nη : ((N : ℝ) * η_min)⁻¹ = (N : ℝ) ^ (-(1 - γ)) := by
    dsimp only [η_min]
    rw [show (N : ℝ) * (N : ℝ) ^ (-γ) = (N : ℝ) ^ ((1 : ℝ) + -γ) by
      rw [Real.rpow_add hNpos, Real.rpow_one], ← Real.rpow_neg hNpos.le]; congr 1
  have hsqrt_Nη : Real.sqrt (1 / ((N : ℝ) * η_min)) = (N : ℝ) ^ (-(1 - γ) / 2) := by
    rw [one_div, hinv_Nη, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; ring
  have h2h_eq : 2 * h / η_min ^ 2 = 2 * (N : ℝ) ^ (-(3 - 2 * γ)) := by
    dsimp only [h, η_min]
    rw [div_eq_mul_inv, ← Real.rpow_natCast ((N : ℝ) ^ (-γ)) 2,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_neg hNpos.le, mul_assoc, ← Real.rpow_add hNpos]
    congr 2; push_cast; ring
  have hN_ge_Cbig : C_big ≤ (N : ℝ) := hCbig_le.trans
    (by simpa [Real.rpow_one] using hpow_mono (by linarith only [hβ1, hγ0] : β / 2 ≤ 1))
  have h4part_le : 4 * (c₃ + 2 * α) / α + 16 / Λ_max + 16 ≤ C_big :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hstep_D : 2 * h / η_min ^ 2 ≤ η_min / 4 := by
    rw [h2h_eq]; dsimp only [η_min]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4),
      show 2 * (N : ℝ) ^ (-(3 - 2 * γ)) * 4 = 8 * (N : ℝ) ^ (-(3 - 2 * γ)) by ring,
      show (N : ℝ) ^ (-γ) = (N : ℝ) ^ (3 - 3 * γ) * (N : ℝ) ^ (-(3 - 2 * γ)) by
        rw [← Real.rpow_add hNpos]; congr 1; ring]
    exact mul_le_mul_of_nonneg_right hstep8N (by positivity)
  have hstep_Λ : 2 * h / η_min ^ 2 ≤ Λ_max / 2 := by
    rw [h2h_eq]
    have ha : 0 ≤ 4 * (c₃ + 2 * α) / α := by positivity
    have h1 : 4 / Λ_max ≤ (N : ℝ) ^ (3 - 2 * γ) := by
      have h16 : 16 / Λ_max ≤ C_big := by linarith only [h4part_le, ha]
      have h2 : 4 / Λ_max ≤ 16 / Λ_max := div_le_div_of_nonneg_right (by norm_num) hΛ_pos.le
      exact ((h2.trans h16).trans hN_ge_Cbig).trans
        (by simpa [Real.rpow_one] using hpow_mono (by linarith only [hγ1] : (1 : ℝ) ≤ 3 - 2 * γ))
    rw [le_div_iff₀ zero_lt_two, Real.rpow_neg hNpos.le,
      show 2 * ((N : ℝ) ^ (3 - 2 * γ))⁻¹ * 2 = 4 / (N : ℝ) ^ (3 - 2 * γ) by ring,
      div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]
    have h3 := (div_le_iff₀ hΛ_pos).mp h1; linarith only [h3]
  have hN_alpha : (c₃ + 2 * α) / (N : ℝ) ≤ α / 2 := by
    have hb : 0 ≤ 16 / Λ_max := by positivity
    have h1 : 4 * (c₃ + 2 * α) / α ≤ C_big := by linarith only [h4part_le, hb]
    have h3 := (div_le_iff₀ hα_pos).mp (h1.trans hN_ge_Cbig)
    rw [mul_comm (N : ℝ) α] at h3; rw [div_le_div_iff₀ hNpos zero_lt_two]
    linarith only [h3, hc₃, hα_pos]
  have hpow_q (a : ℝ) (ha : q ≤ a) : (N : ℝ) ^ (-a) ≤ (N : ℝ) ^ (-q) := hpow_mono (neg_le_neg ha)
  have hr_le_r2 : r ≤ r ^ 2 := by nlinarith only [hr1]
  have hr32_le_r2 : r ^ ((3 : ℝ) / 2) ≤ r ^ 2 := by
    simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : (3 : ℝ) / 2 ≤ 2)
  have h1_le_r2 : 1 ≤ r ^ 2 := by nlinarith only [hr1]
  have hmul_r2 {x : ℝ} (hx : 0 ≤ x) : x ≤ x * r ^ 2 := le_mul_of_one_le_right hx h1_le_r2
  have hB_le : B ≤ B₀ * (N : ℝ) ^ (-q) := mul_le_mul_of_nonneg_left (hpow_q φ hq2) hB₀.le
  have hB2_le : B ^ 2 ≤ B₀ ^ 2 * (N : ℝ) ^ (-q) := by
    dsimp only [B]; rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-φ)) 2, ← Real.rpow_mul hNpos.le,
      show -φ * (2 : ℕ) = -(2 * φ) by push_cast; ring]
    exact mul_le_mul_of_nonneg_left (hpow_q (2 * φ) (by linarith only [hq2, hφ0])) (sq_nonneg B₀)
  have hN_inv_le : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-q) := by
    rw [← Real.rpow_neg_one]; exact hpow_q 1 (by linarith only [hq1, hγ0])
  have hNη_inv_le : ((N : ℝ) * η_min)⁻¹ ≤ (N : ℝ) ^ (-q) := by
    rw [hinv_Nη]; exact hpow_q (1 - γ) (by linarith only [hq1, hγ1])
  set Δ := weakLocalSchurThreshold N c₂ B η_min r
  set Δ_off := 2 * r * (Real.sqrt (c₂ / ((N : ℝ) * η_min)) + B)
  have hΔ_nn : 0 ≤ Δ := by
    rw [show Δ = weakLocalSchurThreshold N c₂ B η_min r from rfl, weakLocalSchurThreshold_def]
    positivity
  have hr2_q_le : r ^ 2 * (N : ℝ) ^ (-q) ≤ (N : ℝ) ^ (-3 * β) := by
    have h1 : r ^ 2 ≤ (N : ℝ) ^ ((q - 3 * β) / 2) := by
      have := pow_le_pow_left₀ (by positivity) hlogN 2
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((q - 3 * β) / 4)) 2, ← Real.rpow_mul hNpos.le] at this
      exact this.trans_eq (by congr 1; push_cast; ring)
    calc r ^ 2 * (N : ℝ) ^ (-q) ≤ (N : ℝ) ^ ((q - 3 * β) / 2) * (N : ℝ) ^ (-q) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (N : ℝ) ^ (-(q + 3 * β) / 2) := by rw [← Real.rpow_add hNpos]; congr 1; ring
      _ ≤ (N : ℝ) ^ (-3 * β) := hpow_mono (by linarith only [hgap1])
  have hΔ_plus_le : Δ + 2 * c₃ / (N : ℝ) ≤ C_schur * (N : ℝ) ^ (-3 * β) := by
    have hΔr : Δ + 2 * c₃ / (N : ℝ) ≤ C_schur * r ^ 2 * (N : ℝ) ^ (-q) := by
      rw [show Δ = weakLocalSchurThreshold N c₂ B η_min r from rfl, weakLocalSchurThreshold_def]
      have hsq1 : Real.sqrt (3 * (N : ℝ) / η_min) / (N : ℝ) =
          Real.sqrt 3 * (N : ℝ) ^ (-(1 - γ) / 2) := by
        have h1 : Real.sqrt (3 * (N : ℝ) / η_min) = Real.sqrt 3 * Real.sqrt ((N : ℝ) / η_min) := by
          rw [mul_div_assoc, Real.sqrt_mul (by norm_num)]
        have h2 : (N : ℝ) / η_min = (N : ℝ) ^ (1 + γ) := by
          dsimp only [η_min]; rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le, neg_neg,
            show (N : ℝ) * (N : ℝ) ^ γ = (N : ℝ) ^ ((1 : ℝ) + γ) by
              rw [Real.rpow_add hNpos, Real.rpow_one]]
        have h3 : Real.sqrt ((N : ℝ) ^ (1 + γ)) = (N : ℝ) ^ ((1 + γ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; ring
        rw [h1, h2, h3, mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]
        congr 2; ring
      have hsq2 : Real.sqrt ((c₂ / (N : ℝ)) * (6 / η_min)) ≤ Real.sqrt (6 * c₂) := by
        refine Real.sqrt_le_sqrt ?_
        rw [show (c₂ / (N : ℝ)) * (6 / η_min) = 6 * c₂ * ((N : ℝ) * η_min)⁻¹ by
          field_simp [hNpos.ne', hη_min.ne'], hinv_Nη]
        exact mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [hγ1]))
      have t1 : B ≤ B₀ * r ^ 2 * (N : ℝ) ^ (-q) :=
        (hB_le.trans (hmul_r2 (by positivity))).trans_eq (by ring)
      have t2 : 2 * (c₂ / (N : ℝ)) ≤ 2 * c₂ * r ^ 2 * (N : ℝ) ^ (-q) := by
        rw [div_eq_mul_inv]; exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          hN_inv_le hc₂.le) (by norm_num : (0 : ℝ) ≤ 2)).trans (hmul_r2 (by positivity))).trans_eq
          (by ring)
      have t3 : c₂ / ((N : ℝ) * η_min) ≤ c₂ * r ^ 2 * (N : ℝ) ^ (-q) := by
        rw [div_eq_mul_inv]; exact ((mul_le_mul_of_nonneg_left hNη_inv_le hc₂.le).trans
          (hmul_r2 (by positivity))).trans_eq (by ring)
      have t4 : r * (B * Real.sqrt c₂ + B ^ 2) ≤
          (B₀ * Real.sqrt c₂ + B₀ ^ 2) * r ^ 2 * (N : ℝ) ^ (-q) := by
        have hsum : B * Real.sqrt c₂ + B ^ 2 ≤ (B₀ * Real.sqrt c₂ + B₀ ^ 2) * (N : ℝ) ^ (-q) := by
          linarith only [mul_le_mul_of_nonneg_right hB_le (Real.sqrt_nonneg c₂), hB2_le]
        exact (mul_le_mul hr_le_r2 hsum (by positivity) (by positivity)).trans_eq (by ring)
      have t5 : 12 * r * (c₂ / (N : ℝ)) * Real.sqrt (3 * (N : ℝ) / η_min) ≤
          12 * c₂ * Real.sqrt 3 * r ^ 2 * (N : ℝ) ^ (-q) := by
        rw [show 12 * r * (c₂ / (N : ℝ)) * Real.sqrt (3 * (N : ℝ) / η_min) =
          12 * c₂ * r * (Real.sqrt (3 * (N : ℝ) / η_min) / (N : ℝ)) by ring, hsq1, neg_div]
        have hq_half := hpow_q ((1 - γ) / 2) hq1
        calc 12 * c₂ * r * (Real.sqrt 3 * (N : ℝ) ^ (-((1 - γ) / 2)))
            ≤ 12 * c₂ * r ^ 2 * (Real.sqrt 3 * (N : ℝ) ^ (-q)) := by gcongr
          _ = _ := by ring
      have t6 : 8 * r ^ ((3 : ℝ) / 2) * B *
          (3 * Real.sqrt c₂ + Real.sqrt ((c₂ / (N : ℝ)) * (6 / η_min))) ≤
          8 * B₀ * (3 * Real.sqrt c₂ + Real.sqrt (6 * c₂)) * r ^ 2 * (N : ℝ) ^ (-q) := by
        calc 8 * r ^ ((3 : ℝ) / 2) * B *
              (3 * Real.sqrt c₂ + Real.sqrt ((c₂ / (N : ℝ)) * (6 / η_min)))
            ≤ 8 * r ^ 2 * (B₀ * (N : ℝ) ^ (-q)) *
              (3 * Real.sqrt c₂ + Real.sqrt (6 * c₂)) := by gcongr
          _ = _ := by ring
      have t7 : 18 * r ^ 2 * B ^ 2 ≤ 18 * B₀ ^ 2 * r ^ 2 * (N : ℝ) ^ (-q) := by
        calc 18 * r ^ 2 * B ^ 2 ≤ 18 * r ^ 2 * (B₀ ^ 2 * (N : ℝ) ^ (-q)) := by gcongr
          _ = _ := by ring
      have t8 : 2 * c₃ / (N : ℝ) ≤ 2 * c₃ * r ^ 2 * (N : ℝ) ^ (-q) := by
        rw [div_eq_mul_inv]; exact ((mul_le_mul_of_nonneg_left hN_inv_le
          (by positivity : 0 ≤ 2 * c₃)).trans (hmul_r2 (by positivity))).trans_eq (by ring)
      have hrest : (0 : ℝ) ≤ (2 * (Real.sqrt c₂ + B₀) + 1) * r ^ 2 * (N : ℝ) ^ (-q) := by positivity
      dsimp only [C_schur]; linarith only [t1, t2, t3, t4, t5, t6, t7, t8, hrest]
    exact hΔr.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr2_q_le hCs_pos.le)
  have hΔoff_bd : Δ_off ≤ C_schur * (N : ℝ) ^ (-3 * β) := by
    have h1 : Real.sqrt (c₂ / ((N : ℝ) * η_min)) ≤ Real.sqrt c₂ * (N : ℝ) ^ (-q) := by
      rw [div_eq_mul_inv, Real.sqrt_mul hc₂.le, ← one_div, hsqrt_Nη, neg_div]
      exact mul_le_mul_of_nonneg_left (hpow_q ((1 - γ) / 2) hq1) (Real.sqrt_nonneg _)
    have h2 : Δ_off ≤ 2 * (Real.sqrt c₂ + B₀) * r ^ 2 * (N : ℝ) ^ (-q) := by
      dsimp only [Δ_off]; calc 2 * r * (Real.sqrt (c₂ / ((N : ℝ) * η_min)) + B)
          ≤ 2 * r ^ 2 * (Real.sqrt c₂ * (N : ℝ) ^ (-q) + B₀ * (N : ℝ) ^ (-q)) := by gcongr
        _ = _ := by ring
    have h3 : 2 * (Real.sqrt c₂ + B₀) ≤ C_schur := by
      have hpos : (0 : ℝ) ≤ B₀ + 2 * c₂ + c₂ + (B₀ * Real.sqrt c₂ + B₀ ^ 2) +
          12 * c₂ * Real.sqrt 3 + 8 * B₀ * (3 * Real.sqrt c₂ + Real.sqrt (6 * c₂)) + 18 * B₀ ^ 2 +
          2 * c₃ + 1 := by positivity
      dsimp only [C_schur]; linarith only [hpos]
    calc Δ_off ≤ C_schur * (r ^ 2 * (N : ℝ) ^ (-q)) :=
          h2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h3 (by positivity))
      _ ≤ C_schur * (N : ℝ) ^ (-3 * β) := mul_le_mul_of_nonneg_left hr2_q_le hCs_pos.le
  set W_bd := (16 / α) * (Δ + 2 * c₃ / (N : ℝ))
  set R := (E₀ + η_top + 2) * (2 * (Δ + c₃ / (N : ℝ)) + 4 * (c₃ / (N : ℝ)) * Λ_max + W_bd ^ 2)
  have hW_nn : 0 ≤ W_bd := by dsimp only [W_bd]; positivity
  have hW_le : W_bd ≤ (16 / α) * C_schur * (N : ℝ) ^ (-3 * β) := by
    dsimp only [W_bd]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΔ_plus_le (by positivity)
  have hR_le : R ≤ C_R * (N : ℝ) ^ (-3 * β) := by
    have h1 : Δ + c₃ / (N : ℝ) ≤ C_schur * (N : ℝ) ^ (-3 * β) := by
      have hc : c₃ / (N : ℝ) ≤ 2 * c₃ / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hc₃]) hNpos.le
      linarith only [hΔ_plus_le, hc]
    have h2 : c₃ / (N : ℝ) ≤ c₃ * (N : ℝ) ^ (-3 * β) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left
        (hN_inv_le.trans ((le_mul_of_one_le_left (by positivity) h1_le_r2).trans hr2_q_le)) hc₃
    have h3 : W_bd ^ 2 ≤ ((16 / α) * C_schur) ^ 2 * (N : ℝ) ^ (-3 * β) := by
      calc W_bd ^ 2 ≤ ((16 / α) * C_schur * (N : ℝ) ^ (-3 * β)) ^ 2 :=
            pow_le_pow_left₀ hW_nn hW_le 2
        _ = ((16 / α) * C_schur) ^ 2 * ((N : ℝ) ^ (-3 * β)) ^ 2 := mul_pow _ _ 2
        _ = ((16 / α) * C_schur) ^ 2 * (N : ℝ) ^ (-6 * β) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (-3 * β)) 2, ← Real.rpow_mul hNpos.le]
            congr 2; push_cast; ring
        _ ≤ ((16 / α) * C_schur) ^ 2 * (N : ℝ) ^ (-3 * β) :=
            mul_le_mul_of_nonneg_left (hpow_mono (by linarith only [hβ_pos])) (by positivity)
    have hEη : 0 ≤ E₀ + η_top + 2 := by linarith only [hE₀, hη_top1]
    have h4 : 4 * (c₃ / (N : ℝ)) * Λ_max ≤ 4 * c₃ * Λ_max * (N : ℝ) ^ (-3 * β) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4))
        hΛ_pos.le
      linarith only [this]
    dsimp only [R, C_R]
    have hinner : 2 * (Δ + c₃ / (N : ℝ)) + 4 * (c₃ / (N : ℝ)) * Λ_max + W_bd ^ 2 ≤
        (2 * C_schur + 4 * c₃ * Λ_max + ((16 / α) * C_schur) ^ 2) * (N : ℝ) ^ (-3 * β) := by
      linarith only [h1, h4, h3]
    exact (mul_le_mul_of_nonneg_left hinner hEη).trans_eq (by ring)
  have hsqrtR_le : Real.sqrt R ≤ Real.sqrt C_R * (N : ℝ) ^ (-(3 : ℝ) / 2 * β) := by
    refine (Real.sqrt_le_sqrt hR_le).trans_eq ?_
    have hsqN : Real.sqrt ((N : ℝ) ^ (-3 * β)) = (N : ℝ) ^ (-(3 : ℝ) / 2 * β) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; ring
    rw [Real.sqrt_mul hCR_pos.le, hsqN]
  have h4h_le : 4 * h / η_min ^ 2 ≤ 4 * (N : ℝ) ^ (-(3 : ℝ) / 2 * β) := by
    rw [show 4 * h / η_min ^ 2 = 2 * (2 * h / η_min ^ 2) by ring, h2h_eq]
    linarith only [hpow_mono (by linarith only [hβ1, hγ0, hγ1] : -(3 - 2 * γ) ≤ -(3 : ℝ) / 2 * β)]
  have hfinal_le : max (5 * Real.sqrt R + W_bd) Δ_off + 4 * h / η_min ^ 2 ≤ (N : ℝ) ^ (-β) := by
    have h3b_le : (N : ℝ) ^ (-3 * β) ≤ (N : ℝ) ^ (-(3 : ℝ) / 2 * β) :=
      hpow_mono (by linarith only [hβ_pos])
    have h1 : 5 * Real.sqrt R + W_bd + 4 * h / η_min ^ 2 ≤
        (5 * Real.sqrt C_R + (16 / α) * C_schur + 4) * (N : ℝ) ^ (-(3 : ℝ) / 2 * β) := by
      have hW' := hW_le.trans (mul_le_mul_of_nonneg_left h3b_le (by positivity))
      linarith only [hsqrtR_le, hW', h4h_le]
    have h2 : Δ_off + 4 * h / η_min ^ 2 ≤ (C_schur + 4) * (N : ℝ) ^ (-(3 : ℝ) / 2 * β) := by
      have hD' := hΔoff_bd.trans (mul_le_mul_of_nonneg_left h3b_le hCs_pos.le)
      linarith only [hD', h4h_le]
    have hmax : max (5 * Real.sqrt R + W_bd) Δ_off + 4 * h / η_min ^ 2 ≤
        C_big * (N : ℝ) ^ (-(3 : ℝ) / 2 * β) := by
      have hC_ge : 10 * Real.sqrt C_R + (16 / α) * C_schur + C_schur + 10 ≤ C_big :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hsr := Real.sqrt_nonneg C_R; have h16 : 0 ≤ (16 / α) * C_schur := by positivity
      have hsum_le : max (5 * Real.sqrt C_R + (16 / α) * C_schur + 4) (C_schur + 4) ≤ C_big :=
        max_le (by linarith only [hC_ge, hsr, hCs_pos]) (by linarith only [hC_ge, hsr, h16])
      rcases le_total (5 * Real.sqrt R + W_bd) Δ_off with hm | hm
      · rw [max_eq_right hm]
        exact h2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hsum_le)
          (by positivity))
      · rw [max_eq_left hm]
        exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hsum_le)
          (by positivity))
    refine hmax.trans ?_
    calc C_big * (N : ℝ) ^ (-(3 : ℝ) / 2 * β)
        ≤ (N : ℝ) ^ (β / 2) * (N : ℝ) ^ (-(3 : ℝ) / 2 * β) :=
          mul_le_mul_of_nonneg_right hCbig_le (by positivity)
      _ = (N : ℝ) ^ (-β) := by rw [← Real.rpow_add hNpos]; congr 1; ring
  have hclose : max (5 * Real.sqrt R + W_bd) Δ_off ≤ Λ_max / 2 := by
    have h1 : (N : ℝ) ^ (-β) ≤ Λ_max / 2 := by
      have h2 : 2 / Λ_max ≤ (N : ℝ) ^ β :=
        ((le_max_left _ _).trans hCbig_le).trans (hpow_mono (by linarith only [hβ_pos]))
      rw [Real.rpow_neg hNpos.le, le_div_iff₀ zero_lt_two,
        show ((N : ℝ) ^ β)⁻¹ * 2 = 2 / (N : ℝ) ^ β by ring,
        div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]
      have h3 := (div_le_iff₀ hΛ_pos).mp h2; linarith only [h3]
    have h4h_nn : 0 ≤ 4 * h / η_min ^ 2 := by positivity
    linarith only [hfinal_le, h1, h4h_nn]
  have hop_half : (N : ℝ) ^ (-(D + 1)) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-D) := by
    rw [show -(D + 1) = -1 + -D by ring, Real.rpow_add hNpos, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hNpos).mpr (by linarith only [hN3]))
      (by positivity)
  have hpref : 32 * (2 * E₀ + 2) * (η_top + 2) ≤ (N : ℝ) :=
    ((le_trans (by linarith only []) (le_max_left _ _)).trans ((le_max_right _ _).trans
      (le_max_right _ _))).trans hN_ge_Cbig
  exact weak_local_law_grid_union_le hNpos_nat hW hreal hB_nn hbound hE₀ hη_min hη_le hη_top1
    hη_max hh_pos hR_op hr1 hN_alpha hΛ_pos hΛ_small hΛ_pt htop_Λ htop_D hstep_Λ hstep_D rfl rfl rfl
    hclose hfinal_le ((hN_op hN_op' hW hreal hbound).trans hop_half)
    (weak_local_law_grid_prob_small hN1 hE₀ hη_min hη_le hpref)

end UniformWeakLocalLaw

/-! ### 3. Coordinate-law transfer, clamped hybrid ensembles, continuity, and telescoping engine -/

section HybridLindebergEngine

private def clampedSymmMatrixOfCoords {N : ℕ} (B : ℝ) (x : GoeUpTri N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  symmMatrixOfCoords (fun p ↦ max (-B) (min B (x p)))

private lemma norm_clampedSymmMatrixOfCoords_le {N : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (x : GoeUpTri N → ℝ) (i j : Fin N) : ‖clampedSymmMatrixOfCoords B x i j‖ ≤ B := by
  have hcl (t : ℝ) : |max (-B) (min B t)| ≤ B :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  dsimp only [clampedSymmMatrixOfCoords]
  rcases le_or_gt i j with h | h
  · rw [symmMatrixOfCoords_apply_of_le _ h, Complex.norm_real, Real.norm_eq_abs]; exact hcl _
  · rw [symmMatrixOfCoords_apply_of_gt _ h, Complex.norm_real, Real.norm_eq_abs]; exact hcl _

private lemma ae_clampedSymmMatrixOfCoords_eq {N : ℕ} (ν : GoeUpTri N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] {B : ℝ} (hB : ∀ p, ∀ᵐ t ∂(ν p), |t| ≤ B) :
    ∀ᵐ x ∂(Measure.pi ν), clampedSymmMatrixOfCoords B x = symmMatrixOfCoords x := by
  have hcoord (p : GoeUpTri N) : ∀ᵐ x ∂(Measure.pi ν), |x p| ≤ B :=
    (measurePreserving_eval ν p).quasiMeasurePreserving.ae (hB p)
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  dsimp only [clampedSymmMatrixOfCoords]; congr 1; funext p
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hx p)
  rw [min_eq_right hhi, max_eq_right hlo]

private lemma isAsymptoticWignerMatrix_clamped_pi {N : ℕ} (ν : GoeUpTri N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] (S : Matrix (Fin N) (Fin N) ℝ) {c₁ c₂ c₃ B : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hB0 : 0 ≤ B) (hS_sym : S.IsSymm)
    (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    (hlb : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ S i j) (hub : ∀ i j : Fin N, S i j ≤ c₂ / N)
    (hB : ∀ p : GoeUpTri N, ∀ᵐ t ∂(ν p), |t| ≤ B)
    (hmean : ∀ p : GoeUpTri N, ∫ t, t ∂(ν p) = 0)
    (hvar : ∀ p : GoeUpTri N, ∫ t, t ^ 2 ∂(ν p) = S p.val.1 p.val.2) :
    IsAsymptoticWignerMatrix (clampedSymmMatrixOfCoords B (N := N)) (Measure.pi ν) c₁ c₂ c₃ ∧
    IsRealSymmetricEnsemble (clampedSymmMatrixOfCoords B (N := N)) := by
  have hae := ae_clampedSymmMatrixOfCoords_eq ν hB
  have hcl_meas : Measurable (fun t : ℝ ↦ max (-B) (min B t)) :=
    measurable_const.max (measurable_const.min measurable_id)
  have hmeas_entry (i j : Fin N) : Measurable (fun x : GoeUpTri N → ℝ ↦
      clampedSymmMatrixOfCoords B x i j) := by
    dsimp only [clampedSymmMatrixOfCoords]; rcases le_or_gt i j with h | h
    · simp_rw [symmMatrixOfCoords_apply_of_le _ h]
      exact Complex.continuous_ofReal.measurable.comp (hcl_meas.comp (measurable_pi_apply _))
    · simp_rw [symmMatrixOfCoords_apply_of_gt _ h]
      exact Complex.continuous_ofReal.measurable.comp (hcl_meas.comp (measurable_pi_apply _))
  have hcoord_mom (p : GoeUpTri N) :
      (∫ x, (symmMatrixOfCoords x p.val.1 p.val.2) ∂(Measure.pi ν) = 0) ∧
      (∫ x, ‖symmMatrixOfCoords x p.val.1 p.val.2‖ ^ 2 ∂(Measure.pi ν) = S p.val.1 p.val.2) := by
    have hlaw : HasLaw (fun x : GoeUpTri N → ℝ ↦ x p) (ν p) (Measure.pi ν) :=
      ⟨(measurable_pi_apply p).aemeasurable, (measurePreserving_eval ν p).map_eq⟩
    refine ⟨?_, ?_⟩
    · simp_rw [symmMatrixOfCoords_apply_of_le _ p.property]
      have h1 := hlaw.integral_comp Complex.continuous_ofReal.aestronglyMeasurable
      have hint_id : Integrable (id : ℝ → ℝ) (ν p) := Integrable.of_bound aestronglyMeasurable_id B
        (by filter_upwards [hB p] with t ht; simpa [Real.norm_eq_abs] using ht)
      change ∫ x, ((x p : ℝ) : ℂ) ∂(Measure.pi ν) = 0
      rw [show (fun x : GoeUpTri N → ℝ ↦ ((x p : ℝ) : ℂ)) =
        Complex.ofReal ∘ fun x ↦ x p from rfl, h1]
      have hc := Complex.ofRealCLM.integral_comp_comm hint_id; simpa [hmean p] using hc
    · simp_rw [symmMatrixOfCoords_apply_of_le _ p.property, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
      change ∫ x, (x p) ^ 2 ∂(Measure.pi ν) = S p.val.1 p.val.2
      exact (hlaw.integral_comp (measurable_id.pow_const 2).aestronglyMeasurable).trans (hvar p)
  have hentry_mom (i j : Fin N) :
      (∫ x, clampedSymmMatrixOfCoords B x i j ∂(Measure.pi ν) = 0) ∧
      (∫ x, ‖clampedSymmMatrixOfCoords B x i j‖ ^ 2 ∂(Measure.pi ν) = S i j) := by
    have h1 : ∫ x, clampedSymmMatrixOfCoords B x i j ∂(Measure.pi ν) =
        ∫ x, symmMatrixOfCoords x i j ∂(Measure.pi ν) :=
      integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])
    have h2 : ∫ x, ‖clampedSymmMatrixOfCoords B x i j‖ ^ 2 ∂(Measure.pi ν) =
        ∫ x, ‖symmMatrixOfCoords x i j‖ ^ 2 ∂(Measure.pi ν) :=
      integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])
    rw [h1, h2]; rcases le_or_gt i j with h | h
    · exact hcoord_mom ⟨(i, j), h⟩
    · have hSji : S j i = S i j := congr_fun (congr_fun hS_sym i) j
      have hc := hcoord_mom ⟨(j, i), h.le⟩
      have heq : ∀ x, symmMatrixOfCoords x i j = symmMatrixOfCoords x j i := fun x ↦ by
        rw [symmMatrixOfCoords_apply_of_gt _ h, symmMatrixOfCoords_apply_of_le _ h.le]
      simp_rw [heq]; exact ⟨hc.1, hc.2.trans hSji⟩
  refine ⟨?_, (isRealSymmetricEnsemble_def _).mpr fun x i j ↦ (isRealSymmetricEnsemble_def _).mp
    (isRealSymmetricEnsemble_symmMatrixOfCoords N) (fun p ↦ max (-B) (min B (x p))) i j⟩
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨hc₁, hc₁₂, hc₃, fun x ↦ symmMatrixOfCoords_isHermitian _, hmeas_entry, ?_,
    fun i j ↦ MemLp.of_bound (hmeas_entry i j).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ norm_clampedSymmMatrixOfCoords_le hB0 x i j),
    fun i j ↦ (hentry_mom i j).1, fun i ↦ by simp_rw [(hentry_mom i _).2]; exact hrow i,
    fun i j hij ↦ by rw [(hentry_mom i j).2]; exact hlb i j hij,
    fun i j ↦ by rw [(hentry_mom i j).2]; exact hub i j⟩
  have hpi : iIndepFun (fun p : GoeUpTri N ↦ fun x : GoeUpTri N → ℝ ↦ x p) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hcomp := hpi.comp (fun _ : GoeUpTri N ↦ fun t : ℝ ↦ ((max (-B) (min B t) : ℝ) : ℂ))
    (fun _ ↦ Complex.continuous_ofReal.measurable.comp hcl_meas)
  convert hcomp using 2 with p; ext x; exact symmMatrixOfCoords_apply_of_le _ p.property
/-- Uniform Weak Local Semicircle Law for any bounded product measure `Measure.pi ν` on
`GoeUpTri N → ℝ` whose coordinate means vanish and coordinate variances equal `S`, on the
spectral window `|z.re| ≤ E₀`, `N^(-γ) ≤ z.im ≤ η_max` (`0 ≤ γ < 1`). -/
public theorem measureReal_weak_local_law_pi_bad_le {c₁ c₂ c₃ φ B₀ E₀ γ η_max D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2)
    (hB₀ : 0 < B₀) (hE₀ : 0 ≤ E₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hD : 0 < D) :
    let β : ℝ := min ((1 - γ) / 8) (φ / 4)
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (S : Matrix (Fin N) (Fin N) ℝ) (ν : GoeUpTri N → Measure ℝ)
        [∀ p, IsProbabilityMeasure (ν p)],
        S.IsSymm → (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) →
        (∀ i j, i ≠ j → c₁ / N ≤ S i j) → (∀ i j, S i j ≤ c₂ / N) →
        (∀ p, ∀ᵐ t ∂(ν p), |t| ≤ B₀ * (N : ℝ) ^ (-φ)) →
        (∀ p, ∫ t, t ∂(ν p) = 0) → (∀ p, ∫ t, t ^ 2 ∂(ν p) = S p.val.1 p.val.2) →
        (Measure.pi ν).real {x | ¬ ∀ z : ℂ, |z.re| ≤ E₀ → (N : ℝ) ^ (-γ) ≤ z.im →
          z.im ≤ η_max →
          (∀ i j : Fin N, ‖(symmMatrixOfCoords x - z • 1)⁻¹ i j -
            (if i = j then resolventTransform (TauCeti.Probability.semicircleReal 0 1) z
              else 0)‖ ≤ (N : ℝ) ^ (-β)) ∧
          ‖((N : ℂ)⁻¹ * ∑ i : Fin N, (symmMatrixOfCoords x - z • 1)⁻¹ i i) -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
              (N : ℝ) ^ (-β)} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀⟩ :=
    weak_local_semicircle_law_of_opNorm hc₁ hc₁₂ hc₃ hφ0 hφ1 hB₀ hE₀ hγ0 hγ1 hD (η_max := η_max)
  refine ⟨N₀, fun {N} hN S ν _ hS_sym hrow hlb hub hB hmean hvar ↦ ?_⟩
  set B : ℝ := B₀ * (N : ℝ) ^ (-φ); have hB0 : 0 ≤ B := by positivity
  obtain ⟨hW, hreal⟩ := isAsymptoticWignerMatrix_clamped_pi ν S hc₁ hc₁₂ hc₃ hB0 hS_sym hrow hlb hub
    hB hmean hvar
  have hcl := hN₀ hN hW hreal (norm_clampedSymmMatrixOfCoords_le hB0)
  have hae := ae_clampedSymmMatrixOfCoords_eq ν hB
  refine (measureReal_congr ?_).trans_le hcl
  filter_upwards [hae] with x hx; simp only [hx]
/-- Coordinate law of entry `p : GoeUpTri N` of a real symmetric Wigner matrix `H`. -/
public def wignerCoordMeasure {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (p : GoeUpTri N) : Measure ℝ :=
  P.map (fun ω ↦ (H ω p.val.1 p.val.2).re)
/-- Definitional expansion of `wignerCoordMeasure`. -/
public theorem wignerCoordMeasure_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (p : GoeUpTri N) :
    wignerCoordMeasure H P p = P.map (fun ω ↦ (H ω p.val.1 p.val.2).re) := (rfl)

/-- Every real symmetric asymptotic Wigner matrix `(H, P)` pushes forward to the product coordinate
measure `Measure.pi (wignerCoordMeasure H P)` with exact reconstruction `symmMatrixOfCoords`. -/
public theorem measurePreserving_coords_of_real_symm_wigner {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H) :
    let μ := wignerCoordMeasure H P
    (∀ p, IsProbabilityMeasure (μ p)) ∧
    MeasurePreserving (fun ω p ↦ (H ω p.val.1 p.val.2).re) P (Measure.pi μ) ∧
    (∀ ω, symmMatrixOfCoords (fun p ↦ (H ω p.val.1 p.val.2).re) = H ω) := by
  have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨_, _, _, hherm, hmeas, hindep, _, _, _, _, _⟩ := hW_def
  have hreal' := (isRealSymmetricEnsemble_def H).mp hreal
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hm_re (p : GoeUpTri N) : Measurable (fun ω ↦ (H ω p.val.1 p.val.2).re) :=
    Complex.continuous_re.measurable.comp (hmeas p.val.1 p.val.2)
  have hprob (p : GoeUpTri N) : IsProbabilityMeasure (wignerCoordMeasure H P p) :=
    ⟨by rw [wignerCoordMeasure_def, Measure.map_apply (hm_re p) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hindep_re : iIndepFun (fun p : GoeUpTri N ↦ fun ω ↦ (H ω p.val.1 p.val.2).re) P :=
    hindep.comp (fun _ ↦ Complex.re) (fun _ ↦ Complex.continuous_re.measurable)
  refine ⟨hprob, ⟨measurable_pi_iff.mpr hm_re,
    hindep_re.map_fun_eq_pi_map (fun p ↦ (hm_re p).aemeasurable)⟩, fun ω ↦ ?_⟩
  ext i j; rcases le_or_gt i j with h | h
  · rw [symmMatrixOfCoords_apply_of_le _ h]; exact Complex.ext rfl (by simp [hreal' ω i j])
  · rw [symmMatrixOfCoords_apply_of_gt _ h]
    have hsym := congr_fun (congr_fun (hherm ω) j) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hsym
    have hre : (H ω j i).re = (H ω i j).re :=
      (by simpa using congr_arg Complex.re hsym : (H ω i j).re = (H ω j i).re).symm
    exact Complex.ext hre (by simp [hreal' ω i j])

/-- Hybrid coordinate family interpolating from `μ₁` (`γ = 0`) to `μ₂` (`γ = card (GoeUpTri N)`). -/
public def hybridCoordMeasure {N : ℕ} (μ₁ μ₂ : GoeUpTri N → Measure ℝ)
    (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N) (γ : ℕ) (p : GoeUpTri N) : Measure ℝ :=
  if (e.symm p : ℕ) < γ then μ₂ p else μ₁ p

/-- Definitional expansion of `hybridCoordMeasure`. -/
public theorem hybridCoordMeasure_def {N : ℕ} (μ₁ μ₂ : GoeUpTri N → Measure ℝ)
    (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N) (γ : ℕ) (p : GoeUpTri N) :
    hybridCoordMeasure μ₁ μ₂ e γ p = if (e.symm p : ℕ) < γ then μ₂ p else μ₁ p := (rfl)

/-- Continuity of `(x, E) ↦ (symmMatrixOfCoords x - ⟨E, η⟩ • 1)⁻¹` for `η ≠ 0`. -/
public theorem continuous_symmMatrixOfCoords_inv {N : ℕ} {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun q : (GoeUpTri N → ℝ) × ℝ ↦
      (symmMatrixOfCoords q.1 - (⟨q.2, η⟩ : ℂ) • 1)⁻¹) := by
  have hM : Continuous (fun q : (GoeUpTri N → ℝ) × ℝ ↦
      symmMatrixOfCoords q.1 - (⟨q.2, η⟩ : ℂ) • 1) := by
    refine ((continuous_symmMatrixOfCoords N).comp continuous_fst).sub ?_
    have hz : Continuous (fun q : (GoeUpTri N → ℝ) × ℝ ↦ (⟨q.2, η⟩ : ℂ)) := by
      have heq : (fun q : (GoeUpTri N → ℝ) × ℝ ↦ (⟨q.2, η⟩ : ℂ)) =
          fun q ↦ (q.2 : ℂ) + (η : ℂ) * Complex.I := funext fun q ↦ Complex.ext (by simp) (by simp)
      rw [heq]; exact (Complex.continuous_ofReal.comp continuous_snd).add continuous_const
    exact hz.smul (continuous_const : Continuous fun _ : (GoeUpTri N → ℝ) × ℝ ↦
      (1 : Matrix (Fin N) (Fin N) ℂ))
  have hdet (q : (GoeUpTri N → ℝ) × ℝ) : (symmMatrixOfCoords q.1 - (⟨q.2, η⟩ : ℂ) • 1).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      ((symmMatrixOfCoords_isHermitian q.1).isUnit_sub_smul_one_of_im_ne_zero
        (z := ⟨q.2, η⟩) (by simpa using hη))).ne_zero
  have heq : (fun q : (GoeUpTri N → ℝ) × ℝ ↦ (symmMatrixOfCoords q.1 - (⟨q.2, η⟩ : ℂ) • 1)⁻¹) =
      fun q ↦ ((symmMatrixOfCoords q.1 - (⟨q.2, η⟩ : ℂ) • 1).det)⁻¹ •
        (symmMatrixOfCoords q.1 - (⟨q.2, η⟩ : ℂ) • 1).adjugate :=
    funext fun q ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]; exact ((Continuous.matrix_det hM).inv₀ hdet).smul (Continuous.matrix_adjugate hM)

/-- Continuity of `x ↦ edgeImTrace (symmMatrixOfCoords x) E η` for `η ≠ 0`. -/
public theorem continuous_edgeImTrace_coords {N : ℕ} (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun x : GoeUpTri N → ℝ ↦ edgeImTrace (symmMatrixOfCoords x) E η) := by
  simp_rw [edgeImTrace_def]
  have htr : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
  exact continuous_const.mul (Complex.continuous_im.comp (htr.comp
    ((continuous_symmMatrixOfCoords_inv hη).comp (continuous_id.prodMk continuous_const))))

/-- Continuity of `x ↦ edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η` for `η ≠ 0`. -/
public theorem continuous_edgeResolventInt_coords {N : ℕ} (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun x : GoeUpTri N → ℝ ↦ edgeResolventInt (symmMatrixOfCoords x) E₁ E₂ η) := by
  simp_rw [edgeResolventInt_def]
  have htr : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
  have hjoint : Continuous (fun q : (GoeUpTri N → ℝ) × ℝ ↦
      ((symmMatrixOfCoords q.1 - (⟨q.2, η⟩ : ℂ) • 1)⁻¹.trace).im) :=
    Complex.continuous_im.comp (htr.comp (continuous_symmMatrixOfCoords_inv hη))
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint E₁ E₂)

/-- **Unified one-step hybrid Lindeberg bound**: for any step `γ < card (GoeUpTri N)` with
`p = e ⟨γ, hγ⟩`, bounds `|∫ F dP_γ - ∫ F dP_(γ+1)|` by the good-event derivative integral plus
the bad-event deterministic tail. -/
public theorem hybrid_telescoping_step {N : ℕ} (μ₁ μ₂ : GoeUpTri N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₁ p)] [∀ p, IsProbabilityMeasure (μ₂ p)]
    (e : Fin (Fintype.card (GoeUpTri N)) ≃ GoeUpTri N) {B m₃ m₄ : ℝ} (hB : 0 ≤ B)
    (hB₁ : ∀ p, ∀ᵐ t ∂(μ₁ p), |t| ≤ B) (hB₂ : ∀ p, ∀ᵐ t ∂(μ₂ p), |t| ≤ B)
    (hmom_eq : ∀ (p : GoeUpTri N) (k : ℕ), k ≤ (if p.val.1 = p.val.2 then 2 else 3) →
      ∫ t, t ^ k ∂(μ₁ p) = ∫ t, t ^ k ∂(μ₂ p))
    (hm₃ : ∀ p, p.val.1 = p.val.2 → ∫ t, |t| ^ 3 ∂(μ₁ p) + ∫ t, |t| ^ 3 ∂(μ₂ p) ≤ m₃)
    (hm₄ : ∀ p, p.val.1 ≠ p.val.2 → ∫ t, |t| ^ 4 ∂(μ₁ p) + ∫ t, |t| ^ 4 ∂(μ₂ p) ≤ m₄)
    {F : Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hF_cd : ∀ (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian → ∀ p : GoeUpTri N,
      ContDiff ℝ 4 (fun t : ℝ ↦ F (A + t • Matrix.symmElementary p.val.1 p.val.2)))
    (hF_int : ∀ γ ≤ Fintype.card (GoeUpTri N),
      Integrable (fun x : GoeUpTri N → ℝ ↦ F (symmMatrixOfCoords x))
        (Measure.pi (hybridCoordMeasure μ₁ μ₂ e γ)))
    {γ : ℕ} (hγ : γ < Fintype.card (GoeUpTri N))
    {Good : Set (GoeUpTri N → ℝ)} {M_good : (GoeUpTri N → ℝ) → ℝ} {M_det : ℝ}
    (hMg_int : Integrable M_good (Measure.pi (hybridCoordMeasure μ₁ μ₂ e γ)))
    (hMg_nn : ∀ x, 0 ≤ M_good x) (hMd_nn : 0 ≤ M_det)
    (hbd_good : ∀ x ∈ Good, let p := e ⟨γ, hγ⟩; let r := if p.val.1 = p.val.2 then 2 else 3
      ∀ t ∈ Icc (-B) B, |iteratedDeriv (r + 1) (fun s ↦
        F (symmMatrixOfCoords (Function.update x p s))) t| ≤ M_good x)
    (hbd_det : ∀ x, let p := e ⟨γ, hγ⟩; let r := if p.val.1 = p.val.2 then 2 else 3
      ∀ t ∈ Icc (-B) B, |iteratedDeriv (r + 1) (fun s ↦
        F (symmMatrixOfCoords (Function.update x p s))) t| ≤ M_det) :
    let p := e ⟨γ, hγ⟩; let Pγ := Measure.pi (hybridCoordMeasure μ₁ μ₂ e γ)
    let Pγ1 := Measure.pi (hybridCoordMeasure μ₁ μ₂ e (γ + 1))
    |∫ x, F (symmMatrixOfCoords x) ∂Pγ - ∫ x, F (symmMatrixOfCoords x) ∂Pγ1| ≤
      (if p.val.1 = p.val.2 then m₃ / 6 else m₄ / 24) *
        (∫ x, M_good x ∂Pγ + M_det * Pγ.real Goodᶜ) := by
  intro p Pγ Pγ1; let ν := hybridCoordMeasure μ₁ μ₂ e γ
  have _ : ∀ q, IsProbabilityMeasure (ν q) := fun q ↦ by
    dsimp only [ν, hybridCoordMeasure]; split_ifs <;> infer_instance
  have hν_eq : Function.update ν p (μ₁ p) = ν := by
    funext q; by_cases hqp : q = p <;>
      [(subst hqp; simp [ν, p, hybridCoordMeasure_def]); exact update_of_ne hqp _ _]
  have hν1_eq : Function.update ν p (μ₂ p) = hybridCoordMeasure μ₁ μ₂ e (γ + 1) := by
    funext q; by_cases hqp : q = p
    · subst hqp; simp [hybridCoordMeasure_def, p]
    · rw [Function.update_of_ne hqp]; dsimp only [ν, hybridCoordMeasure]
      have hne : (e.symm q : ℕ) ≠ γ := fun h ↦ hqp (e.symm.injective (Fin.ext (by simp [p, h])))
      simp [show (e.symm q : ℕ) < γ + 1 ↔ (e.symm q : ℕ) < γ by omega]
  have hint1 : Integrable (fun x ↦ F (symmMatrixOfCoords x))
      (Measure.pi (Function.update ν p (μ₁ p))) := by rw [hν_eq]; exact hF_int γ hγ.le
  have hint2 : Integrable (fun x ↦ F (symmMatrixOfCoords x))
      (Measure.pi (Function.update ν p (μ₂ p))) := by rw [hν1_eq]; exact hF_int (γ + 1) hγ
  have hI1 : ∫ x, F (symmMatrixOfCoords x) ∂Pγ =
      ∫ x, (∫ t, F (symmMatrixOfCoords (Function.update x p t)) ∂(μ₁ p)) ∂Pγ := by
    simpa [Pγ, ν, hν_eq] using integral_pi_update_eq_integral_integral ν p (μ₁ p) hint1
  have hI2 : ∫ x, F (symmMatrixOfCoords x) ∂Pγ1 =
      ∫ x, (∫ t, F (symmMatrixOfCoords (Function.update x p t)) ∂(μ₂ p)) ∂Pγ := by
    simpa [Pγ, Pγ1, ν, hν1_eq] using integral_pi_update_eq_integral_integral ν p (μ₂ p) hint2
  have hint_in1 : Integrable (fun x ↦
      ∫ t, F (symmMatrixOfCoords (Function.update x p t)) ∂(μ₁ p)) Pγ :=
    ((measurePreserving_update_prod_pi_replace ν p (μ₁ p)).integrable_comp_of_integrable
      hint1).integral_prod_left
  have hint_in2 : Integrable (fun x ↦
      ∫ t, F (symmMatrixOfCoords (Function.update x p t)) ∂(μ₂ p)) Pγ :=
    ((measurePreserving_update_prod_pi_replace ν p (μ₂ p)).integrable_comp_of_integrable
      hint2).integral_prod_left
  set r : ℕ := if p.val.1 = p.val.2 then 2 else 3; set m : ℝ := if p.val.1 = p.val.2 then m₃ else m₄
  have hfac_eq : m / ((r + 1).factorial : ℝ) = if p.val.1 = p.val.2 then m₃ / 6 else m₄ / 24 := by
    dsimp only [r, m]; split_ifs <;> norm_num [Nat.factorial]
  have hm_sum : ∫ t, |t| ^ (r + 1) ∂(μ₁ p) + ∫ t, |t| ^ (r + 1) ∂(μ₂ p) ≤ m := by
    dsimp only [r, m]; split_ifs with hp <;> [exact hm₃ p hp; exact hm₄ p hp]
  have hm_nn : 0 ≤ m := (add_nonneg (integral_nonneg fun _ ↦ by positivity)
    (integral_nonneg fun _ ↦ by positivity)).trans hm_sum
  have hpt (x : GoeUpTri N → ℝ) (M : ℝ) (hM_nn : 0 ≤ M) (hM : ∀ t ∈ Icc (-B) B,
      |iteratedDeriv (r + 1) (fun s ↦ F (symmMatrixOfCoords (Function.update x p s))) t| ≤ M) :
      |∫ t, F (symmMatrixOfCoords (Function.update x p t)) ∂(μ₁ p) -
        ∫ t, F (symmMatrixOfCoords (Function.update x p t)) ∂(μ₂ p)| ≤
        (m / ((r + 1).factorial : ℝ)) * M := by
    have hcd : ContDiff ℝ (r + 1) (fun s ↦ F (symmMatrixOfCoords (Function.update x p s))) := by
      have heq : (fun s ↦ F (symmMatrixOfCoords (Function.update x p s))) = fun s ↦
          F (symmMatrixOfCoords (Function.update x p 0) +
              s • Matrix.symmElementary p.val.1 p.val.2) :=
        funext fun s ↦ by rw [symmMatrixOfCoords_update]
      rw [heq]; refine (hF_cd _ (symmMatrixOfCoords_isHermitian _) p).of_le ?_
      dsimp only [r]; split_ifs <;> norm_num
    have h1 := abs_integral_sub_integral_le_of_ae_abs_le hcd hB (hB₁ p) (hB₂ p) hM (hmom_eq p)
    exact (h1.trans (mul_le_mul_of_nonneg_left hm_sum (by positivity))).trans_eq (by ring)
  let dom : (GoeUpTri N → ℝ) → ℝ := fun x ↦
    (m / ((r + 1).factorial : ℝ)) * (M_good x + (toMeasurable Pγ Goodᶜ).indicator (fun _ ↦ M_det) x)
  have hdom_int : Integrable dom Pγ := (hMg_int.add ((integrable_const M_det).indicator
    (measurableSet_toMeasurable Pγ Goodᶜ))).const_mul _
  have hpt_dom (x : GoeUpTri N → ℝ) :
      ‖(∫ t, F (symmMatrixOfCoords (Function.update x p t)) ∂(μ₁ p)) -
        (∫ t, F (symmMatrixOfCoords (Function.update x p t)) ∂(μ₂ p))‖ ≤ dom x := by
    rw [Real.norm_eq_abs]; dsimp only [dom]; by_cases hx : x ∈ Good
    · exact (hpt x (M_good x) (hMg_nn x) (hbd_good x hx)).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ hMd_nn) x)) (by positivity))
    · refine (hpt x M_det hMd_nn (hbd_det x)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Set.indicator_of_mem (subset_toMeasurable Pγ Goodᶜ hx)]; linarith [hMg_nn x]
  rw [hI1, hI2, ← integral_sub hint_in1 hint_in2]
  calc |∫ x, ((∫ t, F (symmMatrixOfCoords (Function.update x p t)) ∂(μ₁ p)) -
        (∫ t, F (symmMatrixOfCoords (Function.update x p t)) ∂(μ₂ p))) ∂Pγ|
      ≤ ∫ x, dom x ∂Pγ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le hdom_int (ae_of_all Pγ hpt_dom)
    _ = (m / ((r + 1).factorial : ℝ)) * (∫ x, M_good x ∂Pγ + M_det * Pγ.real Goodᶜ) := by
        dsimp only [dom]
        rw [integral_const_mul, integral_add hMg_int ((integrable_const M_det).indicator
          (measurableSet_toMeasurable Pγ Goodᶜ)), integral_indicator_const _
          (measurableSet_toMeasurable Pγ Goodᶜ), smul_eq_mul, Measure.real_def,
          measure_toMeasurable, Measure.real_def]; ring
    _ = (if p.val.1 = p.val.2 then m₃ / 6 else m₄ / 24) *
          (∫ x, M_good x ∂Pγ + M_det * Pγ.real Goodᶜ) := by rw [hfac_eq]

/-- Unified coordinate moment & support package comparing a bounded real symmetric Wigner matrix
`(H, P)` with its exact 2-point matching product ensemble on `GoeUpTri N → ℝ`. -/
public theorem wigner_twoPoint_moment_package {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ φ M₄ : ℝ}
    (hN : 1 ≤ N) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hM₄ : 0 < M₄) (hB_pt : ∀ ω i j, ‖H ω i j‖ ≤ 2 * (N : ℝ) ^ (-φ))
    (h4 : ∀ i j, ∫ ω, ‖H ω i j‖ ^ 4 ∂P ≤ M₄ * (N : ℝ) ^ (-(2 : ℝ))) :
    let S : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, ‖H ω i j‖ ^ 2 ∂P
    let M₃ : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, (H ω i j).re ^ 3 ∂P
    let μ₁ : GoeUpTri N → Measure ℝ := fun p ↦
      if p.val.1 = p.val.2 then symmTwoPointMeasure (S p.val.1 p.val.2)
      else twoPointMatchMeasure (S p.val.1 p.val.2) (M₃ p.val.1 p.val.2)
    let μ₂ : GoeUpTri N → Measure ℝ := wignerCoordMeasure H P
    let C_sup : ℝ := (c₂ + M₄) / (2 * c₁) + Real.sqrt c₂
    (∀ p, IsProbabilityMeasure (μ₁ p)) ∧ (∀ p, IsProbabilityMeasure (μ₂ p)) ∧
    S.IsSymm ∧ (∀ i, 0 ≤ S i i) ∧ (∀ i, |∑ j, S i j - 1| ≤ c₃ / N) ∧
    (∀ i j, i ≠ j → c₁ / N ≤ S i j) ∧ (∀ i j, S i j ≤ c₂ / N) ∧
    (∀ p, ∫ t, t ∂(μ₁ p) = 0 ∧ ∫ t, t ^ 2 ∂(μ₁ p) = S p.val.1 p.val.2) ∧
    (∀ p, ∫ t, t ∂(μ₂ p) = 0 ∧ ∫ t, t ^ 2 ∂(μ₂ p) = S p.val.1 p.val.2) ∧
    (∀ (p : GoeUpTri N) (k : ℕ), k ≤ (if p.val.1 = p.val.2 then 2 else 3) →
      ∫ t, t ^ k ∂(μ₁ p) = ∫ t, t ^ k ∂(μ₂ p)) ∧
    (∀ p, ∀ᵐ t ∂(μ₁ p), |t| ≤ C_sup / Real.sqrt N) ∧
    (∀ p, ∀ᵐ t ∂(μ₂ p), |t| ≤ 2 * (N : ℝ) ^ (-φ)) ∧
    (∀ p, ∫ t, |t| ^ 3 ∂(μ₁ p) + ∫ t, |t| ^ 3 ∂(μ₂ p) ≤
      (C_sup ^ 3 + (c₂ + M₄) / 2) * (N : ℝ) ^ (-(3 : ℝ) / 2)) ∧
    (∀ p, ∫ t, |t| ^ 4 ∂(μ₁ p) + ∫ t, |t| ^ 4 ∂(μ₂ p) ≤
      (C_sup ^ 4 + M₄) * (N : ℝ) ^ (-(2 : ℝ))) := by
  have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨hc₁, hc₁₂, hc₃, hherm, hmeas, hindep, _, hmean, hrow, hlb, hub⟩ := hW_def
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hspos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  set S : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, ‖H ω i j‖ ^ 2 ∂P
  set M₃ : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ ∫ ω, (H ω i j).re ^ 3 ∂P
  set μ₁ : GoeUpTri N → Measure ℝ := fun p ↦
    if p.val.1 = p.val.2 then symmTwoPointMeasure (S p.val.1 p.val.2)
    else twoPointMatchMeasure (S p.val.1 p.val.2) (M₃ p.val.1 p.val.2)
  set μ₂ : GoeUpTri N → Measure ℝ := wignerCoordMeasure H P
  set C_sup : ℝ := (c₂ + M₄) / (2 * c₁) + Real.sqrt c₂; have hCs_nn : 0 ≤ C_sup := by positivity
  have hprob₁ (p : GoeUpTri N) : IsProbabilityMeasure (μ₁ p) := by
    dsimp only [μ₁]; split_ifs <;> infer_instance
  have hprob₂ := (measurePreserving_coords_of_real_symm_wigner hW hreal).1
  have hreal' := (isRealSymmetricEnsemble_def H).mp hreal
  have hS_sym : S.IsSymm := by
    ext i j; simp only [S]; exact integral_congr_ae (ae_of_all P fun ω ↦ by
      dsimp only; rw [← (hherm ω).apply j i, Complex.star_def, Complex.norm_conj])
  have hS_diag (i : Fin N) : 0 ≤ S i i := integral_nonneg fun _ ↦ sq_nonneg _
  have hnorm_re (ω : Ω) (i j : Fin N) : ‖H ω i j‖ = |(H ω i j).re| := by
    have h : ((H ω i j).re : ℂ) = H ω i j := Complex.ext rfl (by simp [hreal' ω i j])
    rw [← h, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  have hm_re (p : GoeUpTri N) : Measurable (fun ω ↦ (H ω p.val.1 p.val.2).re) :=
    Complex.continuous_re.measurable.comp (hmeas p.val.1 p.val.2)
  have hlaw₂ (p : GoeUpTri N) : HasLaw (fun ω ↦ (H ω p.val.1 p.val.2).re) (μ₂ p) P :=
    ⟨(hm_re p).aemeasurable, rfl⟩
  have hμ₂_mom (p : GoeUpTri N) (k : ℕ) :
      ∫ t, t ^ k ∂(μ₂ p) = ∫ ω, (H ω p.val.1 p.val.2).re ^ k ∂P ∧
      ∫ t, |t| ^ k ∂(μ₂ p) = ∫ ω, |(H ω p.val.1 p.val.2).re| ^ k ∂P :=
    ⟨((hlaw₂ p).integral_comp (continuous_pow k).aestronglyMeasurable).symm,
      ((hlaw₂ p).integral_comp (continuous_abs.pow k).aestronglyMeasurable).symm⟩
  have hμ₂_bd (p : GoeUpTri N) : ∀ᵐ t ∂(μ₂ p), |t| ≤ 2 * (N : ℝ) ^ (-φ) := by
    dsimp only [μ₂]; rw [wignerCoordMeasure_def, ae_map_iff (hm_re p).aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)]
    exact ae_of_all P fun ω ↦ by rw [← hnorm_re]; exact hB_pt ω p.val.1 p.val.2
  have hμ₂_1 (p : GoeUpTri N) : ∫ t, t ∂(μ₂ p) = 0 := by
    have h1 := (hμ₂_mom p 1).1; simp only [pow_one] at h1; rw [h1]
    have hint : Integrable (fun ω ↦ H ω p.val.1 p.val.2) P :=
      Integrable.of_bound (hmeas p.val.1 p.val.2).aestronglyMeasurable (2 * (N : ℝ) ^ (-φ))
        (ae_of_all P fun ω ↦ hB_pt ω p.val.1 p.val.2)
    have hc := Complex.reCLM.integral_comp_comm hint
    rw [hmean p.val.1 p.val.2, map_zero] at hc; exact hc
  have hμ₂_2 (p : GoeUpTri N) : ∫ t, t ^ 2 ∂(μ₂ p) = S p.val.1 p.val.2 := by
    rw [(hμ₂_mom p 2).1]; dsimp only [S]
    exact integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; rw [hnorm_re, sq_abs])
  have hμ₂_3 (p : GoeUpTri N) : ∫ t, t ^ 3 ∂(μ₂ p) = M₃ p.val.1 p.val.2 := (hμ₂_mom p 3).1
  have hμ₂_abs4 (p : GoeUpTri N) : ∫ t, |t| ^ 4 ∂(μ₂ p) ≤ M₄ * (N : ℝ) ^ (-(2 : ℝ)) := by
    rw [(hμ₂_mom p 4).2]; refine (integral_congr_ae (ae_of_all P fun ω ↦ by
      show |(H ω p.val.1 p.val.2).re| ^ 4 = ‖H ω p.val.1 p.val.2‖ ^ 4; rw [← hnorm_re])).le.trans
      (h4 p.val.1 p.val.2)
  have hμ₂_abs3 (p : GoeUpTri N) :
      ∫ t, |t| ^ 3 ∂(μ₂ p) ≤ ((c₂ + M₄) / 2) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
    have hpt (t : ℝ) : |t| ^ 3 ≤ (1 / 2 : ℝ) * (t ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) +
        |t| ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 2)) := by
      have hsq := sq_nonneg (|t| * (N : ℝ) ^ (-(1 : ℝ) / 4) - |t| ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 4))
      have hp1 : ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
      have hp2 : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; norm_num
      have hp3 : (N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hexp : (|t| * (N : ℝ) ^ (-(1 : ℝ) / 4) - |t| ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 =
          t ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) - 2 * |t| ^ 3 + |t| ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        linear_combination (|t| ^ 2) * hp1 + (|t| ^ 4) * hp2 - 2 * |t| ^ 3 * hp3 +
          (N : ℝ) ^ (-(1 : ℝ) / 2) * sq_abs t
      linarith
    have hint_k (k : ℕ) : Integrable (fun t : ℝ ↦ |t| ^ k) (μ₂ p) :=
      Integrable.of_bound (continuous_abs.pow k).aestronglyMeasurable ((2 * (N : ℝ) ^ (-φ)) ^ k)
        (by filter_upwards [hμ₂_bd p] with t ht
            rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
            exact pow_le_pow_left₀ (abs_nonneg _) ht k)
    have hint_sq : Integrable (fun t : ℝ ↦ t ^ 2) (μ₂ p) :=
      (hint_k 2).congr (.of_forall fun t ↦ sq_abs t)
    have hint_rhs : Integrable (fun t : ℝ ↦ (1 / 2 : ℝ) * (t ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) +
        |t| ^ 4 * (N : ℝ) ^ ((1 : ℝ) / 2))) (μ₂ p) :=
      ((hint_sq.mul_const _).add ((hint_k 4).mul_const _)).const_mul _
    refine (integral_mono (hint_k 3) hint_rhs hpt).trans ?_
    rw [integral_const_mul, integral_add (hint_sq.mul_const _) ((hint_k 4).mul_const _),
      integral_mul_const, integral_mul_const, hμ₂_2 p]
    have hS_le : S p.val.1 p.val.2 * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ c₂ * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
      calc S p.val.1 p.val.2 * (N : ℝ) ^ (-(1 : ℝ) / 2)
          ≤ (c₂ / (N : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (hub _ _) (by positivity)
        _ = c₂ * ((N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 2)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one]; ring
        _ = c₂ * (N : ℝ) ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_add hNpos]; congr 2; ring
    have h4_le : (∫ t, |t| ^ 4 ∂(μ₂ p)) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤
        M₄ * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
      calc (∫ t, |t| ^ 4 ∂(μ₂ p)) * (N : ℝ) ^ ((1 : ℝ) / 2)
          ≤ M₄ * (N : ℝ) ^ (-(2 : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (hμ₂_abs4 p) (by positivity)
        _ = M₄ * (N : ℝ) ^ (-(3 : ℝ) / 2) := by rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
    linarith
  have hM₃_le (p : GoeUpTri N) : |M₃ p.val.1 p.val.2| ≤
      ((c₂ + M₄) / 2) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [← hμ₂_3 p]
    have h := norm_integral_le_integral_norm (f := fun t : ℝ ↦ t ^ 3) (μ := μ₂ p)
    simp only [Real.norm_eq_abs, abs_pow] at h; exact h.trans (hμ₂_abs3 p)
  have hμ₁_spec (p : GoeUpTri N) :
      (∫ t, t ∂(μ₁ p) = 0) ∧ (∫ t, t ^ 2 ∂(μ₁ p) = S p.val.1 p.val.2) ∧
      (p.val.1 ≠ p.val.2 → ∫ t, t ^ 3 ∂(μ₁ p) = M₃ p.val.1 p.val.2) ∧
      (∀ᵐ t ∂(μ₁ p), |t| ≤ C_sup / Real.sqrt N) := by
    dsimp only [μ₁]; split_ifs with hp
    · have hm := symmTwoPointMeasure_moments (v := S p.val.1 p.val.2)
        (by rw [← hp]; exact hS_diag p.val.1)
      refine ⟨hm.1, hm.2.1, fun h ↦ absurd hp h, ?_⟩
      filter_upwards [hm.2.2.2] with t ht
      refine ht.trans (((by rw [← Real.sqrt_div hc₂.le]; exact Real.sqrt_le_sqrt (hub _ _) :
        Real.sqrt (S p.val.1 p.val.2) ≤
            Real.sqrt c₂ / Real.sqrt N)).trans (div_le_div_of_nonneg_right
        (by dsimp only [C_sup]; linarith [show 0 ≤ (c₂ + M₄) / (2 * c₁) by positivity]) hspos.le))
    · have hvpos : 0 < S p.val.1 p.val.2 := lt_of_lt_of_le (div_pos hc₁ hNpos) (hlb _ _ hp)
      have hm := twoPointMatchMeasure_moments (m₃ := M₃ p.val.1 p.val.2) hvpos
      refine ⟨hm.1, hm.2.1, fun _ ↦ hm.2.2.1, ?_⟩
      filter_upwards [hm.2.2.2] with t ht; refine ht.trans ?_
      have h1 : |M₃ p.val.1 p.val.2 / S p.val.1 p.val.2| ≤
          ((c₂ + M₄) / (2 * c₁)) / Real.sqrt N := by
        rw [abs_div, abs_of_pos hvpos]
        refine (div_le_div₀ (by positivity) (hM₃_le p) (div_pos hc₁ hNpos) (hlb _ _ hp)).trans_eq ?_
        rw [div_div_eq_mul_div, show (c₂ + M₄) / 2 * (N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) =
            (c₂ + M₄) / 2 * ((N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) ^ (1 : ℝ)) by
              rw [Real.rpow_one]; ring,
          ← Real.rpow_add hNpos, show -(3 : ℝ) / 2 + 1 = -(1 / 2) by ring,
          Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
        field_simp [hc₁.ne', hspos.ne']
      have h2 : Real.sqrt (S p.val.1 p.val.2) ≤ Real.sqrt c₂ / Real.sqrt N := by
        rw [← Real.sqrt_div hc₂.le]; exact Real.sqrt_le_sqrt (hub _ _)
      dsimp only [C_sup]; linarith [add_div ((c₂ + M₄) / (2 * c₁)) (Real.sqrt c₂) (Real.sqrt N)]
  have hμ₁_absk (p : GoeUpTri N) (k : ℕ) :
      ∫ t, |t| ^ k ∂(μ₁ p) ≤ C_sup ^ k * (N : ℝ) ^ (-(k : ℝ) / 2) := by
    have hpt : ∀ᵐ t ∂(μ₁ p), ‖|t| ^ k‖ ≤ (C_sup / Real.sqrt N) ^ k := by
      filter_upwards [(hμ₁_spec p).2.2.2] with t ht
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) ht k
    have h := norm_integral_le_of_norm_le (integrable_const _) hpt
    rw [integral_const, probReal_univ, one_smul,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)] at h
    refine h.trans_eq ?_
    rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 2)) k,
      ← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le]; congr 2; ring
  refine ⟨hprob₁, hprob₂, hS_sym, hS_diag, hrow, hlb, hub,
    fun p ↦ ⟨(hμ₁_spec p).1, (hμ₁_spec p).2.1⟩, fun p ↦ ⟨hμ₂_1 p, hμ₂_2 p⟩,
    fun p k hk ↦ ?_, fun p ↦ (hμ₁_spec p).2.2.2, hμ₂_bd, fun p ↦ ?_, fun p ↦ ?_⟩
  · split_ifs at hk with hp <;> interval_cases k <;> first
      | (simp; done) | (simp only [pow_one]; exact (hμ₁_spec p).1.trans (hμ₂_1 p).symm)
      | exact (hμ₁_spec p).2.1.trans (hμ₂_2 p).symm
      | exact ((hμ₁_spec p).2.2.1 hp).trans (hμ₂_3 p).symm
  · have h1 := hμ₁_absk p 3; norm_num at h1; linarith [hμ₂_abs3 p]
  · have h1 := hμ₁_absk p 4
    rw [show -((4 : ℕ) : ℝ) / 2 = -(2 : ℝ) by norm_num] at h1; linarith [hμ₂_abs4 p]
end HybridLindebergEngine
end PaperLib.ProbabilityTheory
