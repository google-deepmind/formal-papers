module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation.Basic

/-!
# Common Analytic Bridges for the Spatial Regularity Bootstrap

Provides the domain-independent analytic primitives shared by both the interior and boundary
spatial regularity bootstrap modules:

1. **Partial-derivative `C^∞` and `iteratedFDeriv` bridge**:
   `hasFDerivAt_of_continuous_coord_deriv`, `hasFDerivAt_prod_of_space_time`,
   `exists_contDiffOn_and_iteratedFDeriv_of_partialDerivs`.
2. **`ArzelaAscoli` limit extraction in `ParabolicC2HolderSpace (1/2)`**:
   `exists_parabolicC2_limit_of_uniform_compactSupport`.

## Main declarations

* `TauCeti.PDE.hasFDerivAt_of_continuous_coord_deriv`
* `TauCeti.PDE.hasFDerivAt_prod_of_space_time`
* `TauCeti.PDE.exists_contDiffOn_and_iteratedFDeriv_of_partialDerivs`
* `TauCeti.PDE.exists_parabolicC2_limit_of_uniform_compactSupport`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Metric Set Topology TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction

/-! ### Section 1: Partial-derivative `C^∞` and `iteratedFDeriv` bridge -/

section PartialDerivBridge

variable {n : ℕ}

/-- On an open set `U ⊆ ℝⁿ`, a function `f` whose coordinate directional derivatives `g i` along
`EuclideanSpace.single i 1` are continuous on `U` is Fréchet differentiable on `U` with
`fderiv ℝ f x = ∑ i, g i x • EuclideanSpace.proj i`. -/
theorem hasFDerivAt_of_continuous_coord_deriv {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : ∀ i, ContinuousOn (g i) U)
    (hf_deriv : ∀ i, ∀ x ∈ U,
      HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single i 1)) (g i x) 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    HasFDerivAt f (∑ i : Fin n, g i x • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h_eq : ∀ h : EuclideanSpace ℝ (Fin 0), x + h = x := fun h ↦ by ext i; exact i.elim0
    simp [h_eq]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r, hr, hballU⟩ := Metric.isOpen_iff.mp hU x hx
  have hcont_at : ∀ i : Fin n, ContinuousAt (g i) x := fun i ↦
    (hg_cont i).continuousAt (hU.mem_nhds hx)
  have hδ_ex : ∃ δ > 0, δ ≤ r / 2 ∧
      ∀ i : Fin n, ∀ y ∈ ball x δ, |g i y - g i x| ≤ c / (2 * n) := by
    have hev : ∀ i : Fin n, ∀ᶠ y in 𝓝 x, |g i y - g i x| ≤ c / (2 * n) := fun i ↦ by
      have hc' : (0 : ℝ) < c / (2 * n) := by positivity
      filter_upwards [(Metric.continuousAt_iff'.mp (hcont_at i)) (c / (2 * n)) hc'] with y hy
      simpa [Real.dist_eq] using hy.le
    obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.nhds_basis_ball.mem_iff.mp (eventually_all.mpr hev)
    refine ⟨min δ₁ (r / 2), lt_min hδ₁ (half_pos hr), min_le_right _ _, fun i y hy ↦ ?_⟩
    exact hball1 (mem_ball.mpr ((mem_ball.mp hy).trans_le (min_le_left _ _))) i
  obtain ⟨δ, hδ, hδr, hg_close⟩ := hδ_ex
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with h hh
  have hh_norm : ‖h‖ < δ := by simpa [mem_ball, dist_zero_right] using hh
  let p : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    x + ∑ j : Fin n, (if (j : ℕ) < k then h j else 0) • EuclideanSpace.single j (1 : ℝ)
  have hofLp_sum : ∀ (s : Finset (Fin n)) (u : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n),
      (∑ j ∈ s, u j) i = ∑ j ∈ s, u j i := fun s u i ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hp0 : p 0 = x := by simp [p]
  have hpn : p n = x + h := by
    dsimp only [p]
    congr 1
    ext i
    rw [hofLp_sum]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hp_step : ∀ k : Fin n, p (k.val + 1) = p k.val + h k • EuclideanSpace.single k (1 : ℝ) :=
    fun k ↦ by
    dsimp only [p]
    ext i
    have hsum : (∑ j : Fin n,
          (if (j : ℕ) < k.val + 1 then h j else 0) * (if i = j then 1 else 0)) =
        (∑ j : Fin n,
          (if (j : ℕ) < k.val then h j else 0) * (if i = j then 1 else 0)) +
          h k * (if i = k then 1 else 0) := by
      by_cases hik : i = k
      · subst hik
        rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
        · have hne : i.val ≠ k.val := fun he ↦ hik (Fin.ext he)
          have hlt_iff : i.val < k.val + 1 ↔ i.val < k.val := by omega
          simp [hlt_iff, hik]
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [PiLp.add_apply, hofLp_sum, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [hsum]; ring
  have hp_mem : ∀ k : Fin n, ∀ θ ∈ Icc (0 : ℝ) 1,
      p k.val + (θ * h k) • EuclideanSpace.single k (1 : ℝ) ∈ ball x δ := fun k θ hθ ↦ by
    rw [mem_ball, dist_eq_norm]
    have hdiff : p k.val + (θ * h k) • EuclideanSpace.single k (1 : ℝ) - x =
        (∑ j : Fin n, (if (j : ℕ) < k.val then h j else 0) • EuclideanSpace.single j (1 : ℝ)) +
        (θ * h k) • EuclideanSpace.single k (1 : ℝ) := by
      dsimp only [p]; abel
    rw [hdiff]
    have hsq : ‖(∑ j : Fin n,
          (if (j : ℕ) < k.val then h j else 0) • EuclideanSpace.single j (1 : ℝ)) +
        (θ * h k) • EuclideanSpace.single k (1 : ℝ)‖ ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.add_apply, hofLp_sum, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one]
        by_cases hi1 : (i : ℕ) < k.val
        · have hi2 : i ≠ k := fun he ↦ by subst he; exact Nat.lt_irrefl _ hi1
          simp [hi1, hi2]
        · by_cases hi2 : i = k
          · subst hi2
            simp only [hi1, ↓reduceIte, zero_add]
            rw [mul_one, mul_pow]
            have hθ_sq : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
            exact mul_le_of_le_one_left (sq_nonneg _) hθ_sq
          · simp [hi1, hi2, sq_nonneg]
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hle_norm : ‖(∑ j : Fin n,
          (if (j : ℕ) < k.val then h j else 0) • EuclideanSpace.single j (1 : ℝ)) +
        (θ * h k) • EuclideanSpace.single k (1 : ℝ)‖ ≤ ‖h‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact hle_norm.trans_lt hh_norm
  have hstep_bound : ∀ k : Fin n,
      |f (p (k.val + 1)) - f (p k.val) - g k x * h k| ≤ (c / (2 * n)) * |h k| := fun k ↦ by
    let φ : ℝ → ℝ := fun θ ↦
      f (p k.val + (θ * h k) • EuclideanSpace.single k 1) - θ * (g k x * h k)
    have hφ_d : ∀ θ ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ (h k * (g k (p k.val + (θ * h k) • EuclideanSpace.single k 1) - g k x)) θ :=
      fun θ hθ ↦ by
        have hmem_ball := hp_mem k θ hθ
        have hmem_U : p k.val + (θ * h k) • EuclideanSpace.single k 1 ∈ U :=
          hballU (mem_ball.mpr ((mem_ball.mp hmem_ball).trans_le (hδr.trans (half_le_self hr.le))))
        have hd0 := hf_deriv k _ hmem_U
        have hτ : HasDerivAt (fun τ : ℝ ↦ (τ - θ) * h k) (h k) θ := by
          simpa using ((hasDerivAt_id θ).sub_const θ).mul_const (h k)
        have hcomp := hd0.comp_of_eq θ hτ (by ring)
        have hd0' : HasDerivAt (fun τ : ℝ ↦ f (p k.val + (τ * h k) • EuclideanSpace.single k 1))
            (g k (p k.val + (θ * h k) • EuclideanSpace.single k 1) * h k) θ :=
          hcomp.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
            dsimp only [Function.comp_def]
            congr 1; rw [add_assoc (p k.val), ← add_smul]
            congr 2; ring)
        have hlin : HasDerivAt (fun τ : ℝ ↦ τ * (g k x * h k)) (g k x * h k) θ := by
          simpa using (hasDerivAt_id θ).mul_const (g k x * h k)
        have hd1 : HasDerivAt φ
            (g k (p k.val + (θ * h k) • EuclideanSpace.single k 1) * h k - g k x * h k) θ :=
          hd0'.sub hlin
        have hdeq : g k (p k.val + (θ * h k) • EuclideanSpace.single k 1) * h k - g k x * h k =
            h k * (g k (p k.val + (θ * h k) • EuclideanSpace.single k 1) - g k x) := by ring
        exact hd1.congr_deriv hdeq
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun θ hθ ↦ (hφ_d θ hθ).hasDerivWithinAt)
      (fun θ hθ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hg_close k _ (hp_mem k θ hθ)) (abs_nonneg _))
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have h0 : φ 0 = f (p k.val) := by simp [φ]
    have h1 : φ 1 = f (p (k.val + 1)) - g k x * h k := by
      simp [φ, hp_step k]
    rw [h0, h1, sub_zero, Real.norm_eq_abs, norm_one, mul_one] at hmvt
    have h_abs : |f (p (k.val + 1)) - f (p k.val) - g k x * h k| =
        |f (p (k.val + 1)) - g k x * h k - f (p k.val)| := by congr 1; ring
    rw [h_abs]
    exact hmvt.trans_eq (mul_comm _ _)
  have htele : f (x + h) - f x - (∑ k : Fin n, g k x • EuclideanSpace.proj (𝕜 := ℝ) k) h =
      ∑ k : Fin n, (f (p (k.val + 1)) - f (p k.val) - g k x * h k) := by
    have hsum_eq : ∑ k : Fin n, (f (p (k.val + 1)) - f (p k.val)) = f (p n) - f (p 0) := by
      have htele_gen : ∀ m ≤ n,
          ∑ k : Fin m, (f (p (k.val + 1)) - f (p k.val)) = f (p m) - f (p 0) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (Nat.le_of_succ_le hm)]
          ring
      exact htele_gen n le_rfl
    have hlin : (∑ k : Fin n, g k x • EuclideanSpace.proj (𝕜 := ℝ) k) h =
        ∑ k : Fin n, g k x * h k := by
      simp [smul_eq_mul]
    rw [Finset.sum_sub_distrib, hsum_eq, hp0, hpn, hlin]
  rw [Real.norm_eq_abs, htele]
  calc |∑ k : Fin n, (f (p (k.val + 1)) - f (p k.val) - g k x * h k)|
      ≤ ∑ k : Fin n, |f (p (k.val + 1)) - f (p k.val) - g k x * h k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, (c / (2 * n)) * |h k| := Finset.sum_le_sum fun k _ ↦ hstep_bound k
    _ ≤ ∑ _k : Fin n, (c / (2 * n)) * ‖h‖ := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h k
    _ = (c / 2) * ‖h‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)

/-- On an open set `U ⊆ ℝⁿ × ℝ`, if `f` has continuous spatial Fréchet derivative `L_x` and
continuous temporal derivative `L_t`, then `f` is jointly Fréchet differentiable on `U`. -/
theorem hasFDerivAt_prod_of_space_time {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {L_x : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {L_t : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hLx_cont : ContinuousOn L_x U) (hLt_cont : ContinuousOn L_t U)
    (hfx : ∀ z ∈ U, HasFDerivAt (fun y ↦ f (y, z.2)) (L_x z) z.1)
    (hft : ∀ z ∈ U, HasDerivAt (fun s ↦ f (z.1, s)) (L_t z) z.2)
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z ∈ U) :
    HasFDerivAt f
      ((L_x z).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) +
       L_t z • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r, hr, hballU⟩ := Metric.isOpen_iff.mp hU z hz
  have hcx : ContinuousAt L_x z := hLx_cont.continuousAt (hU.mem_nhds hz)
  have hct : ContinuousAt L_t z := hLt_cont.continuousAt (hU.mem_nhds hz)
  have hδx : ∀ᶠ w in 𝓝 z, ‖L_x w - L_x z‖ ≤ c / 2 := by
    filter_upwards [(Metric.continuousAt_iff'.mp hcx) (c / 2) (by positivity)] with w hw
    exact ((dist_eq_norm (L_x w) (L_x z)).symm ▸ hw).le
  have hδt : ∀ᶠ w in 𝓝 z, |L_t w - L_t z| ≤ c / 2 := by
    have hct' : ContinuousAt (fun w ↦ L_t w) z := hct
    filter_upwards [(Metric.continuousAt_iff'.mp hct') (c / 2) (by positivity)] with w hw
    simpa [Real.dist_eq] using hw.le
  obtain ⟨δ, hδ, hball_δ⟩ := Metric.nhds_basis_ball.mem_iff.mp (hδx.and hδt)
  let δ' := min δ r
  have hδ'_pos : 0 < δ' := lt_min hδ hr
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n) × ℝ) hδ'_pos] with h hh
  have hh_norm : ‖h‖ < δ' := by simpa [mem_ball, dist_zero_right] using hh
  have hseg1 : ∀ θ ∈ Icc (0 : ℝ) 1, (z.1 + θ • h.1, z.2) ∈ U := fun θ hθ ↦ by
    apply hballU
    rw [mem_ball, dist_eq_norm]
    have hdiff : (z.1 + θ • h.1, z.2) - z = (θ • h.1, 0) := by ext <;> simp
    rw [hdiff, Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg hθ.1]
    simp only [max_eq_left (mul_nonneg hθ.1 (norm_nonneg h.1))]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (norm_fst_le h)).trans_lt
      (hh_norm.trans_le (min_le_right _ _))
  have hseg2 : ∀ θ ∈ Icc (0 : ℝ) 1, (z.1 + h.1, z.2 + θ * h.2) ∈ U := fun θ hθ ↦ by
    apply hballU
    rw [mem_ball, dist_eq_norm]
    have hdiff : (z.1 + h.1, z.2 + θ * h.2) - z = (h.1, θ * h.2) := by ext <;> simp
    rw [hdiff, Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ.1]
    have h2 : θ * |h.2| ≤ ‖h‖ :=
      (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans
        (by simpa [Real.norm_eq_abs] using norm_snd_le h)
    exact (max_lt ((norm_fst_le h).trans_lt hh_norm) (h2.trans_lt hh_norm)).trans_le
      (min_le_right _ _)
  have h1_est : |f (z.1 + h.1, z.2) - f z - L_x z h.1| ≤ (c / 2) * ‖h‖ := by
    let φ₁ : ℝ → ℝ := fun θ ↦ f (z.1 + θ • h.1, z.2) - θ * L_x z h.1
    have hφ₁_d : ∀ θ ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ₁ ((L_x (z.1 + θ • h.1, z.2) - L_x z) h.1) θ := fun θ hθ ↦ by
      have hl : HasDerivAt (fun τ ↦ z.1 + τ • h.1) h.1 θ := by
        simpa using ((hasDerivAt_id θ).smul_const h.1).const_add z.1
      have hd := (hfx (z.1 + θ • h.1, z.2) (hseg1 θ hθ)).comp_hasDerivAt θ hl
      have hlin : HasDerivAt (fun τ ↦ τ * L_x z h.1) (L_x z h.1) θ := by
        simpa using (hasDerivAt_id θ).mul_const (L_x z h.1)
      exact (hd.sub hlin).congr_deriv rfl
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun θ hθ ↦ (hφ₁_d θ hθ).hasDerivWithinAt)
      (fun θ hθ ↦ by
        have hmem_δ : (z.1 + θ • h.1, z.2) ∈ ball z δ := by
          rw [mem_ball, dist_eq_norm]
          have hdiff : (z.1 + θ • h.1, z.2) - z = (θ • h.1, 0) := by ext <;> simp
          rw [hdiff, Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg hθ.1]
          simp only [max_eq_left (mul_nonneg hθ.1 (norm_nonneg h.1))]
          exact ((mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (norm_fst_le h)).trans_lt
            (hh_norm.trans_le (min_le_left _ _))
        rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
        calc ‖(L_x (z.1 + θ • h.1, z.2) - L_x z) h.1‖
            ≤ ‖L_x (z.1 + θ • h.1, z.2) - L_x z‖ * ‖h.1‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (c / 2) * ‖h‖ :=
              mul_le_mul (hball_δ hmem_δ).1 (norm_fst_le h) (norm_nonneg _) (by positivity))
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have h0 : φ₁ 0 = f z := by simp [φ₁]
    have h1 : φ₁ 1 = f (z.1 + h.1, z.2) - L_x z h.1 := by simp [φ₁]
    rw [h0, h1, sub_zero, Real.norm_eq_abs, norm_one, mul_one] at hmvt
    rwa [show f (z.1 + h.1, z.2) - L_x z h.1 - f z = f (z.1 + h.1, z.2) - f z - L_x z h.1 by ring]
      at hmvt
  have h2_est : |f (z.1 + h.1, z.2 + h.2) - f (z.1 + h.1, z.2) - L_t z * h.2| ≤ (c / 2) * ‖h‖ := by
    let φ₂ : ℝ → ℝ := fun θ ↦ f (z.1 + h.1, z.2 + θ * h.2) - θ * (L_t z * h.2)
    have hφ₂_d : ∀ θ ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ₂ (h.2 * (L_t (z.1 + h.1, z.2 + θ * h.2) - L_t z)) θ := fun θ hθ ↦ by
      have hd0 : HasDerivAt (fun s ↦ f (z.1 + h.1, s))
          (L_t (z.1 + h.1, z.2 + θ * h.2)) (z.2 + θ * h.2) :=
        hft (z.1 + h.1, z.2 + θ * h.2) (hseg2 θ hθ)
      have hl : HasDerivAt (fun τ ↦ z.2 + τ * h.2) h.2 θ := by
        simpa using ((hasDerivAt_id θ).mul_const h.2).const_add z.2
      have hlin : HasDerivAt (fun τ ↦ τ * (L_t z * h.2)) (L_t z * h.2) θ := by
        simpa using (hasDerivAt_id θ).mul_const (L_t z * h.2)
      have hd_comp : HasDerivAt ((fun s : ℝ ↦ f (z.1 + h.1, s)) ∘ (fun τ : ℝ ↦ z.2 + τ * h.2))
          (L_t (z.1 + h.1, z.2 + θ * h.2) * h.2) θ := hd0.comp θ hl
      have hd_sub : HasDerivAt φ₂ (L_t (z.1 + h.1, z.2 + θ * h.2) * h.2 - L_t z * h.2) θ :=
        hd_comp.sub hlin
      exact hd_sub.congr_deriv (by ring)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun θ hθ ↦ (hφ₂_d θ hθ).hasDerivWithinAt)
      (fun θ hθ ↦ by
        have hmem_δ : (z.1 + h.1, z.2 + θ * h.2) ∈ ball z δ := by
          rw [mem_ball, dist_eq_norm]
          have hdiff : (z.1 + h.1, z.2 + θ * h.2) - z = (h.1, θ * h.2) := by ext <;> simp
          rw [hdiff, Prod.norm_def]
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ.1]
          have h2 : θ * |h.2| ≤ ‖h‖ :=
            (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans
              (by simpa [Real.norm_eq_abs] using norm_snd_le h)
          exact (max_lt ((norm_fst_le h).trans_lt hh_norm) (h2.trans_lt hh_norm)).trans_le
            (min_le_left _ _)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_snd_le h) (hball_δ hmem_δ).2
          (abs_nonneg _) (norm_nonneg _) |>.trans_eq (mul_comm _ _))
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have h0 : φ₂ 0 = f (z.1 + h.1, z.2) := by simp [φ₂]
    have h1 : φ₂ 1 = f (z.1 + h.1, z.2 + h.2) - L_t z * h.2 := by simp [φ₂]
    rw [h0, h1, sub_zero, Real.norm_eq_abs, norm_one, mul_one] at hmvt
    rwa [show f (z.1 + h.1, z.2 + h.2) - L_t z * h.2 - f (z.1 + h.1, z.2) =
      f (z.1 + h.1, z.2 + h.2) - f (z.1 + h.1, z.2) - L_t z * h.2 by ring] at hmvt
  rw [Real.norm_eq_abs]
  have hsplit : f (z + h) - f z -
      ((L_x z).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) +
        L_t z • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) h =
      (f (z.1 + h.1, z.2) - f z - L_x z h.1) +
      (f (z.1 + h.1, z.2 + h.2) - f (z.1 + h.1, z.2) - L_t z * h.2) := by
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul]
    change f (z.1 + h.1, z.2 + h.2) - f z - (L_x z h.1 + L_t z * h.2) = _
    ring
  rw [hsplit]
  calc |(f (z.1 + h.1, z.2) - f z - L_x z h.1) +
        (f (z.1 + h.1, z.2 + h.2) - f (z.1 + h.1, z.2) - L_t z * h.2)|
      ≤ |f (z.1 + h.1, z.2) - f z - L_x z h.1| +
        |f (z.1 + h.1, z.2 + h.2) - f (z.1 + h.1, z.2) - L_t z * h.2| := abs_add_le _ _
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := add_le_add h1_est h2_est
    _ = c * ‖h‖ := by ring

private def stDirVec {n : ℕ} : Option (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ
  | none => (0, 1)
  | some i => (EuclideanSpace.single i 1, 0)

private def stDirCoeff {n : ℕ} (v : EuclideanSpace ℝ (Fin n) × ℝ) : Option (Fin n) → ℝ
  | none => v.2
  | some i => v.1 i

private lemma stDirVec_sum_decomp {n : ℕ} (v : EuclideanSpace ℝ (Fin n) × ℝ) :
    v = ∑ d : Option (Fin n), stDirCoeff v d • stDirVec d := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · ext i
    simp [stDirCoeff, stDirVec, Prod.fst_sum, Pi.single_apply]
  · simp [stDirCoeff, stDirVec, Prod.snd_sum]

private lemma abs_stDirCoeff_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n) × ℝ)
    (d : Option (Fin n)) :
    |stDirCoeff v d| ≤ ‖v‖ := by
  cases d with
  | none =>
    simpa [stDirCoeff, Real.norm_eq_abs] using norm_snd_le v
  | some i =>
    have h1 : |v.1 i| ≤ ‖v.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v.1 i
    exact h1.trans (norm_fst_le v)

private def coordSplit {n m : ℕ} (σ : Fin m → Option (Fin n)) : List (Fin n) × ℕ :=
  ((List.ofFn σ).filterMap id, (List.ofFn σ).count none)

private lemma coordSplit_perm {n m : ℕ} (σ : Fin m → Option (Fin n)) :
    (List.ofFn σ).Perm
      (List.replicate (coordSplit σ).2 none ++ (coordSplit σ).1.map some) := by
  have hgen : ∀ l : List (Option (Fin n)),
      l.Perm (List.replicate (l.count none) none ++ (l.filterMap id).map some) := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      cases d with
      | none =>
        simpa [List.count_cons, List.filterMap_cons, List.replicate_succ] using ih.cons none
      | some i =>
        have hp := ih.cons (some i)
        simpa [List.count_cons, List.filterMap_cons] using
          hp.trans (List.perm_middle.symm)
  exact hgen (List.ofFn σ)

private def dirBasisMulti {n m : ℕ} (σ : Fin m → Option (Fin n)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ ∏ k : Fin m, stDirCoeff (v k) (σ k)
      map_update_add' := fun v k x y ↦ by
        simp only [Function.update_apply]
        have hsum : ∀ j : Fin m, stDirCoeff (if j = k then x + y else v j) (σ j) =
            if j = k then stDirCoeff x (σ k) + stDirCoeff y (σ k) else stDirCoeff (v j) (σ j) := by
          intro j; split_ifs with h
          · subst h; cases σ j <;> rfl
          · rfl
        have h1 : ∀ j : Fin m, stDirCoeff (if j = k then x else v j) (σ j) =
            if j = k then stDirCoeff x (σ k) else stDirCoeff (v j) (σ j) := by
          intro j; split_ifs with h
          · subst h; rfl
          · rfl
        have h2 : ∀ j : Fin m, stDirCoeff (if j = k then y else v j) (σ j) =
            if j = k then stDirCoeff y (σ k) else stDirCoeff (v j) (σ j) := by
          intro j; split_ifs with h
          · subst h; rfl
          · rfl
        simp_rw [hsum, h1, h2]
        rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k)
            (fun j ↦ if j = k then stDirCoeff x (σ k) + stDirCoeff y (σ k)
              else stDirCoeff (v j) (σ j)),
          Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k)
            (fun j ↦ if j = k then stDirCoeff x (σ k) else stDirCoeff (v j) (σ j)),
          Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k)
            (fun j ↦ if j = k then stDirCoeff y (σ k) else stDirCoeff (v j) (σ j))]
        have hrest : ∀ z : ℝ,
            ∏ j ∈ Finset.univ \ {k}, (if j = k then z else stDirCoeff (v j) (σ j)) =
            ∏ j ∈ Finset.univ \ {k}, stDirCoeff (v j) (σ j) := fun z ↦
          Finset.prod_congr rfl fun j hj ↦ by
            have hne : j ≠ k := by simpa using (Finset.mem_sdiff.mp hj).2
            simp [hne]
        simp only [↓reduceIte, hrest]; ring
      map_update_smul' := fun v k c x ↦ by
        simp only [Function.update_apply, smul_eq_mul]
        have hsm : ∀ j : Fin m, stDirCoeff (if j = k then c • x else v j) (σ j) =
            if j = k then c * stDirCoeff x (σ k) else stDirCoeff (v j) (σ j) := by
          intro j; split_ifs with h
          · subst h; cases σ j <;> rfl
          · rfl
        have h1 : ∀ j : Fin m, stDirCoeff (if j = k then x else v j) (σ j) =
            if j = k then stDirCoeff x (σ k) else stDirCoeff (v j) (σ j) := by
          intro j; split_ifs with h
          · subst h; rfl
          · rfl
        simp_rw [hsm, h1]
        rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k)
            (fun j ↦ if j = k then c * stDirCoeff x (σ k) else stDirCoeff (v j) (σ j)),
          Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k)
            (fun j ↦ if j = k then stDirCoeff x (σ k) else stDirCoeff (v j) (σ j))]
        have hrest : ∀ z : ℝ,
            ∏ j ∈ Finset.univ \ {k}, (if j = k then z else stDirCoeff (v j) (σ j)) =
            ∏ j ∈ Finset.univ \ {k}, stDirCoeff (v j) (σ j) := fun z ↦
          Finset.prod_congr rfl fun j hj ↦ by
            have hne : j ≠ k := by simpa using (Finset.mem_sdiff.mp hj).2
            simp [hne]
        simp only [↓reduceIte, hrest, RingHom.id_apply]; ring }
    1 fun v ↦ by
      rw [one_mul, Real.norm_eq_abs]
      change |∏ k : Fin m, stDirCoeff (v k) (σ k)| ≤ ∏ k : Fin m, ‖v k‖
      rw [Finset.abs_prod]
      gcongr with k _
      exact abs_stDirCoeff_le_norm (v k) (σ k)

/-- From continuous space-time partial derivatives `W L k` on `S × Ico 0 T` satisfying the
coordinate derivative equations on `U_int × Ioo 0 T`, produces `ContDiffOn ℝ ∞ (uncurry u)` on
`U_int × Ioo 0 T` and continuous `iteratedFDeriv` extensions `D m` on `S × Ico 0 T`. -/
theorem exists_contDiffOn_and_iteratedFDeriv_of_partialDerivs
    {S U_int : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U_int) (hUS : U_int ⊆ S)
    {T : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {W : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hW0 : ∀ x ∈ S, ∀ t ∈ Ico (0 : ℝ) T, W [] 0 x t = u x t)
    (hW_cont : ∀ L k, ContinuousOn (uncurry (W L k)) (S ×ˢ Ico (0 : ℝ) T))
    (hW_dx : ∀ L k i, ∀ x ∈ U_int, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ W L k (x + s • EuclideanSpace.single i 1) t) (W (i :: L) k x t) 0)
    (hW_dt : ∀ L k, ∀ x ∈ U_int, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ W L k x s) (W L (k + 1) x t) t) :
    ∃ D : ∀ m : ℕ, EuclideanSpace ℝ (Fin n) × ℝ →
        ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ,
      (∀ m, ContinuousOn (D m) (S ×ˢ Ico (0 : ℝ) T)) ∧
      ContDiffOn ℝ ∞ (uncurry u) (U_int ×ˢ Ioo (0 : ℝ) T) ∧
      (∀ m, ∀ z ∈ U_int ×ˢ Ioo (0 : ℝ) T, D m z = iteratedFDeriv ℝ m (uncurry u) z) ∧
      (∀ z ∈ S ×ˢ Ico (0 : ℝ) T, D 0 z ![] = u z.1 z.2) := by
  let D : ∀ m : ℕ, EuclideanSpace ℝ (Fin n) × ℝ →
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ :=
    fun m z ↦ ∑ σ : Fin m → Option (Fin n),
      W (coordSplit σ).1 (coordSplit σ).2 z.1 z.2 • dirBasisMulti σ
  have hU_sub : U_int ×ˢ Ioo (0 : ℝ) T ⊆ S ×ˢ Ico (0 : ℝ) T :=
    Set.prod_mono hUS Ioo_subset_Ico_self
  have hUI_open : IsOpen (U_int ×ˢ Ioo (0 : ℝ) T) := hU_open.prod isOpen_Ioo
  have hW_cd : ∀ (m : ℕ) (L : List (Fin n)) (k : ℕ),
      ContDiffOn ℝ m (uncurry (W L k)) (U_int ×ˢ Ioo (0 : ℝ) T) := by
    intro m
    induction m with
    | zero =>
      intro L k
      exact contDiffOn_zero.mpr ((hW_cont L k).mono hU_sub)
    | succ m ih =>
      intro L k
      have hfd_eq : ∀ z ∈ U_int ×ˢ Ioo (0 : ℝ) T, HasFDerivAt (uncurry (W L k))
          (∑ i : Fin n, W (i :: L) k z.1 z.2 •
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) +
           W L (k + 1) z.1 z.2 •
            ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) z := by
        intro z hz
        have hfx_z : ∀ w ∈ U_int ×ˢ Ioo (0 : ℝ) T,
            HasFDerivAt (fun y ↦ W L k y w.2)
              (∑ i : Fin n, W (i :: L) k w.1 w.2 • EuclideanSpace.proj (𝕜 := ℝ) i) w.1 := by
          intro w hw
          refine hasFDerivAt_of_continuous_coord_deriv (f := fun y ↦ W L k y w.2)
            (g := fun i x ↦ W (i :: L) k x w.2) hU_open (fun i ↦ ?_) (fun i x hx ↦ ?_) hw.1
          · exact ((hW_cont (i :: L) k).comp (continuous_id.prodMk continuous_const).continuousOn
              fun x hx ↦ ⟨hUS hx, Ioo_subset_Ico_self hw.2⟩)
          · exact hW_dx L k i x hx w.2 hw.2
        have hLx_cont : ContinuousOn
            (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
              ∑ i : Fin n, W (i :: L) k w.1 w.2 • EuclideanSpace.proj (𝕜 := ℝ) i)
            (U_int ×ˢ Ioo (0 : ℝ) T) := by
          have hterm : ∀ i : Fin n, ContinuousOn
              (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
                W (i :: L) k w.1 w.2 • EuclideanSpace.proj (𝕜 := ℝ) i)
              (U_int ×ˢ Ioo (0 : ℝ) T) := fun i ↦
            ((hW_cont (i :: L) k).mono hU_sub).smul continuousOn_const
          classical
          have hgen : ∀ s : Finset (Fin n), ContinuousOn
              (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
                ∑ i ∈ s, W (i :: L) k w.1 w.2 • EuclideanSpace.proj (𝕜 := ℝ) i)
              (U_int ×ˢ Ioo (0 : ℝ) T) := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simpa using continuousOn_const
            | insert i s hi ih_s =>
              simp only [Finset.sum_insert hi]
              exact (hterm i).add ih_s
          exact hgen Finset.univ
        have hLt_cont : ContinuousOn (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ W L (k + 1) w.1 w.2)
            (U_int ×ˢ Ioo (0 : ℝ) T) :=
          (hW_cont L (k + 1)).mono hU_sub
        have hprod := hasFDerivAt_prod_of_space_time (f := uncurry (W L k))
          hUI_open hLx_cont hLt_cont hfx_z (fun w hw ↦ hW_dt L k w.1 hw.1 w.2 hw.2) hz
        refine hprod.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro v
        simp only [_root_.add_apply, FunLike.coe_sum, FunLike.coe_smul,
          ContinuousLinearMap.coe_comp, Finset.sum_apply, Pi.smul_apply, Function.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', EuclideanSpace.proj,
          PiLp.proj_apply, smul_eq_mul]
      rw [show (((m + 1 : ℕ) : WithTop ℕ∞)) = (m : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_fderivWithin (𝕜 := ℝ) hUI_open.uniqueDiffOn]
      refine ⟨fun z hz ↦ (hfd_eq z hz).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      · have heq_on : EqOn (fderivWithin ℝ (uncurry (W L k)) (U_int ×ˢ Ioo (0 : ℝ) T))
            (fun z ↦ ∑ i : Fin n, W (i :: L) k z.1 z.2 •
              ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
                (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) +
             W L (k + 1) z.1 z.2 •
              ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
            (U_int ×ˢ Ioo (0 : ℝ) T) := fun z hz ↦ by
          rw [fderivWithin_eq_fderiv (hUI_open.uniqueDiffWithinAt hz)
            (hfd_eq z hz).differentiableAt, (hfd_eq z hz).fderiv]
        refine ContDiffOn.congr ?_ heq_on
        refine (ContDiffOn.sum fun i _ ↦ (ih (i :: L) k).smul contDiffOn_const).add
          ((ih L (k + 1)).smul contDiffOn_const)
  have hu_cd : ContDiffOn ℝ ∞ (uncurry u) (U_int ×ˢ Ioo (0 : ℝ) T) := by
    rw [contDiffOn_infty]
    intro m
    have heq_u : EqOn (uncurry (W [] 0)) (uncurry u) (U_int ×ˢ Ioo (0 : ℝ) T) := fun z hz ↦
      hW0 z.1 (hUS hz.1) z.2 (Ioo_subset_Ico_self hz.2)
    exact (hW_cd m [] 0).congr heq_u.symm
  have hW_parDeriv : ∀ (L : List (Fin n)) (k : ℕ)
      (z : EuclideanSpace ℝ (Fin n) × ℝ), z ∈ U_int ×ˢ Ioo (0 : ℝ) T →
      iteratedFDerivAlong ℝ ((List.replicate k none ++ L.map some).map stDirVec)
        (uncurry (W [] 0)) z = W L k z.1 z.2 := by
    intro L k z hz
    have hu_w : ContDiffOn ℝ ∞ (uncurry (W [] 0)) (U_int ×ˢ Ioo (0 : ℝ) T) := by
      rw [contDiffOn_infty]; intro m; exact hW_cd m [] 0
    have h1 : ∀ (L' : List (Fin n)) (w : EuclideanSpace ℝ (Fin n) × ℝ),
        w ∈ U_int ×ˢ Ioo (0 : ℝ) T →
        iteratedFDerivAlong ℝ ((L'.map some).map stDirVec) (uncurry (W [] 0)) w =
          W L' 0 w.1 w.2 := by
      intro L'
      induction L' with
      | nil => intro w _; simp [iteratedFDerivAlong_nil, uncurry]
      | cons i L' ihL =>
        intro w hw
        rw [List.map_cons, List.map_cons, iteratedFDerivAlong_cons_apply]
        have hcd1 : ContDiffAt ℝ ∞
            (iteratedFDerivAlong ℝ ((L'.map some).map stDirVec) (uncurry (W [] 0))) w :=
          (hu_w.contDiffAt (hUI_open.mem_nhds hw)).iteratedFDerivAlong _ (by simp)
        have hsp : HasDerivAt (fun s : ℝ ↦ w.1 + s • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) 0 := by
          simpa using
            ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add w.1
        have hline : HasFDerivAt (fun s : ℝ ↦ (w.1 + s • EuclideanSpace.single i (1 : ℝ), w.2))
            ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).prod 0)
            0 :=
          HasFDerivAt.prodMk hsp.hasFDerivAt (hasFDerivAt_const w.2 0)
        have hd_par : HasDerivAt (fun s : ℝ ↦
              iteratedFDerivAlong ℝ ((L'.map some).map stDirVec) (uncurry (W [] 0))
                (w.1 + s • EuclideanSpace.single i 1, w.2))
            (fderiv ℝ (iteratedFDerivAlong ℝ ((L'.map some).map stDirVec) (uncurry (W [] 0)))
              w (stDirVec (some i))) 0 := by
          have hfd_w : HasFDerivAt
              (iteratedFDerivAlong ℝ ((L'.map some).map stDirVec) (uncurry (W [] 0)))
              (fderiv ℝ (iteratedFDerivAlong ℝ ((L'.map some).map stDirVec) (uncurry (W [] 0))) w)
              (w.1 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ), w.2) := by
            simpa using (hcd1.differentiableAt (by simp)).hasFDerivAt
          have hd0 := (hfd_w.comp (0 : ℝ) hline).hasDerivAt
          simpa [Function.comp_def, stDirVec] using hd0
        have hev : (fun s : ℝ ↦
              iteratedFDerivAlong ℝ ((L'.map some).map stDirVec) (uncurry (W [] 0))
                (w.1 + s • EuclideanSpace.single i 1, w.2)) =ᶠ[𝓝 0]
            fun s : ℝ ↦ W L' 0 (w.1 + s • EuclideanSpace.single i 1) w.2 := by
          have hmem : {s : ℝ | (w.1 + s • EuclideanSpace.single i 1, w.2) ∈
              U_int ×ˢ Ioo (0 : ℝ) T} ∈ 𝓝 (0 : ℝ) := by
            have hc : Continuous (fun s : ℝ ↦ (w.1 + s • EuclideanSpace.single i 1, w.2)) :=
              (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
            exact hc.continuousAt.preimage_mem_nhds (by simpa using hUI_open.mem_nhds hw)
          filter_upwards [hmem] with s hs
          exact ihL _ hs
        have hd_w := hW_dx L' 0 i w.1 hw.1 w.2 hw.2
        exact hd_par.unique (hd_w.congr_of_eventuallyEq hev)
    induction k generalizing z with
    | zero => simpa using h1 L z hz
    | succ k ihk =>
      rw [List.replicate_succ, List.cons_append, List.map_cons, iteratedFDerivAlong_cons_apply]
      have hcd1 : ContDiffAt ℝ ∞
          (iteratedFDerivAlong ℝ ((List.replicate k none ++ L.map some).map stDirVec)
            (uncurry (W [] 0))) z :=
        (hu_w.contDiffAt (hUI_open.mem_nhds hz)).iteratedFDerivAlong _ (by simp)
      have hline : HasFDerivAt (fun s : ℝ ↦ (z.1, s))
          (ContinuousLinearMap.prod 0 (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) z.2 :=
        HasFDerivAt.prodMk (hasFDerivAt_const z.1 z.2) (hasDerivAt_id z.2).hasFDerivAt
      have hd_par : HasDerivAt
          (fun s : ℝ ↦
            iteratedFDerivAlong ℝ ((List.replicate k none ++ L.map some).map stDirVec)
              (uncurry (W [] 0)) (z.1, s))
          (fderiv ℝ (iteratedFDerivAlong ℝ ((List.replicate k none ++ L.map some).map stDirVec)
              (uncurry (W [] 0))) z (stDirVec none)) z.2 := by
        have hd0 := ((hcd1.differentiableAt (by simp)).hasFDerivAt.comp z.2 hline).hasDerivAt
        simpa [Function.comp_def, stDirVec] using hd0
      have hev :
          (fun s : ℝ ↦
            iteratedFDerivAlong ℝ ((List.replicate k none ++ L.map some).map stDirVec)
              (uncurry (W [] 0)) (z.1, s)) =ᶠ[𝓝 z.2]
          fun s : ℝ ↦ W L k z.1 s := by
        have hmem : {s : ℝ | (z.1, s) ∈ U_int ×ˢ Ioo (0 : ℝ) T} ∈ 𝓝 z.2 :=
          (continuous_const.prodMk continuous_id).continuousAt (hUI_open.mem_nhds hz)
        filter_upwards [hmem] with s hs
        exact ihk _ hs
      have hd_w := hW_dt L k z.1 hz.1 z.2 hz.2
      exact hd_par.unique (hd_w.congr_of_eventuallyEq hev)
  refine ⟨D, fun m ↦ ?_, hu_cd, fun m z hz ↦ ?_, fun z hz ↦ ?_⟩
  · classical
    have hgen : ∀ s : Finset (Fin m → Option (Fin n)), ContinuousOn
        (fun z ↦ ∑ σ ∈ s, W (coordSplit σ).1 (coordSplit σ).2 z.1 z.2 • dirBasisMulti σ)
        (S ×ˢ Ico (0 : ℝ) T) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert σ s hσ ih_s =>
        simp only [Finset.sum_insert hσ]
        exact (((hW_cont (coordSplit σ).1 (coordSplit σ).2).smul continuousOn_const)).add ih_s
    exact hgen Finset.univ
  · ext v
    have hzu : ContDiffAt ℝ ∞ (uncurry u) z := hu_cd.contDiffAt (hUI_open.mem_nhds hz)
    have hv_eq : v = fun k ↦ ∑ d : Option (Fin n), stDirCoeff (v k) d • stDirVec d := by
      funext k; exact stDirVec_sum_decomp (v k)
    dsimp only [D]
    rw [sum_apply]
    conv_rhs => rw [hv_eq, ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [_root_.smul_apply, smul_eq_mul]
    rw [ContinuousMultilinearMap.map_smul_univ]
    have hbasis : iteratedFDeriv ℝ m (uncurry u) z (fun k ↦ stDirVec (σ k)) =
        W (coordSplit σ).1 (coordSplit σ).2 z.1 z.2 := by
      rw [← hzu.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (by simp),
        show List.ofFn (fun k ↦ stDirVec (σ k)) = (List.ofFn σ).map stDirVec by
          rw [List.map_ofFn]; rfl]
      have hev_u : uncurry u =ᶠ[𝓝 z] uncurry (W [] 0) :=
        Filter.eventually_of_mem (hUI_open.mem_nhds hz) fun w hw ↦
          (hW0 w.1 (hUS hw.1) w.2 (Ioo_subset_Ico_self hw.2)).symm
      have heq_qb :
          iteratedFDerivAlong ℝ ((List.ofFn σ).map stDirVec) (uncurry u) z =
          iteratedFDerivAlong ℝ ((List.ofFn σ).map stDirVec) (uncurry (W [] 0)) z :=
        (hev_u.iteratedFDerivAlong ((List.ofFn σ).map stDirVec)).self_of_nhds
      rw [heq_qb]
      have hcd_w : ContDiffAt ℝ ∞ (uncurry (W [] 0)) z :=
        (contDiffOn_infty.mpr fun j ↦ hW_cd j [] 0).contDiffAt (hUI_open.mem_nhds hz)
      rw [((coordSplit_perm σ).map stDirVec).iteratedFDerivAlong_eq_of_contDiffAt hcd_w (by simp)]
      exact hW_parDeriv (coordSplit σ).1 (coordSplit σ).2 z hz
    rw [hbasis, mul_comm]
    rfl
  · dsimp only [D]
    rw [Fintype.sum_unique]
    simp only [coordSplit, List.ofFn_zero, List.filterMap_nil, List.count_nil,
      _root_.smul_apply, smul_eq_mul, dirBasisMulti, MultilinearMap.coe_mkContinuous,
      MultilinearMap.coe_mk]
    have hprod_empty : ∀ f : Fin 0 → Option (Fin n),
        (∏ k : Fin 0, stDirCoeff (![] k) (f k)) = 1 := fun _ ↦ Finset.prod_empty
    rw [hprod_empty, mul_one]
    exact hW0 z.1 hz.1 z.2 hz.2

end PartialDerivBridge

/-! ### Section 2: `ArzelaAscoli` limit extraction in `ParabolicC2HolderSpace (1/2)` -/

section ArzelaAscoliLimit

variable {n : ℕ}

private lemma boundedContinuousFunction_subseq_of_compact_holder
    {K : Type*} [MetricSpace K] [CompactSpace K]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {α : ℝ≥0} (hα : 0 < α) {M : ℝ} (hM : 0 ≤ M)
    (f : ℕ → K →ᵇ Y)
    (hbd : ∀ k p, ‖f k p‖ ≤ M)
    (hhold : ∀ k p q, ‖f k p - f k q‖ ≤ M * dist p q ^ (α : ℝ)) :
    ∃ (φ : ℕ → ℕ) (f_lim : K →ᵇ Y),
      StrictMono φ ∧ Tendsto (fun k ↦ f (φ k)) atTop (𝓝 f_lim) := by
  let S : Set Y := closedBall 0 M
  have hS : IsCompact S := isCompact_closedBall 0 M
  let A : Set (K →ᵇ Y) := range f
  have hin : ∀ (g : K →ᵇ Y) (p : K), g ∈ A → g p ∈ S := by
    rintro g p ⟨k, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact hbd k p
  have hequi : Equicontinuous ((↑) : A → K → Y) := by
    rw [Equicontinuous]
    intro p
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hδ_pos : 0 < (ε / (M + 1)) ^ ((α : ℝ)⁻¹) := by positivity
    refine ⟨(ε / (M + 1)) ^ ((α : ℝ)⁻¹), hδ_pos, fun q hpq ⟨g, k, hk⟩ ↦ ?_⟩
    subst hk
    rw [dist_eq_norm]
    have hpq_rpow : dist q p ^ (α : ℝ) < ((ε / (M + 1)) ^ ((α : ℝ)⁻¹)) ^ (α : ℝ) :=
      Real.rpow_lt_rpow dist_nonneg hpq (NNReal.coe_pos.mpr hα)
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (NNReal.coe_pos.mpr hα).ne',
      Real.rpow_one] at hpq_rpow
    change ‖(f k) p - (f k) q‖ < ε
    rw [norm_sub_rev]
    calc ‖f k q - f k p‖ ≤ M * dist q p ^ (α : ℝ) := hhold k q p
      _ ≤ (M + 1) * dist q p ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
      _ < (M + 1) * (ε / (M + 1)) := by gcongr
      _ = ε := by field_simp
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli S hS A hin hequi
  have hmem : ∀ k, f k ∈ closure A := fun k ↦ subset_closure ⟨k, rfl⟩
  obtain ⟨f_lim, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hmem
  exact ⟨φ, f_lim, hφ, hlim⟩

private lemma hasDerivWithinAt_timeExtension_of_uniform_limit
    {τ : ℝ} (hτ : 0 < τ)
    (W : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (u_inf ut_inf : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ ℝ)
    (hu_lim : Tendsto (fun k ↦ valueL (W k)) atTop (𝓝 u_inf))
    (hut_lim : Tendsto (fun k ↦ (timeDerivL (W k)).toBoundedContinuousFunction) atTop (𝓝 ut_inf))
    (x : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ) :
    HasDerivWithinAt (timeExtension hτ.le u_inf x) (ut_inf (slabMk x t)) (Icc 0 τ) t.val := by
  have hint_eq : ∀ s ∈ Icc (0 : ℝ) τ,
      timeExtension hτ.le u_inf x s - timeExtension hτ.le u_inf x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le ut_inf x r := fun s hs ↦ by
    have hk_int : ∀ k, timeExtension hτ.le (valueL (W k)) x s -
        timeExtension hτ.le (valueL (W k)) x 0 =
        ∫ r in (0 : ℝ)..s, timeExtension hτ.le (timeDerivL (W k)) x r := fun k ↦ by
      have hc : ContinuousOn (timeExtension hτ.le (valueL (W k)) x) (Icc 0 s) :=
        ((continuous_timeExtension hτ.le (valueL (W k)).continuous).comp
          (continuous_id.prodMk continuous_const)).continuousOn
      have hd : ∀ r ∈ Ioo 0 s, HasDerivAt (timeExtension hτ.le (valueL (W k)) x)
          (timeExtension hτ.le (timeDerivL (W k)) x r) r := fun r hr ↦ by
        have hr_Icc : r ∈ Icc 0 τ := ⟨hr.1.le, hr.2.le.trans hs.2⟩
        have hd0 := (W k).hasTimeDerivWithinAt x ⟨r, hr_Icc⟩
        simpa [timeExtension_def, projIcc_of_mem hτ.le hr_Icc] using
          hd0.hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))
      have hint : IntervalIntegrable (timeExtension hτ.le (timeDerivL (W k)) x)
          MeasureTheory.volume 0 s :=
        ((continuous_timeExtension hτ.le (timeDerivL (W k)).continuous).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hc hd hint).symm
    have hL_lim : Tendsto (fun k ↦ timeExtension hτ.le (valueL (W k)) x s -
        timeExtension hτ.le (valueL (W k)) x 0) atTop
        (𝓝 (timeExtension hτ.le u_inf x s - timeExtension hτ.le u_inf x 0)) := by
      have h1 := (continuous_eval_const (slabMk x ⟨s, hs⟩)).continuousAt.tendsto.comp hu_lim
      have h0 := (continuous_eval_const
        (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩)).continuousAt.tendsto.comp hu_lim
      simpa [timeExtension_def, projIcc_of_mem hτ.le hs,
        projIcc_of_mem hτ.le (left_mem_Icc.mpr hτ.le)] using h1.sub h0
    have hR_lim : Tendsto (fun k ↦ ∫ r in (0 : ℝ)..s,
        timeExtension hτ.le (timeDerivL (W k)) x r) atTop
        (𝓝 (∫ r in (0 : ℝ)..s, timeExtension hτ.le ut_inf x r)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε' : 0 < ε / (s + 1) := by have := hs.1; positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hut_lim (ε / (s + 1)) hε'
      refine ⟨N, fun k hk ↦ ?_⟩
      have hi1 : IntervalIntegrable (timeExtension hτ.le (timeDerivL (W k)) x)
          MeasureTheory.volume 0 s :=
        ((continuous_timeExtension hτ.le (timeDerivL (W k)).continuous).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s
      have hi2 : IntervalIntegrable (timeExtension hτ.le ut_inf x)
          MeasureTheory.volume 0 s :=
        ((continuous_timeExtension hτ.le ut_inf.continuous).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable 0 s
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
      have hbd : ∀ r ∈ uIoc 0 s, ‖timeExtension hτ.le (timeDerivL (W k)) x r -
          timeExtension hτ.le ut_inf x r‖ ≤ ‖(timeDerivL (W k)).toBoundedContinuousFunction -
            ut_inf‖ := fun r _ ↦ by
        simpa [timeExtension_def] using
          ((timeDerivL (W k)).toBoundedContinuousFunction - ut_inf).norm_coe_le_norm
            (slabMk x (projIcc 0 τ hτ.le r))
      calc ‖∫ r in (0 : ℝ)..s, (timeExtension hτ.le (timeDerivL (W k)) x r -
              timeExtension hτ.le ut_inf x r)‖
          ≤ ‖(timeDerivL (W k)).toBoundedContinuousFunction - ut_inf‖ * |s - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ ≤ ‖(timeDerivL (W k)).toBoundedContinuousFunction - ut_inf‖ * (s + 1) := by
            rw [sub_zero, abs_of_nonneg hs.1]
            exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (s + 1)) * (s + 1) := by
            exact mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hN k hk)
              (by linarith [hs.1])
        _ = ε := by have := hs.1; field_simp
    exact tendsto_nhds_unique hL_lim (hR_lim.congr (fun k ↦ (hk_int k).symm))
  let f_ut : ℝ → ℝ := fun r ↦ ut_inf (slabMk x (projIcc (0 : ℝ) τ hτ.le r))
  have hcont : Continuous f_ut :=
    ut_inf.continuous.comp (continuous_slabMk.comp (Continuous.prodMk continuous_const
      (continuous_projIcc (a := (0 : ℝ)) (b := τ) (h := hτ.le))))
  have ht_fact : Fact (t.val ∈ Icc 0 τ) := ⟨t.property⟩
  have hd_int := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := t.val)
    (s := Icc 0 τ) (t := Icc 0 τ) (hcont.intervalIntegrable 0 t.val)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousWithinAt
  have hd_add := hd_int.const_add (timeExtension hτ.le u_inf x 0)
  have hcongr : EqOn (fun s ↦ timeExtension hτ.le u_inf x 0 + ∫ r in (0 : ℝ)..s, f_ut r)
      (timeExtension hτ.le u_inf x) (Icc 0 τ) := fun s hs ↦ by
    have hfeq : f_ut = timeExtension hτ.le ut_inf x := funext fun r ↦ by
      simp [f_ut, timeExtension_def]
    dsimp only
    rw [hfeq]
    linarith [hint_eq s hs]
  have hd' := hd_add.congr (fun s hs ↦ (hcongr hs).symm) (hcongr t.property).symm
  have hval_eq : f_ut t.val = ut_inf (slabMk x t) := by
    simp [f_ut, projIcc_of_mem hτ.le t.property]
  rwa [hval_eq] at hd'

private lemma holderSpace_of_bounded_holder
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M : ℝ} (hM : 0 ≤ M) (f : X →ᵇ Y)
    (hhold_real : ∀ p q, dist (f p) (f q) ≤ M * dist p q ^ (1 / 2 : ℝ)) :
    ∃ h : HolderSpace (1 / 2 : ℝ≥0) X Y, ∀ p, h p = f p := by
  have hhold : HolderWith (Real.toNNReal M) (1 / 2 : ℝ≥0) f := fun p q ↦ by
    rw [edist_dist, edist_dist]
    calc ENNReal.ofReal (dist (f p) (f q))
        ≤ ENNReal.ofReal (M * dist p q ^ (1 / 2 : ℝ)) := ENNReal.ofReal_le_ofReal (hhold_real p q)
      _ = ((Real.toNNReal M : ℝ≥0) : ℝ≥0∞) *
            ENNReal.ofReal (dist p q) ^ ((1 / 2 : ℝ≥0) : ℝ) := by
          rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
          simp only [ENNReal.ofReal_eq_coe_nnreal hM, Real.toNNReal_of_nonneg hM, NNReal.coe_div,
            NNReal.coe_one, NNReal.coe_ofNat]
  exact ⟨HolderSpace.ofBoundedContinuousFunction f hhold.memHolder, fun p ↦ by
    rw [← HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]⟩

private lemma parabolicC2_vanish_outside_closedBall
    {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (w : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw_supp : ∀ x ∉ closedBall x₀ R, ∀ t : Icc (0 : ℝ) τ, w (slabMk x t) = 0)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) (hp : p.val.space ∉ closedBall x₀ R) :
    w p = 0 ∧ spatialFDerivL w p = 0 ∧
      spatialSecondFDerivL w p = 0 ∧ timeDerivL w p = 0 := by
  have hopen_out : IsOpen (closedBall x₀ R)ᶜ := isClosed_closedBall.isOpen_compl
  have hev_x : (fun y ↦ w (slabMk y (slabTime p))) =ᶠ[𝓝 p.val.space] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hopen_out.mem_nhds hp) fun y hy ↦
      hw_supp y hy (slabTime p)
  have hval0 : w p = 0 := by
    simpa [slabMk_space_slabTime] using hw_supp p.val.space hp (slabTime p)
  have hdx0 : spatialFDerivL w p = 0 := by
    have hfd := (w.hasSpatialFDerivAt (slabTime p) p.val.space).fderiv
    have h0 : fderiv ℝ (fun y ↦ w (slabMk y (slabTime p))) p.val.space = 0 := by
      rw [hev_x.fderiv_eq, fderiv_const_apply]
    rw [← slabMk_space_slabTime p, ← hfd, h0]
  have hev_dx : (fun y ↦ spatialFDerivL w (slabMk y (slabTime p))) =ᶠ[𝓝 p.val.space]
      fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    Filter.eventually_of_mem (hopen_out.mem_nhds hp) fun y hy ↦ by
      have hev_y : (fun z ↦ w (slabMk z (slabTime p))) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hopen_out.mem_nhds hy) fun z hz ↦
          hw_supp z hz (slabTime p)
      have hfd := (w.hasSpatialFDerivAt (slabTime p) y).fderiv
      change (spatialFDerivL w) (slabMk y (slabTime p)) = 0
      rw [← hfd, hev_y.fderiv_eq, fderiv_const_apply]
  have hdxx0 : spatialSecondFDerivL w p = 0 := by
    have hfd := (w.hasSpatialSecondFDerivAt (slabTime p) p.val.space).fderiv
    have h0 : fderiv ℝ (fun y ↦ spatialFDerivL w (slabMk y (slabTime p))) p.val.space = 0 := by
      rw [hev_dx.fderiv_eq, fderiv_const_apply]
    rw [← slabMk_space_slabTime p, ← hfd, h0]
  have hdt0 : timeDerivL w p = 0 := by
    have hcongr : timeExtension hτ.le w p.val.space = fun _ ↦ (0 : ℝ) := funext fun s ↦ by
      rw [timeExtension_def]; exact hw_supp p.val.space hp _
    have hd := w.hasTimeDerivWithinAt p.val.space (slabTime p)
    have hd' : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
        (timeDerivL w (slabMk p.val.space (slabTime p))) (Icc 0 τ) (slabTime p).val := by
      rwa [hcongr] at hd
    have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (0 : ℝ) (Icc 0 τ) (slabTime p).val :=
      hasDerivWithinAt_const _ _ _
    have heq := (hd'.derivWithin (uniqueDiffOn_Icc hτ _ (slabTime p).property)).symm.trans
      (h0.derivWithin (uniqueDiffOn_Icc hτ _ (slabTime p).property))
    simpa [slabMk_space_slabTime] using heq
  exact ⟨hval0, hdx0, hdxx0, hdt0⟩

private lemma global_tendsto_of_res
    {n : ℕ} {τ : ℝ} {K_set : Set (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)}
    {Y : Type} [NormedAddCommGroup Y] [CompleteSpace Y]
    (F : ℕ → slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y)
    (fK : K_set →ᵇ Y)
    (hres : Tendsto (fun k ↦ (F k).compContinuous ⟨Subtype.val, continuous_subtypeVal⟩)
      atTop (𝓝 fK))
    (hout : ∀ k, ∀ p ∉ K_set, F k p = 0) :
    ∃ F_lim : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y,
      Tendsto F atTop (𝓝 F_lim) ∧
      (∀ p : K_set, F_lim p.val = fK p) ∧
      (∀ p ∉ K_set, F_lim p = 0) := by
  let res : (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y) → (K_set →ᵇ Y) :=
    fun f ↦ f.compContinuous ⟨Subtype.val, continuous_subtypeVal⟩
  have hCauchy : CauchySeq F := by
    have hC_res := hres.cauchySeq
    rw [Metric.cauchySeq_iff] at hC_res ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hC_res (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n' hn' ↦ ?_⟩
    have hdist_res := hN m hm n' hn'
    rw [dist_eq_norm] at hdist_res
    rw [dist_eq_norm]
    have hle_half : ‖F m - F n'‖ ≤ ε / 2 := by
      refine BoundedContinuousFunction.norm_le (half_pos hε).le |>.mpr fun p ↦ ?_
      by_cases hp : p ∈ K_set
      · have hpt : ‖res (F m) ⟨p, hp⟩ - res (F n') ⟨p, hp⟩‖ ≤ ‖res (F m) - res (F n')‖ :=
          (res (F m) - res (F n')).norm_coe_le_norm ⟨p, hp⟩
        simpa [res] using hpt.trans hdist_res.le
      · simp [hout m p hp, hout n' p hp, (half_pos hε).le]
    exact hle_half.trans_lt (half_lt_self hε)
  obtain ⟨F_lim, hF_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨F_lim, hF_lim, fun p ↦ ?_, fun p hp ↦ ?_⟩
  · have h1 : Tendsto (fun k ↦ F k p.val) atTop (𝓝 (F_lim p.val)) :=
      (continuous_eval_const p.val).continuousAt.tendsto.comp hF_lim
    have h2 : Tendsto (fun k ↦ res (F k) p) atTop (𝓝 (fK p)) :=
      (continuous_eval_const p).continuousAt.tendsto.comp hres
    exact tendsto_nhds_unique h1 h2
  · have h1 : Tendsto (fun k ↦ F k p) atTop (𝓝 (F_lim p)) :=
      (continuous_eval_const p).continuousAt.tendsto.comp hF_lim
    have h2 : Tendsto (fun k ↦ F k p) atTop (𝓝 (0 : Y)) := by
      simp_rw [hout _ p hp]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2

private lemma extract_parabolic_subseq
    {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {M : ℝ} (hM : 0 ≤ M)
    {K_set : Set (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)} [CompactSpace K_set]
    (W : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hW_bd : ∀ k, ‖W k‖ ≤ M) :
    ∃ (ψ : ℕ → ℕ)
      (f₁ : K_set →ᵇ ℝ)
      (f₂ : K_set →ᵇ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      (f₃ : K_set →ᵇ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      (f₄ : K_set →ᵇ ℝ),
      StrictMono ψ ∧
      Tendsto (fun k ↦ (valueL (W (ψ k))).compContinuous
        ⟨Subtype.val, continuous_subtypeVal⟩) atTop (𝓝 f₁) ∧
      Tendsto (fun k ↦ (spatialFDerivL (W (ψ k))).compContinuous
        ⟨Subtype.val, continuous_subtypeVal⟩) atTop (𝓝 f₂) ∧
      Tendsto (fun k ↦ (spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction.compContinuous
        ⟨Subtype.val, continuous_subtypeVal⟩) atTop (𝓝 f₃) ∧
      Tendsto (fun k ↦ (timeDerivL (W (ψ k))).toBoundedContinuousFunction.compContinuous
        ⟨Subtype.val, continuous_subtypeVal⟩) atTop (𝓝 f₄) := by
  have hα : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let res : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y) → (K_set →ᵇ Y) :=
    fun f ↦ f.compContinuous ⟨Subtype.val, continuous_subtypeVal⟩
  have hv_bd : ∀ k, ‖valueHolderL hα1 (W k)‖ ≤ 24 * M := fun k ↦
    ((le_add_of_nonneg_right (norm_nonneg (spatialFDerivHolderL hα1 (W k)))).trans
      (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα1 (W k))).trans
      (mul_le_mul_of_nonneg_left (hW_bd k) (by norm_num))
  have hdx_bd : ∀ k, ‖spatialFDerivHolderL hα1 (W k)‖ ≤ 24 * M := fun k ↦
    ((le_add_of_nonneg_left (norm_nonneg (valueHolderL hα1 (W k)))).trans
      (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα1 (W k))).trans
      (mul_le_mul_of_nonneg_left (hW_bd k) (by norm_num))
  have hdxx_bd : ∀ k, ‖spatialSecondFDerivL (W k)‖ ≤ M := fun k ↦
    (norm_spatialSecondFDerivL_le (W k)).trans (hW_bd k)
  have hdt_bd : ∀ k, ‖timeDerivL (W k)‖ ≤ M := fun k ↦
    (norm_timeDerivL_le (W k)).trans (hW_bd k)
  obtain ⟨φ₁, f₁, hφ₁_sm, hφ₁_lim⟩ := boundedContinuousFunction_subseq_of_compact_holder hα
    (by positivity : 0 ≤ 24 * M) (fun k ↦ res (valueL (W k)))
    (fun k p ↦ ((valueL (W k)).norm_coe_le_norm p.val).trans
      ((norm_valueL_le (W k)).trans ((hW_bd k).trans (by linarith [hM]))))
    (fun k p q ↦ by
      have h1 := holderSpace_norm_sub_le (valueHolderL hα1 (W k)) p.val q.val
      rw [valueHolderL_apply, valueHolderL_apply] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hv_bd k) (Real.rpow_nonneg dist_nonneg _)))
  obtain ⟨φ₂, f₂, hφ₂_sm, hφ₂_lim⟩ := boundedContinuousFunction_subseq_of_compact_holder hα
    (by positivity : 0 ≤ 24 * M) (fun k ↦ res (spatialFDerivL (W (φ₁ k))))
    (fun k p ↦ by
      have h1 := (spatialFDerivHolderL hα1 (W (φ₁ k))).norm_apply_le p.val
      rw [spatialFDerivHolderL_apply] at h1
      exact h1.trans (hdx_bd (φ₁ k)))
    (fun k p q ↦ by
      have h1 := holderSpace_norm_sub_le (spatialFDerivHolderL hα1 (W (φ₁ k))) p.val q.val
      rw [spatialFDerivHolderL_apply, spatialFDerivHolderL_apply] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hdx_bd (φ₁ k)) (Real.rpow_nonneg dist_nonneg _)))
  obtain ⟨φ₃, f₃, hφ₃_sm, hφ₃_lim⟩ := boundedContinuousFunction_subseq_of_compact_holder hα
    hM (fun k ↦ res (spatialSecondFDerivL (W (φ₁ (φ₂ k)))).toBoundedContinuousFunction)
    (fun k p ↦ by
      change ‖(spatialSecondFDerivL (W (φ₁ (φ₂ k)))).toBoundedContinuousFunction p.val‖ ≤ M
      rw [HolderSpace.toBoundedContinuousFunction_apply]
      exact ((spatialSecondFDerivL (W (φ₁ (φ₂ k)))).norm_apply_le p.val).trans
        (hdxx_bd (φ₁ (φ₂ k))))
    (fun k p q ↦ by
      change ‖(spatialSecondFDerivL (W (φ₁ (φ₂ k)))).toBoundedContinuousFunction p.val -
          (spatialSecondFDerivL (W (φ₁ (φ₂ k)))).toBoundedContinuousFunction q.val‖ ≤
        M * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ)
      rw [HolderSpace.toBoundedContinuousFunction_apply,
        HolderSpace.toBoundedContinuousFunction_apply]
      exact (holderSpace_norm_sub_le (spatialSecondFDerivL (W (φ₁ (φ₂ k)))) p.val q.val).trans
        (mul_le_mul_of_nonneg_right (hdxx_bd (φ₁ (φ₂ k))) (Real.rpow_nonneg dist_nonneg _)))
  obtain ⟨φ₄, f₄, hφ₄_sm, hφ₄_lim⟩ := boundedContinuousFunction_subseq_of_compact_holder hα
    hM (fun k ↦ res (timeDerivL (W (φ₁ (φ₂ (φ₃ k))))).toBoundedContinuousFunction)
    (fun k p ↦ by
      change ‖(timeDerivL (W (φ₁ (φ₂ (φ₃ k))))).toBoundedContinuousFunction p.val‖ ≤ M
      rw [HolderSpace.toBoundedContinuousFunction_apply]
      exact ((timeDerivL (W (φ₁ (φ₂ (φ₃ k))))).norm_apply_le p.val).trans
        (hdt_bd (φ₁ (φ₂ (φ₃ k)))))
    (fun k p q ↦ by
      change ‖(timeDerivL (W (φ₁ (φ₂ (φ₃ k))))).toBoundedContinuousFunction p.val -
          (timeDerivL (W (φ₁ (φ₂ (φ₃ k))))).toBoundedContinuousFunction q.val‖ ≤
        M * dist p q ^ ((1 / 2 : ℝ≥0) : ℝ)
      rw [HolderSpace.toBoundedContinuousFunction_apply,
        HolderSpace.toBoundedContinuousFunction_apply]
      exact (holderSpace_norm_sub_le (timeDerivL (W (φ₁ (φ₂ (φ₃ k))))) p.val q.val).trans
        (mul_le_mul_of_nonneg_right (hdt_bd (φ₁ (φ₂ (φ₃ k)))) (Real.rpow_nonneg dist_nonneg _)))
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ (φ₄ k)))
  exact ⟨ψ, f₁, f₂, f₃, f₄, hφ₁_sm.comp (hφ₂_sm.comp (hφ₃_sm.comp hφ₄_sm)),
    hφ₁_lim.comp (hφ₂_sm.comp (hφ₃_sm.comp hφ₄_sm)).tendsto_atTop,
    hφ₂_lim.comp (hφ₃_sm.comp hφ₄_sm).tendsto_atTop,
    hφ₃_lim.comp hφ₄_sm.tendsto_atTop, hφ₄_lim⟩

/-- Extracts a `ParabolicC2HolderSpace (1/2)` subsequential limit `W_lim` and strictly monotone
index map `ψ` from a uniformly bounded sequence `W k` supported spatially inside
`closedBall x₀ R`. -/
theorem exists_parabolicC2_subseq_limit_of_uniform_compactSupport
    {τ : ℝ} (hτ : 0 < τ) {M : ℝ} (hM : 0 ≤ M)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (W : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hW_bd : ∀ k, ‖W k‖ ≤ M)
    (hW_supp : ∀ k, ∀ x ∉ closedBall x₀ R, ∀ t : Icc (0 : ℝ) τ, W k (slabMk x t) = 0) :
    ∃ (ψ : ℕ → ℕ)
      (W_lim : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ),
      StrictMono ψ ∧
      ∀ x (t : Icc (0 : ℝ) τ),
        Tendsto (fun k ↦ W (ψ k) (slabMk x t)) atTop (𝓝 (W_lim (slabMk x t))) := by
  let K_set : Set (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :=
    {p | p.val.space ∈ closedBall x₀ R}
  have hK_comp_set : IsCompact K_set := by
    have himg : K_set =
        (fun q : EuclideanSpace ℝ (Fin n) × Icc (0 : ℝ) τ ↦ slabMk q.1 q.2) ''
          (closedBall x₀ R ×ˢ univ) := by
      ext p
      simp only [K_set, mem_ofPred_eq, mem_image, mem_prod, mem_univ, and_true]
      constructor
      · intro hp; exact ⟨(p.val.space, slabTime p), hp, slabMk_space_slabTime p⟩
      · rintro ⟨⟨x, t⟩, hx, rfl⟩; simpa [space_slabMk] using hx
    rw [himg]
    exact ((isCompact_closedBall x₀ R).prod isCompact_univ).image continuous_slabMk
  have hK_cs : CompactSpace K_set := isCompact_iff_compactSpace.mp hK_comp_set
  have hW_out : ∀ k, ∀ p ∉ K_set,
      W k p = 0 ∧ spatialFDerivL (W k) p = 0 ∧
      spatialSecondFDerivL (W k) p = 0 ∧ timeDerivL (W k) p = 0 :=
    fun k p hp ↦ parabolicC2_vanish_outside_closedBall hτ (W k) (hW_supp k) p hp
  have hdxx_bd : ∀ k, ‖spatialSecondFDerivL (W k)‖ ≤ M := fun k ↦
    (norm_spatialSecondFDerivL_le (W k)).trans (hW_bd k)
  have hdt_bd : ∀ k, ‖timeDerivL (W k)‖ ≤ M := fun k ↦
    (norm_timeDerivL_le (W k)).trans (hW_bd k)
  obtain ⟨ψ, f₁, f₂, f₃, f₄, hψ_sm, hlim_1, hlim_2, hlim_3, hlim_4⟩ :=
    @extract_parabolic_subseq n τ hτ M hM K_set hK_cs W hW_bd
  obtain ⟨u_inf, hu_lim, _, _⟩ := global_tendsto_of_res (fun k ↦ valueL (W (ψ k))) f₁ hlim_1
    fun k p hp ↦ (hW_out (ψ k) p hp).1
  obtain ⟨ux_inf, hux_lim, _, _⟩ := global_tendsto_of_res (fun k ↦ spatialFDerivL (W (ψ k)))
    f₂ hlim_2 fun k p hp ↦ (hW_out (ψ k) p hp).2.1
  obtain ⟨uxx_inf, huxx_lim, _, _⟩ := global_tendsto_of_res
    (fun k ↦ (spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction) f₃ hlim_3
    fun k p hp ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply]
      exact (hW_out (ψ k) p hp).2.2.1
  obtain ⟨ut_inf, hut_lim, _, _⟩ := global_tendsto_of_res
    (fun k ↦ (timeDerivL (W (ψ k))).toBoundedContinuousFunction) f₄ hlim_4
    fun k p hp ↦ by
      rw [HolderSpace.toBoundedContinuousFunction_apply]
      exact (hW_out (ψ k) p hp).2.2.2
  have hpt_lim : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {F : ℕ → slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y}
      {F_lim : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y},
      Tendsto F atTop (𝓝 F_lim) → ∀ p, Tendsto (fun k ↦ F k p) atTop (𝓝 (F_lim p)) := by
    intro Y _ _ F F_lim hF p
    rw [Metric.tendsto_atTop] at hF ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hF ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((F k - F_lim).norm_coe_le_norm p) (by simpa [dist_eq_norm] using hN k hk)
  obtain ⟨uxx_h, huxx_eq⟩ := holderSpace_of_bounded_holder hM uxx_inf fun p q ↦ by
    rw [dist_eq_norm (uxx_inf p) (uxx_inf q)]
    have hp_lim := hpt_lim huxx_lim p
    have hq_lim := hpt_lim huxx_lim q
    have hsub_lim : Tendsto (fun k ↦
        ‖(spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction p -
          (spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction q‖) atTop
        (𝓝 ‖uxx_inf p - uxx_inf q‖) := by
      rw [Metric.tendsto_atTop] at hp_lim hq_lim ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hp_lim (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := hq_lim (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have d1 := hN₁ k (le_of_max_le_left hk)
      have d2 := hN₂ k (le_of_max_le_right hk)
      rw [dist_eq_norm] at d1 d2
      rw [Real.dist_eq]
      have htri : ‖((spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction p -
            (spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction q) -
            (uxx_inf p - uxx_inf q)‖ ≤
          ‖(spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction p - uxx_inf p‖ +
            ‖(spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction q - uxx_inf q‖ := by
        rw [sub_sub_sub_comm]
        exact norm_sub_le
          ((spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction p - uxx_inf p)
          ((spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction q - uxx_inf q)
      exact (abs_norm_sub_norm_le
        ((spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction p -
          (spatialSecondFDerivL (W (ψ k))).toBoundedContinuousFunction q)
        (uxx_inf p - uxx_inf q)).trans_lt
        (htri.trans_lt ((add_lt_add d1 d2).trans_eq (add_halves ε)))
    refine le_of_tendsto hsub_lim (Eventually.of_forall fun k ↦ ?_)
    rw [HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
    have h1 := (holderSpace_norm_sub_le (spatialSecondFDerivL (W (ψ k))) p q).trans
      (mul_le_mul_of_nonneg_right (hdxx_bd (ψ k)) (Real.rpow_nonneg dist_nonneg _))
    exact h1.trans_eq (by norm_num)
  obtain ⟨ut_h, hut_eq⟩ := holderSpace_of_bounded_holder hM ut_inf fun p q ↦ by
    rw [dist_eq_norm (ut_inf p) (ut_inf q)]
    have hp_lim := hpt_lim hut_lim p
    have hq_lim := hpt_lim hut_lim q
    have hsub_lim := (hp_lim.sub hq_lim).norm
    refine le_of_tendsto hsub_lim (Eventually.of_forall fun k ↦ ?_)
    rw [HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
    have h1 := (holderSpace_norm_sub_le (timeDerivL (W (ψ k))) p q).trans
      (mul_le_mul_of_nonneg_right (hdt_bd (ψ k)) (Real.rpow_nonneg dist_nonneg _))
    exact h1.trans_eq (by norm_num)
  have h_unif_of_bcf : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {F : ℕ → slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y}
      {F_lim : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ Y},
      Tendsto F atTop (𝓝 F_lim) →
      ∀ t : Icc (0 : ℝ) τ,
        TendstoUniformly (fun k y ↦ F k (slabMk y t)) (fun y ↦ F_lim (slabMk y t)) atTop := by
    intro Y _ _ F F_lim hF t
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hF ε hε
    filter_upwards [Filter.eventually_ge_atTop N] with k hk y
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt ((F k - F_lim).norm_coe_le_norm (slabMk y t))
      (by simpa [dist_eq_norm] using hN k hk)
  have hdx_inf : ∀ t : Icc (0 : ℝ) τ, ∀ x : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun y ↦ u_inf (slabMk y t)) (ux_inf (slabMk x t)) x := fun t x ↦ by
    refine hasFDerivAt_of_tendstoUniformly (h_unif_of_bcf hux_lim t)
      (fun k y ↦ (W (ψ k)).hasSpatialFDerivAt t y) (fun y ↦ ?_) x
    exact hpt_lim hu_lim (slabMk y t)
  have hdxx_inf : ∀ t : Icc (0 : ℝ) τ, ∀ x : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun y ↦ ux_inf (slabMk y t)) (uxx_h (slabMk x t)) x := fun t x ↦ by
    have h1 := hasFDerivAt_of_tendstoUniformly (h_unif_of_bcf huxx_lim t)
      (fun k y ↦ by
        rw [HolderSpace.coe_toBoundedContinuousFunction]
        exact (W (ψ k)).hasSpatialSecondFDerivAt t y)
      (fun y ↦ hpt_lim hux_lim (slabMk y t)) x
    simpa [← huxx_eq (slabMk x t)] using h1
  have hdt_inf : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : Icc (0 : ℝ) τ,
      HasDerivWithinAt (timeExtension hτ.le u_inf x) (ut_h (slabMk x t)) (Icc 0 τ) t.val := by
    intro x t
    rw [hut_eq (slabMk x t)]
    exact hasDerivWithinAt_timeExtension_of_uniform_limit hτ (fun k ↦ W (ψ k)) u_inf ut_inf
      hu_lim hut_lim x t
  refine ⟨ψ, ParabolicC2HolderSpace.mk u_inf ux_inf uxx_h ut_h hdx_inf hdxx_inf hdt_inf, hψ_sm,
    fun x t ↦ ?_⟩
  rw [← valueL_apply, valueL_mk]
  exact (continuous_eval_const (slabMk x t)).continuousAt.tendsto.comp hu_lim

/-- Extracts a `ParabolicC2HolderSpace (1/2)` limit `W_lim` on `closedBall x₀ R × [0, τ]` from a
uniformly bounded sequence `W k` supported spatially inside `closedBall x₀ R` and converging
pointwise to `g` on `closedBall x₀ R × [0, τ]`. -/
theorem exists_parabolicC2_limit_of_uniform_compactSupport
    {τ : ℝ} (hτ : 0 < τ) {M : ℝ} (hM : 0 ≤ M)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (W : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hW_bd : ∀ k, ‖W k‖ ≤ M)
    (hW_supp : ∀ k, ∀ x ∉ closedBall x₀ R, ∀ t : Icc (0 : ℝ) τ, W k (slabMk x t) = 0)
    {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hW_lim : ∀ x ∈ closedBall x₀ R, ∀ t : Icc (0 : ℝ) τ,
      Tendsto (fun k ↦ W k (slabMk x t)) atTop (𝓝 (g x t))) :
    ∃ W_lim : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ,
      ∀ x ∈ closedBall x₀ R, ∀ t : Icc (0 : ℝ) τ, W_lim (slabMk x t) = g x t := by
  obtain ⟨ψ, W_lim, hψ_sm, hlim⟩ :=
    exists_parabolicC2_subseq_limit_of_uniform_compactSupport hτ hM W hW_bd hW_supp
  refine ⟨W_lim, fun x hx t ↦ ?_⟩
  exact tendsto_nhds_unique (hlim x t) ((hW_lim x hx t).comp hψ_sm.tendsto_atTop)

end ArzelaAscoliLimit

end TauCeti.PDE
