module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parabolic Boundary Mollifier and Fréchet Differentiability Glue

Provides two Fréchet differentiability glue theorems (`hasFDerivAt_of_partialDerivs` and
`hasFDerivAt_of_ne_last_continuous`) together with smooth compactly supported parabolic mollifier
kernels, the recursive parabolic mollifier `mollifyAux`, and its exact partial derivative formulas
in time, tangential coordinates, and normal radius.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Metric Set Topology MeasureTheory
open scoped ContDiff NNReal Interval

variable {n : ℕ}

/-! ### Section 1: Fréchet differentiability glue lemmas -/

section FDerivGlue

/-- Coordinate-wise partial derivatives continuous at `x₀` imply Fréchet differentiability at `x₀`
with derivative `∑ i, (EuclideanSpace.proj i).smulRight (df i x₀)`. -/
theorem hasFDerivAt_of_partialDerivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} {df : Fin n → EuclideanSpace ℝ (Fin n) → E}
    {x₀ : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hpart : ∀ i : Fin n, ∀ y ∈ U,
      HasDerivAt (fun s : ℝ ↦ f (y + s • EuclideanSpace.single i 1)) (df i y) 0)
    (hcont : ∀ i : Fin n, ContinuousAt (df i) x₀) :
    HasFDerivAt f (∑ i : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (df i x₀)) x₀ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    ∑ i : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (df i x₀)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let ε : ℝ := c / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hδ₂_ex : ∀ i : Fin n, ∃ δ > 0, ∀ y ∈ ball x₀ δ, ‖df i y - df i x₀‖ ≤ ε := fun i ↦ by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hcont i) ε hε_pos
    exact ⟨δ, hδ, fun y hy ↦ by rw [← dist_eq_norm]; exact (h hy).le⟩
  choose δ_f hδf_pos hδf_bd using hδ₂_ex
  let S_δ : Finset ℝ := insert δ₁ (Finset.univ.image δ_f)
  have hS_ne : S_δ.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := S_δ.min' hS_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hδ₁_pos
    · rcases Finset.mem_image.mp hr' with ⟨i, -, rfl⟩
      exact hδf_pos i
  have hδ_le₁ : δ ≤ δ₁ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hδ_le_f : ∀ i : Fin n, δ ≤ δ_f i := fun i ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ_pos) ?_
  intro h hh
  rw [mem_ball_zero_iff] at hh
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let z : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    x₀ + ∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0
  have hz0 : z 0 = x₀ := by simp [z]
  have hzn : z n = x₀ + h := by
    dsimp only [z]
    congr 1
    have hsum : ∑ i : Fin n, (if (i : ℕ) < n then h i • e i else 0) =
        ∑ i : Fin n, h i • e i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [hsum]
    ext j
    simp [e, Pi.single_apply]
  have hz_step : ∀ (k : ℕ) (hk : k < n),
      z (k + 1) = z k + h ⟨k, hk⟩ • e ⟨k, hk⟩ := fun k hk ↦ by
    dsimp only [z]
    rw [add_assoc]
    congr 1
    have hsing : h ⟨k, hk⟩ • e ⟨k, hk⟩ =
        ∑ i : Fin n, if i = ⟨k, hk⟩ then h i • e i else 0 := by simp
    rw [hsing, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : (i : ℕ) < k
    · have h1 : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
      have hne : i ≠ ⟨k, hk⟩ := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega
      simp [hlt, h1, hne]
    · by_cases heq : (i : ℕ) = k
      · have hfin : i = ⟨k, hk⟩ := Fin.ext heq; subst hfin; simp
      · have h1 : ¬ (i : ℕ) < k + 1 := by omega
        have hne : i ≠ ⟨k, hk⟩ := fun h' ↦ heq (congrArg Fin.val h')
        simp [hlt, h1, hne]
  have hseg_ball : ∀ (k : ℕ) (hk : k < n) (s : ℝ), s ∈ uIcc (0 : ℝ) (h ⟨k, hk⟩) →
      z k + s • e ⟨k, hk⟩ ∈ ball x₀ δ := fun k hk s hs ↦ by
    rw [mem_ball, dist_eq_norm]
    have hs_abs : |s| ≤ |h ⟨k, hk⟩| := by
      rcases le_total 0 (h ⟨k, hk⟩) with h0 | h0
      · rw [uIcc_of_le h0] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
      · rw [uIcc_of_ge h0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
    have hsub : z k + s • e ⟨k, hk⟩ - x₀ =
        (∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0) + s • e ⟨k, hk⟩ := by
      dsimp only [z]; abel
    rw [hsub]
    have hcoord : ∀ j : Fin n,
        |((∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0) + s • e ⟨k, hk⟩) j| ≤ |h j| := by
      intro j
      have heval : ((∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0) + s • e ⟨k, hk⟩) j =
          (if (j : ℕ) < k then h j else 0) + (if j = ⟨k, hk⟩ then s else 0) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e]
        congr 1
        · rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
          · split_ifs <;> simp
          · intro b _ hbj; split_ifs <;> simp [hbj.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · by_cases hj : j = ⟨k, hk⟩
          · subst hj; simp
          · simp [hj]
      rw [heval]
      by_cases hlt : (j : ℕ) < k
      · have hne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp at this; omega
        simp [hlt, hne]
      · by_cases hj : j = ⟨k, hk⟩
        · subst hj; simpa [hlt] using hs_abs
        · simp [hlt, hj]
    have hsq_le : ‖(∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0) + s • e ⟨k, hk⟩‖ ^ 2 ≤
        ‖h‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
    have hnorm_le : ‖(∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0) + s • e ⟨k, hk⟩‖ ≤
        ‖h‖ := by
      nlinarith [norm_nonneg ((∑ i : Fin n, if (i : ℕ) < k then h i • e i else 0) +
        s • e ⟨k, hk⟩), norm_nonneg h]
    exact hnorm_le.trans_lt hh
  have hstep_bd : ∀ (k : ℕ) (hk : k < n),
      ‖f (z (k + 1)) - f (z k) - h ⟨k, hk⟩ • df ⟨k, hk⟩ x₀‖ ≤ ε * ‖h‖ := fun k hk ↦ by
    let g : ℝ → E := fun s ↦ f (z k + s • e ⟨k, hk⟩) - s • df ⟨k, hk⟩ x₀
    have hg_diff : ∀ s ∈ uIcc (0 : ℝ) (h ⟨k, hk⟩),
        HasDerivAt g (df ⟨k, hk⟩ (z k + s • e ⟨k, hk⟩) - df ⟨k, hk⟩ x₀) s := fun s hs ↦ by
      have hmemU : z k + s • e ⟨k, hk⟩ ∈ U :=
        hball₁ (Metric.ball_subset_ball hδ_le₁ (hseg_ball k hk s hs))
      have h1 := hpart ⟨k, hk⟩ (z k + s • e ⟨k, hk⟩) hmemU
      have hshift : HasDerivAt (fun r : ℝ ↦ f (z k + r • e ⟨k, hk⟩))
          (df ⟨k, hk⟩ (z k + s • e ⟨k, hk⟩)) s := by
        have hcomp := h1.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
        simpa [Function.comp_def, e, add_assoc, ← add_smul] using hcomp
      have hlin : HasDerivAt (fun r : ℝ ↦ r • df ⟨k, hk⟩ x₀) (df ⟨k, hk⟩ x₀) s := by
        simpa using (hasDerivAt_id s).smul_const (df ⟨k, hk⟩ x₀)
      exact hshift.sub hlin
    have hg_bd : ∀ s ∈ uIcc (0 : ℝ) (h ⟨k, hk⟩),
        ‖df ⟨k, hk⟩ (z k + s • e ⟨k, hk⟩) - df ⟨k, hk⟩ x₀‖ ≤ ε := fun s hs ↦
      hδf_bd ⟨k, hk⟩ _ (Metric.ball_subset_ball (hδ_le_f ⟨k, hk⟩) (hseg_ball k hk s hs))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun s ↦ df ⟨k, hk⟩ (z k + s • e ⟨k, hk⟩) - df ⟨k, hk⟩ x₀)
      (s := uIcc (0 : ℝ) (h ⟨k, hk⟩)) (C := ε)
      (fun s hs ↦ (hg_diff s hs).hasDerivWithinAt) hg_bd
      (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    have hg_sub : g (h ⟨k, hk⟩) - g 0 =
        f (z (k + 1)) - f (z k) - h ⟨k, hk⟩ • df ⟨k, hk⟩ x₀ := by
      dsimp only [g]; rw [hz_step k hk, zero_smul, add_zero, zero_smul, sub_zero]; abel
    rw [hg_sub, sub_zero, Real.norm_eq_abs] at hmvt
    have habs_le : |h ⟨k, hk⟩| ≤ ‖h‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h ⟨k, hk⟩
    exact hmvt.trans (mul_le_mul_of_nonneg_left habs_le hε_pos.le)
  have htele : f (x₀ + h) - f x₀ - L h =
      ∑ k : Fin n, (f (z (k.val + 1)) - f (z k.val) - h k • df k x₀) := by
    have hL : L h = ∑ k : Fin n, h k • df k x₀ := by
      simp [L, ContinuousLinearMap.smulRight_apply]
    have hsum_f : ∑ k : Fin n, (f (z (k.val + 1)) - f (z k.val)) = f (z n) - f (z 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (z (k + 1)) - f (z k)) n]
      exact Finset.sum_range_sub (fun k ↦ f (z k)) n
    rw [Finset.sum_sub_distrib, hsum_f, hzn, hz0, hL]
  rw [htele]
  calc ‖∑ k : Fin n, (f (z (k.val + 1)) - f (z k.val) - h k • df k x₀)‖
      ≤ ∑ k : Fin n, ‖f (z (k.val + 1)) - f (z k.val) - h k • df k x₀‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, ε * ‖h‖ := Finset.sum_le_sum fun k _ ↦ hstep_bd k.val k.isLt
    _ = (n : ℝ) * ε * ‖h‖ := by simp [mul_assoc]
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        dsimp only [ε]
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        nlinarith

/-- If `f : ℝⁿ → E` is globally continuous, `L : ℝⁿ → (ℝⁿ →L[ℝ] E)` is continuous at `x₀`, and
`HasFDerivAt f (L x) x` holds for every `x` off the hyperplane `{x_{n-1} = 0}`, then
`HasFDerivAt f (L x₀) x₀`. -/
theorem hasFDerivAt_of_ne_last_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → E}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] E}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hcont_f : Continuous f) (hcont_L : ContinuousAt L x₀)
    (hfd : ∀ x, x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ 0 → HasFDerivAt f (L x) x) :
    HasFDerivAt f (L x₀) x₀ := by
  let il : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  by_cases hx0 : x₀ il ≠ 0
  · exact hfd x₀ hx0
  · have hx0 : x₀ il = 0 := not_ne_iff.mp hx0
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ_pos, hL_bd⟩ := Metric.continuousAt_iff.mp hcont_L c hc
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
      (half_pos hδ_pos)) ?_
    intro h hh
    rw [mem_ball_zero_iff] at hh
    let e_l : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single il 1
    have he_norm : ‖e_l‖ = 1 := by simp [e_l]
    let sgn : ℝ := if 0 ≤ h il then 1 else -1
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have happrox : ∀ η : ℝ, 0 < η → η < δ / 4 →
        ‖f (x₀ + (sgn * η) • e_l + h) - f (x₀ + (sgn * η) • e_l) - L x₀ h‖ ≤ c * ‖h‖ := by
      intro η hη_pos hη_lt
      let xη : EuclideanSpace ℝ (Fin n) := x₀ + (sgn * η) • e_l
      let γ : ℝ → E := fun t ↦ f (xη + t • h) - t • L x₀ h
      have hγ_diff : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt γ ((L (xη + t • h) - L x₀) h) t := fun t ht ↦ by
        have hne : (xη + t • h) il ≠ 0 := by
          simp only [xη, e_l, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply, ↓reduceIte, mul_one, hx0, zero_add]
          dsimp only [sgn]
          split_ifs with h0
          · have : 0 ≤ t * h il := mul_nonneg ht.1 h0
            linarith
          · have hlt0 : h il < 0 := lt_of_not_ge h0
            have : t * h il ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hlt0.le
            linarith
        have h1 : HasFDerivAt f (L (xη + t • h)) (xη + t • h) := hfd _ hne
        have hpath : HasDerivAt (fun r : ℝ ↦ xη + r • h) h t := by
          simpa using ((hasDerivAt_id t).smul_const h).const_add xη
        have hcomp : HasDerivAt (fun r : ℝ ↦ f (xη + r • h)) (L (xη + t • h) h) t :=
          h1.comp_hasDerivAt t hpath
        have hlin : HasDerivAt (fun r : ℝ ↦ r • L x₀ h) (L x₀ h) t := by
          simpa using (hasDerivAt_id t).smul_const (L x₀ h)
        exact (hcomp.sub hlin).congr_deriv (by simp)
      have hγ_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖(L (xη + t • h) - L x₀) h‖ ≤ c * ‖h‖ := fun t ht ↦ by
        have hball : xη + t • h ∈ ball x₀ δ := by
          rw [mem_ball, dist_eq_norm]
          have hsub : xη + t • h - x₀ = (sgn * η) • e_l + t • h := by dsimp only [xη]; abel
          rw [hsub]
          calc ‖(sgn * η) • e_l + t • h‖
              ≤ ‖(sgn * η) • e_l‖ + ‖t • h‖ := norm_add_le _ _
            _ = η + t * ‖h‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, hsgn_abs,
                  abs_of_pos hη_pos, he_norm, Real.norm_eq_abs, abs_of_nonneg ht.1]; ring
            _ ≤ η + 1 * ‖h‖ := by nlinarith [ht.2, norm_nonneg h]
            _ < δ := by linarith
        have hL_lt : ‖L (xη + t • h) - L x₀‖ ≤ c := by
          have := hL_bd hball; rw [dist_eq_norm] at this; exact this.le
        exact ((L (xη + t • h) - L x₀).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hL_lt (norm_nonneg h))
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := γ) (f' := fun t ↦ (L (xη + t • h) - L x₀) h) (s := Icc (0 : ℝ) 1) (C := c * ‖h‖)
        (fun t ht ↦ (hγ_diff t ht).hasDerivWithinAt) hγ_bd
        (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      simpa [γ, xη, sub_right_comm] using hmvt
    have htend_rhs : Tendsto
        (fun η : ℝ ↦ ‖f (x₀ + (sgn * η) • e_l + h) - f (x₀ + (sgn * η) • e_l) - L x₀ h‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖f (x₀ + h) - f x₀ - L x₀ h‖) := by
      have h1 : Tendsto (fun η : ℝ ↦ x₀ + (sgn * η) • e_l) (𝓝[>] 0) (𝓝 x₀) := by
        have hcont_p : Continuous (fun η : ℝ ↦ x₀ + (sgn * η) • e_l) :=
          continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
        simpa using ((hcont_p.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
      have h2 : Tendsto (fun η : ℝ ↦ x₀ + (sgn * η) • e_l + h) (𝓝[>] 0) (𝓝 (x₀ + h)) :=
        h1.add tendsto_const_nhds
      exact (((hcont_f.continuousAt.tendsto.comp h2).sub
        (hcont_f.continuousAt.tendsto.comp h1)).sub tendsto_const_nhds).norm
    refine le_of_tendsto htend_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < δ / 4)] with η hη
    exact happrox η hη.1 hη.2

end FDerivGlue

/-! ### Section 2: Smooth kernels and recursive parabolic mollifier -/

section Mollifier

/-- The normal coordinate index `n - 1` for `0 < n`. -/
def lastIdx (hn : 0 < n) : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

@[simp]
theorem lastIdx_val (hn : 0 < n) : (lastIdx hn : ℕ) = n - 1 := by simp [lastIdx]

/-- Embeds `k < n` into `Fin n`, defaulting to `lastIdx hn`. -/
def coordIdx (hn : 0 < n) (k : ℕ) : Fin n :=
  if h : k < n then ⟨k, h⟩ else lastIdx hn

/-- Value of `coordIdx hn k` when `k < n`. -/
theorem coordIdx_val_of_lt (hn : 0 < n) {k : ℕ} (hk : k < n) :
    (coordIdx hn k : ℕ) = k := by
  simp [coordIdx, hk]

private lemma coordIdx_ne_last (hn : 0 < n) {k : ℕ} (hk : k < n - 1) :
    coordIdx hn k ≠ lastIdx hn := by
  intro heq
  have h1 := congrArg Fin.val heq
  rw [coordIdx_val_of_lt hn (by omega)] at h1
  dsimp only [lastIdx] at h1
  omega

/-- Tangential projection onto the hyperplane `{y_{n-1} = 0}`. -/
def projTang (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y - y (lastIdx hn) • EuclideanSpace.single (lastIdx hn) 1

/-- Tangential projection vanishes in the last coordinate. -/
@[simp]
theorem projTang_last (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    projTang hn y (lastIdx hn) = 0 := by
  simp [projTang]

/-- Tangential projection is 1-Lipschitz. -/
theorem norm_projTang_sub_le (hn : 0 < n) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ‖projTang hn y₁ - projTang hn y₂‖ ≤ ‖y₁ - y₂‖ := by
  have hsq : ‖projTang hn y₁ - projTang hn y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hi : i = lastIdx hn
    · subst hi
      simp [projTang, sq_nonneg]
    · simp [projTang, Ne.symm hi]
  nlinarith [norm_nonneg (projTang hn y₁ - projTang hn y₂), norm_nonneg (y₁ - y₂)]

/-- Smooth kernel supported strictly inside `(a, b)`. -/
def IsGoodKernel (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ x, x ≤ a ∨ b ≤ x → f x = 0

/-- Dilation derivative `u ↦ d/du (u * f u)` arising from radial differentiation. -/
def dilDeriv (f : ℝ → ℝ) : ℝ → ℝ := fun u ↦ deriv (fun s ↦ s * f s) u

/-- Product-rule expansion of `dilDeriv`. -/
theorem dilDeriv_eq {f : ℝ → ℝ} (hf : Differentiable ℝ f) (u : ℝ) :
    dilDeriv f u = f u + u * deriv f u := by
  dsimp only [dilDeriv]
  have h : HasDerivAt (fun s ↦ s * f s) (1 * f u + u * deriv f u) u :=
    (hasDerivAt_id u).mul (hf u).hasDerivAt
  simpa using h.deriv

/-- The derivative of a good kernel is a good kernel. -/
theorem isGoodKernel_deriv {a b : ℝ} {f : ℝ → ℝ} (hf : IsGoodKernel a b f) :
    IsGoodKernel a b (deriv f) := by
  refine ⟨(contDiff_infty_iff_deriv.mp hf.1).2, fun x hx ↦ ?_⟩
  rcases hx with hle | hge
  · by_cases hlt : x < a
    · have hev : f =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ hf.2 y (Or.inl hy.le)
      rw [hev.deriv_eq]; simp
    · have heq : x = a := le_antisymm hle (not_lt.mp hlt)
      subst heq
      have hcont : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf.1).2.continuous
      have htend : Tendsto (deriv f) (𝓝[<] x) (𝓝 (deriv f x)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hzero : Tendsto (deriv f) (𝓝[<] x) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hev : f =ᶠ[𝓝 y] 0 :=
            Filter.eventually_of_mem (Iio_mem_nhds hy) fun z hz ↦ hf.2 z (Or.inl hz.le)
          rw [hev.deriv_eq]; simp)
      exact tendsto_nhds_unique htend hzero
  · by_cases hgt : b < x
    · have hev : f =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ hf.2 y (Or.inr hy.le)
      rw [hev.deriv_eq]; simp
    · have heq : x = b := le_antisymm (not_lt.mp hgt) hge
      subst heq
      have hcont : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf.1).2.continuous
      have htend : Tendsto (deriv f) (𝓝[>] x) (𝓝 (deriv f x)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hzero : Tendsto (deriv f) (𝓝[>] x) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hev : f =ᶠ[𝓝 y] 0 :=
            Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ hf.2 z (Or.inr hz.le)
          rw [hev.deriv_eq]; simp)
      exact tendsto_nhds_unique htend hzero

/-- The dilation derivative of a good kernel is a good kernel. -/
theorem isGoodKernel_dilDeriv {a b : ℝ} {f : ℝ → ℝ} (hf : IsGoodKernel a b f) :
    IsGoodKernel a b (dilDeriv f) := by
  have hprod : IsGoodKernel a b (fun s ↦ s * f s) :=
    ⟨contDiff_id.mul hf.1, fun x hx ↦ by dsimp only; rw [hf.2 x hx, mul_zero]⟩
  exact isGoodKernel_deriv hprod

/-- The integral of `deriv f` over `[c, d] ⊇ [a, b]` vanishes for good kernels. -/
theorem integral_deriv_eq_zero_of_good {a b c d : ℝ} {f : ℝ → ℝ}
    (hac : c ≤ a) (hbd : b ≤ d) (hf : IsGoodKernel a b f) :
    ∫ s in c..d, deriv f s = 0 := by
  have h1 := intervalIntegral.integral_deriv_eq_sub
    (a := c) (b := d) (f := f)
    (fun x _ ↦ (hf.1.differentiable (by simp) x))
    ((contDiff_infty_iff_deriv.mp hf.1).2.continuous.intervalIntegrable c d)
  rw [h1, hf.2 d (Or.inr hbd), hf.2 c (Or.inl hac), sub_self]

/-- The integral of `dilDeriv f` over `[c, d] ⊇ [a, b]` vanishes for good kernels. -/
theorem integral_dilDeriv_eq_zero_of_good {a b c d : ℝ} {f : ℝ → ℝ}
    (hac : c ≤ a) (hbd : b ≤ d) (hf : IsGoodKernel a b f) :
    ∫ s in c..d, dilDeriv f s = 0 :=
  integral_deriv_eq_zero_of_good hac hbd ⟨contDiff_id.mul hf.1,
    fun x hx ↦ by dsimp only; rw [hf.2 x hx, mul_zero]⟩

private lemma integral_eq_of_eq_zero_outside {a b c d : ℝ} {f : ℝ → ℝ}
    (hca : c ≤ a) (_hab : a ≤ b) (hbd : b ≤ d) (hf : Continuous f)
    (hzero : ∀ x, x ≤ a ∨ b ≤ x → f x = 0) :
    ∫ x in c..d, f x = ∫ x in a..b, f x := by
  have hleft : ∫ x in c..a, f x = 0 :=
    (intervalIntegral.integral_congr fun x hx ↦
      hzero x (Or.inl (by rw [uIcc_of_le hca] at hx; exact hx.2))).trans
      intervalIntegral.integral_zero
  have hright : ∫ x in b..d, f x = 0 :=
    (intervalIntegral.integral_congr fun x hx ↦
      hzero x (Or.inr (by rw [uIcc_of_le hbd] at hx; exact hx.1))).trans
      intervalIntegral.integral_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable c a)
    (hf.intervalIntegrable a d),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a b)
    (hf.intervalIntegrable b d), hleft, hright, zero_add, add_zero]

private lemma hasDerivAt_intervalIntegral_of_continuousOn {F F' : ℝ → ℝ → ℝ}
    {x₀ a b : ℝ} {u : Set ℝ} (hu : u ∈ 𝓝 x₀)
    (hF₁ : ContinuousOn (uncurry F) (u ×ˢ [[a, b]]))
    (hF₂ : ∀ s ∈ [[a, b]], ∀ x ∈ u, HasDerivAt (fun r ↦ F r s) (F' x s) x)
    (hF₃ : ContinuousOn (uncurry F') (u ×ˢ [[a, b]])) :
    HasDerivAt (fun x ↦ ∫ s in a..b, F x s) (∫ s in a..b, F' x₀ s) x₀ := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hu
  let I : Set ℝ := Icc (x₀ - δ / 2) (x₀ + δ / 2)
  have hI_sub : I ⊆ u := fun x hx ↦ hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hI_nhds : I ∈ 𝓝 x₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hcomp : IsCompact (I ×ˢ [[a, b]]) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    (hF₃.mono (Set.prod_mono hI_sub subset_rfl))
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := a) (b := b) (μ := volume) (x₀ := x₀) (s := I) (F := F) (F' := F')
    (bound := fun _ ↦ max M 0) hI_nhds
    (Filter.eventually_of_mem hI_nhds fun x hx ↦
      ((hF₁.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs ↦ ⟨hI_sub hx, hs⟩)).aestronglyMeasurable measurableSet_uIcc).mono_set
          uIoc_subset_uIcc)
    (ContinuousOn.intervalIntegrable (hF₁.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs ↦ ⟨hI_sub ⟨by linarith, by linarith⟩, hs⟩)))
    (((hF₃.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs ↦ ⟨hI_sub ⟨by linarith, by linarith⟩, hs⟩)).aestronglyMeasurable
        measurableSet_uIcc).mono_set uIoc_subset_uIcc)
    (Filter.Eventually.of_forall fun s hs x hx ↦
      (hM (x, s) ⟨hx, uIoc_subset_uIcc hs⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s hs x hx ↦ hF₂ s (uIoc_subset_uIcc hs) x (hI_sub hx))
  exact hres.2

/-- Smooth bump on `(1/6, 5/6)` equal to `1` on `[1/3, 2/3]`. -/
private def bump01 (x : ℝ) : ℝ :=
  Real.smoothTransition (6 * x - 1) * Real.smoothTransition (5 - 6 * x)

private lemma contDiff_bump01 : ContDiff ℝ ∞ bump01 :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private lemma bump01_nonneg (x : ℝ) : 0 ≤ bump01 x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bump01_zero_outside {x : ℝ} (hx : x ≤ 1 / 6 ∨ 5 / 6 ≤ x) : bump01 x = 0 := by
  dsimp only [bump01]
  rcases hx with hle | hge
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h0 : Real.smoothTransition (5 - 6 * x) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [h0, mul_zero]

private lemma bump01_one_on {x : ℝ} (hx : x ∈ Icc (1 / 3 : ℝ) (2 / 3)) : bump01 x = 1 := by
  dsimp only [bump01]
  rw [Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), mul_one]

private def bumpMass : ℝ := ∫ x in (0 : ℝ)..1, bump01 x

private lemma bumpMass_pos : 0 < bumpMass := by
  have hc : Continuous bump01 := contDiff_bump01.continuous
  have h1 : (0 : ℝ) ≤ ∫ x in (0 : ℝ)..(1 / 3), bump01 x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ bump01_nonneg x
  have h2 : (1 / 3 : ℝ) = ∫ x in (1 / 3 : ℝ)..(2 / 3), bump01 x := by
    have hcongr : ∫ x in (1 / 3 : ℝ)..(2 / 3), bump01 x = ∫ _x in (1 / 3 : ℝ)..(2 / 3), (1 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦
        bump01_one_on (by rwa [uIcc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)] at hx)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have h3 : (0 : ℝ) ≤ ∫ x in (2 / 3 : ℝ)..1, bump01 x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ bump01_nonneg x
  have hsplit : bumpMass = (∫ x in (0 : ℝ)..(1 / 3), bump01 x) +
      (∫ x in (1 / 3 : ℝ)..(2 / 3), bump01 x) + (∫ x in (2 / 3 : ℝ)..1, bump01 x) := by
    dsimp only [bumpMass]
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 3))
      (hc.intervalIntegrable (1 / 3) (2 / 3)),
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (2 / 3))
      (hc.intervalIntegrable (2 / 3) 1)]
  linarith

/-- Normalized time mollifier kernel `ψ` supported in `(1/6, 5/6) ⊂ (0, 1)`. -/
def timeKernel (τ : ℝ) : ℝ := bump01 τ / bumpMass

/-- `timeKernel` is a good kernel on `(1/6, 5/6)`. -/
theorem isGoodKernel_timeKernel : IsGoodKernel (1 / 6) (5 / 6) timeKernel :=
  ⟨contDiff_bump01.div_const _, fun x hx ↦ by simp [timeKernel, bump01_zero_outside hx]⟩

/-- `timeKernel` has unit integral on `[0, 1]`. -/
@[simp]
theorem integral_timeKernel : ∫ τ in (0 : ℝ)..1, timeKernel τ = 1 := by
  dsimp only [timeKernel]
  rw [intervalIntegral.integral_div]
  exact div_self bumpMass_pos.ne'

/-- Normalized spatial mollifier kernel `η` supported in `(-2/3, 2/3) ⊂ (-1, 1)`. -/
def spaceKernel (s : ℝ) : ℝ := timeKernel ((s + 1) / 2) / 2

/-- `spaceKernel` is a good kernel on `(-2/3, 2/3)`. -/
theorem isGoodKernel_spaceKernel : IsGoodKernel (-2 / 3) (2 / 3) spaceKernel := by
  refine ⟨(isGoodKernel_timeKernel.1.comp ((contDiff_id.add contDiff_const).div_const 2)).div_const
    2, fun x hx ↦ ?_⟩
  dsimp only [spaceKernel]
  rw [isGoodKernel_timeKernel.2 ((x + 1) / 2)
    (by rcases hx with h | h <;> [left; right] <;> linarith),
    zero_div]

/-- `spaceKernel` has unit integral on `[-1, 1]`. -/
@[simp]
theorem integral_spaceKernel : ∫ s in (-1 : ℝ)..1, spaceKernel s = 1 := by
  dsimp only [spaceKernel]
  rw [intervalIntegral.integral_div]
  have hcomp : ∫ s in (-1 : ℝ)..1, timeKernel ((s + 1) / 2) =
      2 * ∫ τ in (0 : ℝ)..1, timeKernel τ := by
    have h1 := intervalIntegral.integral_comp_mul_add (f := timeKernel) (a := -1) (b := 1)
      (c := (1 / 2 : ℝ)) (d := 1 / 2) (by norm_num)
    have hsimp : (fun x : ℝ ↦ timeKernel ((x + 1) / 2)) =
        fun x : ℝ ↦ timeKernel ((1 / 2 : ℝ) * x + 1 / 2) := by ext x; congr 1; ring
    rw [hsimp, h1]
    norm_num
  rw [hcomp, integral_timeKernel]; norm_num

/-- Smooth radial cutoff `ζ(r)` equal to `1` on `r ≤ 1/2` and `0` on `r ≥ 1`. -/
def radCutoff (r : ℝ) : ℝ := Real.smoothTransition (2 - 2 * r)

/-- `radCutoff` is smooth. -/
theorem contDiff_radCutoff : ContDiff ℝ ∞ radCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- `radCutoff r = 1` for `r ≤ 1/2`. -/
theorem radCutoff_one {r : ℝ} (hr : r ≤ 1 / 2) : radCutoff r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `radCutoff r = 0` for `r ≥ 1`. -/
theorem radCutoff_zero {r : ℝ} (hr : 1 ≤ r) : radCutoff r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Recursive parabolic mollification over the first `k` spatial coordinates and time. -/
def mollifyAux (hn : 0 < n) :
    ℕ → (ℕ → ℝ → ℝ) → (ℝ → ℝ) → ℝ →
      (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  | 0, _, σ, r, G, y, t => ∫ τ in (0 : ℝ)..1, σ τ * G y (t - r ^ 2 * τ)
  | k + 1, κ, σ, r, G, y, t =>
      ∫ s in (-1 : ℝ)..1,
        κ k s * mollifyAux hn k κ σ r G (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t

/-- Joint continuity of `mollifyAux`. -/
theorem mollifyAux_continuous (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      (∀ j < k, Continuous (κ j)) → Continuous σ → Continuous (uncurry G) →
      Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        mollifyAux hn k κ σ q.1 G q.2.1 q.2.2)
  | 0, _, σ, G, _, hσ, hG => by
      have hmap : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦
          (p.1.2.1, p.1.2.2 - p.1.1 ^ 2 * p.2)) := by fun_prop
      have hjoint : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦
          σ p.2 * G p.1.2.1 (p.1.2.2 - p.1.1 ^ 2 * p.2)) :=
        (hσ.comp continuous_snd).mul (hG.comp hmap)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1
  | k + 1, κ, σ, G, hκ, hσ, hG => by
      have hih := mollifyAux_continuous hn k κ σ G
        (fun j hj ↦ hκ j (Nat.lt_succ_of_lt hj)) hσ hG
      have hmap : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦
          (p.1.1, p.1.2.1 - (p.1.1 * p.2) • EuclideanSpace.single (coordIdx hn k) 1,
            p.1.2.2)) := by fun_prop
      have hjoint : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦
          κ k p.2 * mollifyAux hn k κ σ p.1.1 G
            (p.1.2.1 - (p.1.1 * p.2) • EuclideanSpace.single (coordIdx hn k) 1) p.1.2.2) :=
        ((hκ k (Nat.lt_succ_self k)).comp continuous_snd).mul (hih.comp hmap)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-1) 1

/-- Evaluation of `mollifyAux` on a constant function. -/
theorem mollifyAux_const (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (r c : ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      mollifyAux hn k κ σ r (fun _ _ ↦ c) y t =
        ((∫ τ in (0 : ℝ)..1, σ τ) * ∏ j ∈ Finset.range k, ∫ s in (-1 : ℝ)..1, κ j s) * c
  | 0, _, σ, _, c, _, _ => by
      simp only [mollifyAux, Finset.range_zero, Finset.prod_empty, mul_one,
        intervalIntegral.integral_mul_const]
  | k + 1, κ, σ, r, c, y, t => by
      simp only [mollifyAux]
      simp_rw [mollifyAux_const hn k κ σ r c]
      rw [intervalIntegral.integral_mul_const, Finset.prod_range_succ]
      ring

/-- Linearity of `mollifyAux` under subtraction. -/
theorem mollifyAux_sub (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (r : ℝ)
      (G₁ G₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      (∀ j < k, Continuous (κ j)) → Continuous σ →
      Continuous (uncurry G₁) → Continuous (uncurry G₂) →
      mollifyAux hn k κ σ r G₁ y t - mollifyAux hn k κ σ r G₂ y t =
        mollifyAux hn k κ σ r (fun x s ↦ G₁ x s - G₂ x s) y t
  | 0, _, σ, r, G₁, G₂, y, t, _, hσ, hG₁, hG₂ => by
      simp only [mollifyAux]
      have hm : Continuous (fun τ : ℝ ↦ (y, t - r ^ 2 * τ)) := by fun_prop
      have hi1 : IntervalIntegrable (fun τ ↦ σ τ * G₁ y (t - r ^ 2 * τ)) volume 0 1 :=
        (hσ.mul (hG₁.comp hm)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun τ ↦ σ τ * G₂ y (t - r ^ 2 * τ)) volume 0 1 :=
        (hσ.mul (hG₂.comp hm)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun τ _ ↦ by ring
  | k + 1, κ, σ, r, G₁, G₂, y, t, hκ, hσ, hG₁, hG₂ => by
      simp only [mollifyAux]
      have hκ' : ∀ j < k, Continuous (κ j) := fun j hj ↦ hκ j (Nat.lt_succ_of_lt hj)
      have hc1 := mollifyAux_continuous hn k κ σ G₁ hκ' hσ hG₁
      have hc2 := mollifyAux_continuous hn k κ σ G₂ hκ' hσ hG₂
      have hm : Continuous (fun s : ℝ ↦
          (r, y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1, t)) := by fun_prop
      have h1i : Continuous (fun s ↦ κ k s * mollifyAux hn k κ σ r G₁
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t) :=
        (hκ k (Nat.lt_succ_self k)).mul (hc1.comp hm)
      have h2i : Continuous (fun s ↦ κ k s * mollifyAux hn k κ σ r G₂
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t) :=
        (hκ k (Nat.lt_succ_self k)).mul (hc2.comp hm)
      rw [← intervalIntegral.integral_sub (h1i.intervalIntegrable _ _) (h2i.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← mul_sub, mollifyAux_sub hn k κ σ r G₁ G₂ _ t hκ' hσ hG₁ hG₂]

/-- `L¹` product weight of the mollifier kernels. -/
def kernelWeight : ℕ → (ℕ → ℝ → ℝ) → (ℝ → ℝ) → ℝ
  | 0, _, σ => ∫ τ in (0 : ℝ)..1, |σ τ|
  | k + 1, κ, σ => (∫ s in (-1 : ℝ)..1, |κ k s|) * kernelWeight k κ σ

/-- `kernelWeight` is nonnegative. -/
theorem kernelWeight_nonneg :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ), 0 ≤ kernelWeight k κ σ
  | 0, _, σ => intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  | k + 1, κ, σ => mul_nonneg
      (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _)
      (kernelWeight_nonneg k κ σ)

/-- Supremum bound for `mollifyAux` on a local parabolic cylinder. -/
theorem abs_mollifyAux_le (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) {r M : ℝ} {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
      {y : EuclideanSpace ℝ (Fin n)} {t : ℝ},
      0 ≤ r → 0 ≤ M →
      (∀ j < k, Continuous (κ j)) → Continuous σ → Continuous (uncurry G) →
      (∀ x s, ‖x - y‖ ≤ (k : ℝ) * r → |s - t| ≤ r ^ 2 → |G x s| ≤ M) →
      |mollifyAux hn k κ σ r G y t| ≤ kernelWeight k κ σ * M
  | 0, _, σ, r, M, G, y, t, _, hM, _, hσ, hG, hGbd => by
      simp only [mollifyAux, kernelWeight]
      have habs : |∫ τ in (0 : ℝ)..1, σ τ * G y (t - r ^ 2 * τ)| ≤
          ∫ τ in (0 : ℝ)..1, |σ τ| * M := by
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hσ.mul (hG.comp (continuous_const.prodMk
            (continuous_const.sub (continuous_const.mul continuous_id))))).abs.intervalIntegrable
              _ _)
          ((hσ.abs.mul continuous_const).intervalIntegrable _ _) fun τ hτ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left (hGbd y (t - r ^ 2 * τ) (by simp) ?_) (abs_nonneg _)
        rw [show t - r ^ 2 * τ - t = -(r ^ 2 * τ) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg (sq_nonneg r) hτ.1)]
        exact mul_le_of_le_one_right (sq_nonneg r) hτ.2
      exact habs.trans_eq (intervalIntegral.integral_mul_const M fun τ ↦ |σ τ|)
  | k + 1, κ, σ, r, M, G, y, t, hr, hM, hκ, hσ, hG, hGbd => by
      simp only [mollifyAux, kernelWeight]
      have hκ' : ∀ j < k, Continuous (κ j) := fun j hj ↦ hκ j (Nat.lt_succ_of_lt hj)
      have hc := mollifyAux_continuous hn k κ σ G hκ' hσ hG
      have hbd_in : ∀ s ∈ Icc (-1 : ℝ) 1,
          |mollifyAux hn k κ σ r G
            (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t| ≤
            kernelWeight k κ σ * M := fun s hs ↦ by
        refine abs_mollifyAux_le hn k κ σ hr hM hκ' hσ hG fun x u hx hu ↦ hGbd x u ?_ hu
        have hstep : ‖(y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) - y‖ ≤ r := by
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hr, PiLp.norm_single, norm_one, mul_one]
          exact mul_le_of_le_one_right hr (abs_le.mpr hs)
        have htri : ‖x - y‖ ≤ ‖x - (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1)‖ +
            ‖(y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) - y‖ := by
          have := norm_add_le (x - (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1))
            ((y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) - y)
          rwa [sub_add_sub_cancel] at this
        have hcast : ((k + 1 : ℕ) : ℝ) * r = (k : ℝ) * r + r := by push_cast; ring
        linarith
      have habs : |∫ s in (-1 : ℝ)..1, κ k s * mollifyAux hn k κ σ r G
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t| ≤
          ∫ s in (-1 : ℝ)..1, |κ k s| * (kernelWeight k κ σ * M) := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
        refine intervalIntegral.integral_mono_on (by norm_num)
          (((hκ k (Nat.lt_succ_self k)).mul (hc.comp (continuous_const.prodMk
            ((continuous_const.sub ((continuous_const.mul continuous_id).smul
              continuous_const)).prodMk continuous_const)))).abs.intervalIntegrable _ _)
          (((hκ k (Nat.lt_succ_self k)).abs.mul continuous_const).intervalIntegrable _ _)
          fun s hs ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hbd_in s hs) (abs_nonneg _)
      exact habs.trans_eq (by rw [intervalIntegral.integral_mul_const, mul_assoc])

/-! ### Section 3: Differentiation of `mollifyAux` in `t`, tangential `e_j`, and `r` -/

/-- Time derivative of `mollifyAux`. -/
theorem hasDerivAt_mollifyAux_time (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) {r : ℝ}, 0 < r →
      ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (y : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ),
      (∀ j < k, IsGoodKernel (-2 / 3) (2 / 3) (κ j)) →
      IsGoodKernel (1 / 6) (5 / 6) σ → Continuous (uncurry G) →
      HasDerivAt (fun t ↦ mollifyAux hn k κ σ r G y t)
        ((1 / r ^ 2) * mollifyAux hn k κ (deriv σ) r G y t₀) t₀
  | 0, _, σ, r, hr, G, y, t₀, _, hσ, hG => by
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      have hσc : Continuous σ := hσ.1.continuous
      have hσ'c : Continuous (deriv σ) := (contDiff_infty_iff_deriv.mp hσ.1).2.continuous
      let A : ℝ := t₀ - 2 * r ^ 2
      let B : ℝ := t₀ + r ^ 2
      let u : Set ℝ := Ioo (t₀ - r ^ 2 / 6) (t₀ + r ^ 2 / 6)
      have hu : u ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
      have hrewrite : ∀ t ∈ u,
          mollifyAux hn 0 (fun _ ↦ 0) σ r G y t =
            (1 / r ^ 2) * ∫ v in A..B, σ ((t - v) / r ^ 2) * G y v := fun t ht ↦ by
        simp only [mollifyAux]
        have hcomp := intervalIntegral.integral_comp_sub_mul
          (f := fun v ↦ σ ((t - v) / r ^ 2) * G y v) (a := 0) (b := 1) (c := r ^ 2)
          (d := t) hr2.ne'
        have h1 : ∫ τ in (0 : ℝ)..1, σ τ * G y (t - r ^ 2 * τ) =
            (r ^ 2)⁻¹ * ∫ v in (t - r ^ 2)..t, σ ((t - v) / r ^ 2) * G y v := by
          have hcongr : ∫ τ in (0 : ℝ)..1, σ τ * G y (t - r ^ 2 * τ) =
              ∫ τ in (0 : ℝ)..1, σ ((t - (t - r ^ 2 * τ)) / r ^ 2) * G y (t - r ^ 2 * τ) :=
            intervalIntegral.integral_congr fun τ _ ↦ by
              have : (t - (t - r ^ 2 * τ)) / r ^ 2 = τ := by field_simp [hr2.ne']; ring
              rw [this]
          rw [hcongr, hcomp]
          simp [smul_eq_mul]
        rw [h1, one_div]
        congr 1
        refine (integral_eq_of_eq_zero_outside (f := fun v ↦ σ ((t - v) / r ^ 2) * G y v)
          (a := t - r ^ 2) (b := t) (c := A) (d := B)
          (by dsimp only [A]; linarith [ht.1]) (by linarith) (by dsimp only [B]; linarith [ht.2])
          ((hσc.comp ((continuous_const.sub continuous_id).div_const _)).mul
            (hG.comp (continuous_const.prodMk continuous_id))) ?_).symm
        intro v hv
        rcases hv with hle | hge
        · rw [hσ.2 ((t - v) / r ^ 2) (Or.inr (by rw [le_div_iff₀ hr2]; linarith)), zero_mul]
        · rw [hσ.2 ((t - v) / r ^ 2) (Or.inl (by rw [div_le_iff₀ hr2]; linarith)), zero_mul]
      have hdiff_int := hasDerivAt_intervalIntegral_of_continuousOn
        (F := fun t v ↦ σ ((t - v) / r ^ 2) * G y v)
        (F' := fun t v ↦ (deriv σ ((t - v) / r ^ 2) / r ^ 2) * G y v)
        (x₀ := t₀) (a := A) (b := B) (u := u) hu
        (((hσc.comp (((continuous_fst.sub continuous_snd).div_const (r ^ 2)))).mul
          (hG.comp (continuous_const.prodMk continuous_snd))).continuousOn)
        (fun v _ t _ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ (s - v) / r ^ 2) (1 / r ^ 2) t := by
            simpa using ((hasDerivAt_id t).sub_const v).div_const (r ^ 2)
          have hσd : HasDerivAt σ (deriv σ ((t - v) / r ^ 2)) ((t - v) / r ^ 2) :=
            (hσ.1.differentiable (by simp) _).hasDerivAt
          exact ((hσd.comp t hlin).mul_const (G y v)).congr_deriv (by ring))
        (by
          have h1 : Continuous (fun p : ℝ × ℝ ↦ (p.1 - p.2) / r ^ 2) := by fun_prop
          have h2 : Continuous (fun p : ℝ × ℝ ↦ (y, p.2)) := by fun_prop
          exact (((hσ'c.comp h1).div_const (r ^ 2)).mul (hG.comp h2)).continuousOn)
      have hderiv_raw := (hdiff_int.const_mul (1 / r ^ 2)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hu hrewrite)
      refine hderiv_raw.congr_deriv ?_
      have hval : (1 / r ^ 2) * ∫ v in A..B, deriv σ ((t₀ - v) / r ^ 2) / r ^ 2 * G y v =
          (1 / r ^ 2) * ((1 / r ^ 2) * ∫ v in (t₀ - r ^ 2)..t₀,
            deriv σ ((t₀ - v) / r ^ 2) * G y v) := by
        have hpull : ∫ v in A..B, deriv σ ((t₀ - v) / r ^ 2) / r ^ 2 * G y v =
            (1 / r ^ 2) * ∫ v in A..B, deriv σ ((t₀ - v) / r ^ 2) * G y v := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hpull]
        congr 2
        refine integral_eq_of_eq_zero_outside (f := fun v ↦ deriv σ ((t₀ - v) / r ^ 2) * G y v)
          (by dsimp only [A]; linarith) (by linarith)
          (by dsimp only [B]; linarith)
          ((hσ'c.comp ((continuous_const.sub continuous_id).div_const _)).mul
            (hG.comp (continuous_const.prodMk continuous_id))) fun v hv ↦ ?_
        have hσ' := isGoodKernel_deriv hσ
        rcases hv with hle | hge
        · rw [hσ'.2 ((t₀ - v) / r ^ 2) (Or.inr (by rw [le_div_iff₀ hr2]; linarith)), zero_mul]
        · rw [hσ'.2 ((t₀ - v) / r ^ 2) (Or.inl (by rw [div_le_iff₀ hr2]; linarith)), zero_mul]
      rw [hval]
      congr 1
      simp only [mollifyAux]
      have hcomp := intervalIntegral.integral_comp_sub_mul
        (f := fun v ↦ deriv σ ((t₀ - v) / r ^ 2) * G y v) (a := 0) (b := 1) (c := r ^ 2)
        (d := t₀) hr2.ne'
      have hcongr : ∫ τ in (0 : ℝ)..1, deriv σ τ * G y (t₀ - r ^ 2 * τ) =
          ∫ τ in (0 : ℝ)..1,
            deriv σ ((t₀ - (t₀ - r ^ 2 * τ)) / r ^ 2) * G y (t₀ - r ^ 2 * τ) :=
        intervalIntegral.integral_congr fun τ _ ↦ by
          have : (t₀ - (t₀ - r ^ 2 * τ)) / r ^ 2 = τ := by field_simp [hr2.ne']; ring
          rw [this]
      rw [hcongr, hcomp]
      simp [smul_eq_mul, one_div]
  | k + 1, κ, σ, r, hr, G, y, t₀, hκ, hσ, hG => by
      have hκ' : ∀ j < k, IsGoodKernel (-2 / 3) (2 / 3) (κ j) :=
        fun j hj ↦ hκ j (Nat.lt_succ_of_lt hj)
      have hc1 := mollifyAux_continuous hn k κ σ G (fun j hj ↦ (hκ' j hj).1.continuous)
        hσ.1.continuous hG
      have hc2 := mollifyAux_continuous hn k κ (deriv σ) G (fun j hj ↦ (hκ' j hj).1.continuous)
        (contDiff_infty_iff_deriv.mp hσ.1).2.continuous hG
      have hm : Continuous (fun p : ℝ × ℝ ↦
          (r, y - (r * p.2) • EuclideanSpace.single (coordIdx hn k) 1, p.1)) := by fun_prop
      have hdiff := hasDerivAt_intervalIntegral_of_continuousOn
        (F := fun t s ↦ κ k s * mollifyAux hn k κ σ r G
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t)
        (F' := fun t s ↦ κ k s * ((1 / r ^ 2) * mollifyAux hn k κ (deriv σ) r G
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) t))
        (x₀ := t₀) (a := -1) (b := 1) (u := univ) Filter.univ_mem
        ((((hκ k (Nat.lt_succ_self k)).1.continuous.comp continuous_snd).mul
          (hc1.comp hm)).continuousOn)
        (fun s _ t _ ↦
          (hasDerivAt_mollifyAux_time hn k κ σ hr _ t hκ' hσ hG).const_mul (κ k s))
        ((((hκ k (Nat.lt_succ_self k)).1.continuous.comp continuous_snd).mul
          (continuous_const.mul (hc2.comp hm))).continuousOn)
      refine hdiff.congr_deriv ?_
      simp only [mollifyAux]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Tangential coordinate derivative of `mollifyAux`. -/
theorem hasDerivAt_mollifyAux_space (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) {r : ℝ}, 0 < r →
      ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ)
      {j : ℕ}, j < k → k ≤ n - 1 →
      (∀ i < k, IsGoodKernel (-2 / 3) (2 / 3) (κ i)) →
      IsGoodKernel (1 / 6) (5 / 6) σ → Continuous (uncurry G) →
      HasDerivAt (fun h : ℝ ↦ mollifyAux hn k κ σ r G
        (y₀ + h • EuclideanSpace.single (coordIdx hn j) 1) t)
        ((1 / r) * mollifyAux hn k (Function.update κ j (deriv (κ j))) σ r G y₀ t) 0
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, κ, σ, r, hr, G, y₀, t, j, hj, hk, hκ, hσ, hG => by
      have hκ' : ∀ i < k, IsGoodKernel (-2 / 3) (2 / 3) (κ i) :=
        fun i hi ↦ hκ i (Nat.lt_succ_of_lt hi)
      have hκc : ∀ i < k, Continuous (κ i) := fun i hi ↦ (hκ' i hi).1.continuous
      by_cases hjk : j = k
      · subst hjk
        let e_k : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (coordIdx hn j) 1
        let y_perp : EuclideanSpace ℝ (Fin n) := y₀ - y₀ (coordIdx hn j) • e_k
        let Φ : ℝ → ℝ := fun u ↦ mollifyAux hn j κ σ r G (y_perp + u • e_k) t
        have hΦc : Continuous Φ :=
          (mollifyAux_continuous hn j κ σ G hκc hσ.1.continuous hG).comp
            (continuous_const.prodMk ((continuous_const.add
              (continuous_id.smul continuous_const)).prodMk continuous_const))
        have hκj := hκ j (Nat.lt_succ_self j)
        have hκjc : Continuous (κ j) := hκj.1.continuous
        have hκj'c : Continuous (deriv (κ j)) := (contDiff_infty_iff_deriv.mp hκj.1).2.continuous
        let yk : ℝ := y₀ (coordIdx hn j)
        let A : ℝ := yk - 2 * r
        let B : ℝ := yk + 2 * r
        let u : Set ℝ := Ioo (-r / 3) (r / 3)
        have hu : u ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
        have hdecomp : ∀ (h s : ℝ),
            y₀ + h • e_k - (r * s) • e_k = y_perp + (yk + h - r * s) • e_k := fun h s ↦ by
          dsimp only [y_perp, yk]
          rw [sub_smul, add_smul]
          abel
        have hrewrite : ∀ h ∈ u,
            mollifyAux hn (j + 1) κ σ r G (y₀ + h • e_k) t =
              (1 / r) * ∫ v in A..B, κ j ((yk + h - v) / r) * Φ v := fun h hh ↦ by
          simp only [mollifyAux]
          have h1 : ∫ s in (-1 : ℝ)..1, κ j s * mollifyAux hn j κ σ r G
              (y₀ + h • e_k - (r * s) • e_k) t =
              (1 / r) * ∫ v in (yk + h - r)..(yk + h + r),
                κ j ((yk + h - v) / r) * Φ v := by
            have hcomp := intervalIntegral.integral_comp_sub_mul
              (f := fun v ↦ κ j ((yk + h - v) / r) * Φ v) (a := -1) (b := 1) (c := r)
              (d := yk + h) hr.ne'
            have hcongr : ∫ s in (-1 : ℝ)..1, κ j s * mollifyAux hn j κ σ r G
                (y₀ + h • e_k - (r * s) • e_k) t =
                ∫ s in (-1 : ℝ)..1,
                  κ j ((yk + h - (yk + h - r * s)) / r) * Φ (yk + h - r * s) :=
              intervalIntegral.integral_congr fun s _ ↦ by
                rw [hdecomp h s]
                have : (yk + h - (yk + h - r * s)) / r = s := by field_simp [hr.ne']; ring
                rw [this]
            rw [hcongr, hcomp]
            simp only [mul_neg, mul_one, sub_neg_eq_add, smul_eq_mul, one_div]
          rw [h1]
          congr 1
          refine (integral_eq_of_eq_zero_outside (f := fun v ↦ κ j ((yk + h - v) / r) * Φ v)
            (a := yk + h - r) (b := yk + h + r) (c := A) (d := B)
            (by dsimp only [A]; linarith [hh.1]) (by linarith) (by dsimp only [B]; linarith [hh.2])
            ((hκjc.comp ((continuous_const.sub continuous_id).div_const r)).mul hΦc) ?_).symm
          intro v hv
          rcases hv with hle | hge
          · rw [hκj.2 ((yk + h - v) / r) (Or.inr (by rw [le_div_iff₀ hr]; linarith)), zero_mul]
          · rw [hκj.2 ((yk + h - v) / r) (Or.inl (by rw [div_le_iff₀ hr]; linarith)), zero_mul]
        have hdiff_int := hasDerivAt_intervalIntegral_of_continuousOn
          (F := fun h v ↦ κ j ((yk + h - v) / r) * Φ v)
          (F' := fun h v ↦ (deriv (κ j) ((yk + h - v) / r) / r) * Φ v)
          (x₀ := 0) (a := A) (b := B) (u := u) hu
          (((hκjc.comp (((continuous_const.add continuous_fst).sub continuous_snd).div_const r)).mul
            (hΦc.comp continuous_snd)).continuousOn)
          (fun v _ h _ ↦ by
            have hlin : HasDerivAt (fun s : ℝ ↦ (yk + s - v) / r) (1 / r) h := by
              simpa using (((hasDerivAt_id h).const_add yk).sub_const v).div_const r
            have hd : HasDerivAt (κ j) (deriv (κ j) ((yk + h - v) / r)) ((yk + h - v) / r) :=
              (hκj.1.differentiable (by simp) _).hasDerivAt
            exact ((hd.comp h hlin).mul_const (Φ v)).congr_deriv (by ring))
          ((((hκj'c.comp (((continuous_const.add continuous_fst).sub
            continuous_snd).div_const r)).div_const r).mul
            (hΦc.comp continuous_snd)).continuousOn)
        have hderiv_raw := (hdiff_int.const_mul (1 / r)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hu hrewrite)
        refine hderiv_raw.congr_deriv ?_
        have hκj' := isGoodKernel_deriv hκj
        have hval : (1 / r) * ∫ v in A..B, deriv (κ j) ((yk + 0 - v) / r) / r * Φ v =
            (1 / r) * ((1 / r) * ∫ v in (yk - r)..(yk + r), deriv (κ j) ((yk - v) / r) * Φ v) := by
          have hpull : ∫ v in A..B, deriv (κ j) ((yk + 0 - v) / r) / r * Φ v =
              (1 / r) * ∫ v in A..B, deriv (κ j) ((yk - v) / r) * Φ v := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun v _ ↦ by simp only [add_zero]; ring
          rw [hpull]
          congr 2
          refine integral_eq_of_eq_zero_outside (f := fun v ↦ deriv (κ j) ((yk - v) / r) * Φ v)
            (by dsimp only [A]; linarith) (by linarith) (by dsimp only [B]; linarith)
            ((hκj'c.comp ((continuous_const.sub continuous_id).div_const r)).mul hΦc) fun v hv ↦ ?_
          rcases hv with hle | hge
          · rw [hκj'.2 ((yk - v) / r) (Or.inr (by rw [le_div_iff₀ hr]; linarith)), zero_mul]
          · rw [hκj'.2 ((yk - v) / r) (Or.inl (by rw [div_le_iff₀ hr]; linarith)), zero_mul]
        rw [hval]
        congr 1
        simp only [mollifyAux, Function.update_self]
        have hcomp := intervalIntegral.integral_comp_sub_mul
          (f := fun v ↦ deriv (κ j) ((yk - v) / r) * Φ v) (a := -1) (b := 1) (c := r)
          (d := yk) hr.ne'
        have hup : ∀ s, mollifyAux hn j (Function.update κ j (deriv (κ j))) σ r G
            (y₀ - (r * s) • e_k) t = Φ (yk - r * s) := by
          intro s
          have haux : ∀ m ≤ j, ∀ y,
              mollifyAux hn m (Function.update κ j (deriv (κ j))) σ r G y t =
                mollifyAux hn m κ σ r G y t := by
            intro m
            induction m with
            | zero => intro _ y; rfl
            | succ m ih =>
                intro hm y
                simp only [mollifyAux, Function.update_of_ne (by omega : m ≠ j)]
                exact intervalIntegral.integral_congr fun s' _ ↦ by rw [ih (by omega)]
          rw [haux j le_rfl]
          have heq : y₀ - (r * s) • e_k = y_perp + (yk - r * s) • e_k := by
            have := hdecomp 0 s; simpa using this
          rw [heq]
        have hcongr : ∫ s in (-1 : ℝ)..1, deriv (κ j) s *
            mollifyAux hn j (Function.update κ j (deriv (κ j))) σ r G (y₀ - (r * s) • e_k) t =
            ∫ s in (-1 : ℝ)..1,
              deriv (κ j) ((yk - (yk - r * s)) / r) * Φ (yk - r * s) :=
          intervalIntegral.integral_congr fun s _ ↦ by
            rw [hup s]
            have : (yk - (yk - r * s)) / r = s := by field_simp [hr.ne']; ring
            rw [this]
        rw [hcongr, hcomp]
        simp [mul_neg, smul_eq_mul, one_div]
      · have hjlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
        have hκu_c : ∀ i < k, Continuous (Function.update κ j (deriv (κ j)) i) := fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; simpa using (contDiff_infty_iff_deriv.mp (hκ' i hi).1).2.continuous
          · simpa [Function.update_of_ne hij] using hκc i hi
        have hc1 := mollifyAux_continuous hn k κ σ G hκc hσ.1.continuous hG
        have hc2 := mollifyAux_continuous hn k (Function.update κ j (deriv (κ j))) σ G
          hκu_c hσ.1.continuous hG
        let e_k := EuclideanSpace.single (coordIdx hn k) (1 : ℝ)
        let e_j := EuclideanSpace.single (coordIdx hn j) (1 : ℝ)
        have hm : Continuous (fun p : ℝ × ℝ ↦
            (r, y₀ + p.1 • e_j - (r * p.2) • e_k, t)) := by fun_prop
        have hdiff := hasDerivAt_intervalIntegral_of_continuousOn
          (F := fun h s ↦ κ k s * mollifyAux hn k κ σ r G (y₀ + h • e_j - (r * s) • e_k) t)
          (F' := fun h s ↦ κ k s * ((1 / r) * mollifyAux hn k (Function.update κ j (deriv (κ j)))
            σ r G (y₀ + h • e_j - (r * s) • e_k) t))
          (x₀ := 0) (a := -1) (b := 1) (u := univ) Filter.univ_mem
          ((((hκ k (Nat.lt_succ_self k)).1.continuous.comp continuous_snd).mul
            (hc1.comp hm)).continuousOn)
          (fun s _ h _ ↦ by
            have h1 := hasDerivAt_mollifyAux_space hn k κ σ hr (y₀ + h • e_j - (r * s) • e_k) t
              hjlt (by omega) hκ' hσ hG
            have hshift := h1.comp_of_eq h ((hasDerivAt_id h).sub_const h) (by simp)
            dsimp only [Function.comp_def, id_eq] at hshift
            have hfun : (fun w : ℝ ↦ mollifyAux hn k κ σ r G
                (y₀ + h • e_j - (r * s) • e_k + (w - h) • e_j) t) =
                fun w : ℝ ↦ mollifyAux hn k κ σ r G (y₀ + w • e_j - (r * s) • e_k) t := by
              ext w; congr 1; rw [sub_smul]; abel
            rw [hfun] at hshift
            simpa using hshift.const_mul (κ k s))
          ((((hκ k (Nat.lt_succ_self k)).1.continuous.comp continuous_snd).mul
            (continuous_const.mul (hc2.comp hm))).continuousOn)
        refine hdiff.congr_deriv ?_
        simp only [mollifyAux, Function.update_of_ne (Ne.symm hjk), zero_smul, add_zero]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Normal-radius derivative of `mollifyAux`. -/
theorem hasDerivAt_mollifyAux_rad (hn : 0 < n) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) {r₀ : ℝ}, 0 < r₀ →
      ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      (∀ j < k, IsGoodKernel (-2 / 3) (2 / 3) (κ j)) →
      IsGoodKernel (1 / 6) (5 / 6) σ → Continuous (uncurry G) →
      HasDerivAt (fun r ↦ mollifyAux hn k κ σ r G y t)
        (-(2 / r₀) * mollifyAux hn k κ (dilDeriv σ) r₀ G y t -
          (1 / r₀) * ∑ j ∈ Finset.range k,
            mollifyAux hn k (Function.update κ j (dilDeriv (κ j))) σ r₀ G y t) r₀
  | 0, _, σ, r₀, hr₀, G, y, t, _, hσ, hG => by
      have hσc : Continuous σ := hσ.1.continuous
      have hσ'c : Continuous (deriv σ) := (contDiff_infty_iff_deriv.mp hσ.1).2.continuous
      have hDσ : IsGoodKernel (1 / 6) (5 / 6) (dilDeriv σ) := isGoodKernel_dilDeriv hσ
      let A : ℝ := t - 2 * r₀ ^ 2
      let B : ℝ := t + r₀ ^ 2
      let u : Set ℝ := Ioo (4 / 5 * r₀) (6 / 5 * r₀)
      have hu : u ∈ 𝓝 r₀ := Ioo_mem_nhds (by linarith) (by linarith)
      have hrewrite : ∀ r ∈ u,
          mollifyAux hn 0 (fun _ ↦ 0) σ r G y t =
            ∫ v in A..B, (1 / r ^ 2) * σ ((t - v) / r ^ 2) * G y v := fun r hr ↦ by
        have hr_pos : 0 < r := by linarith [hr.1]
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
        simp only [mollifyAux]
        have hcomp := intervalIntegral.integral_comp_sub_mul
          (f := fun v ↦ σ ((t - v) / r ^ 2) * G y v) (a := 0) (b := 1) (c := r ^ 2)
          (d := t) hr2.ne'
        have hcongr : ∫ τ in (0 : ℝ)..1, σ τ * G y (t - r ^ 2 * τ) =
            ∫ τ in (0 : ℝ)..1, σ ((t - (t - r ^ 2 * τ)) / r ^ 2) * G y (t - r ^ 2 * τ) :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            have : (t - (t - r ^ 2 * τ)) / r ^ 2 = τ := by field_simp [hr2.ne']; ring
            rw [this]
        rw [hcongr, hcomp]
        simp only [mul_zero, sub_zero, mul_one, smul_eq_mul]
        have hpull : (r ^ 2)⁻¹ * ∫ v in (t - r ^ 2)..t, σ ((t - v) / r ^ 2) * G y v =
            ∫ v in (t - r ^ 2)..t, (1 / r ^ 2) * σ ((t - v) / r ^ 2) * G y v := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hpull]
        refine (integral_eq_of_eq_zero_outside
          (f := fun v ↦ (1 / r ^ 2) * σ ((t - v) / r ^ 2) * G y v)
          (a := t - r ^ 2) (b := t) (c := A) (d := B)
          (by dsimp only [A]; nlinarith [hr.2, hr₀]) (by linarith)
          (by dsimp only [B]; nlinarith [hr₀])
          ((continuous_const.mul (hσc.comp ((continuous_const.sub continuous_id).div_const _))).mul
            (hG.comp (continuous_const.prodMk continuous_id))) ?_).symm
        intro v hv
        rcases hv with hle | hge
        · rw [hσ.2 ((t - v) / r ^ 2) (Or.inr (by rw [le_div_iff₀ hr2]; linarith)),
            mul_zero, zero_mul]
        · rw [hσ.2 ((t - v) / r ^ 2) (Or.inl (by rw [div_le_iff₀ hr2]; linarith)),
            mul_zero, zero_mul]
      have hdiff_int := hasDerivAt_intervalIntegral_of_continuousOn
        (F := fun r v ↦ (1 / r ^ 2) * σ ((t - v) / r ^ 2) * G y v)
        (F' := fun r v ↦ (-(2 / r) * (1 / r ^ 2) * dilDeriv σ ((t - v) / r ^ 2)) * G y v)
        (x₀ := r₀) (a := A) (b := B) (u := u) hu
        (by
          refine ContinuousOn.mul ?_ (hG.comp (continuous_const.prodMk continuous_snd)).continuousOn
          refine ContinuousOn.mul (continuousOn_const.div (continuous_fst.pow 2).continuousOn
            fun p hp ↦ pow_ne_zero 2 (by linarith [hp.1.1] : p.1 ≠ 0)) ?_
          exact hσc.comp_continuousOn ((continuous_const.sub continuous_snd).continuousOn.div
            (continuous_fst.pow 2).continuousOn
            fun p hp ↦ pow_ne_zero 2 (by linarith [hp.1.1] : p.1 ≠ 0)))
        (fun v _ r hr ↦ by
          have hr_pos : 0 < r := by linarith [hr.1]
          have hd1 : HasDerivAt (fun s : ℝ ↦ 1 / s ^ 2) (-(2 / r ^ 3)) r := by
            have h1 : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 / r ^ 3)) r :=
              ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr_pos.ne')).congr_deriv
                (by field_simp [hr_pos.ne']; ring)
            simpa only [one_div] using h1
          have hd_arg : HasDerivAt (fun s : ℝ ↦ (t - v) / s ^ 2) (-(2 * (t - v) / r ^ 3)) r := by
            have h1 : HasDerivAt (fun s : ℝ ↦ (t - v) * (1 / s ^ 2))
                (-(2 * (t - v) / r ^ 3)) r := (hd1.const_mul (t - v)).congr_deriv (by ring)
            simpa only [mul_one_div] using h1
          have hd2 : HasDerivAt (fun s : ℝ ↦ σ ((t - v) / s ^ 2))
              (deriv σ ((t - v) / r ^ 2) * (-(2 * (t - v) / r ^ 3))) r :=
            ((hσ.1.differentiable (by simp) _).hasDerivAt).comp r hd_arg
          refine ((hd1.mul hd2).mul_const (G y v)).congr_deriv ?_
          rw [dilDeriv_eq (hσ.1.differentiable (by simp))]
          field_simp [hr_pos.ne']; ring)
        (by
          refine ContinuousOn.mul ?_ (hG.comp (continuous_const.prodMk continuous_snd)).continuousOn
          refine ContinuousOn.mul (ContinuousOn.mul
            ((continuousOn_const (c := (2 : ℝ)).div continuous_fst.continuousOn
              fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)).neg)
            (continuousOn_const.div (continuous_fst.pow 2).continuousOn
              fun p hp ↦ pow_ne_zero 2 (by linarith [hp.1.1] : p.1 ≠ 0))) ?_
          exact hDσ.1.continuous.comp_continuousOn
            ((continuous_const.sub continuous_snd).continuousOn.div
              (continuous_fst.pow 2).continuousOn
              fun p hp ↦ pow_ne_zero 2 (by linarith [hp.1.1] : p.1 ≠ 0)))
      have hderiv_raw := hdiff_int.congr_of_eventuallyEq (Filter.eventually_of_mem hu hrewrite)
      refine hderiv_raw.congr_deriv ?_
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, mollifyAux]
      have hr02 : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀
      have hpull : ∫ v in A..B, -(2 / r₀) * (1 / r₀ ^ 2) * dilDeriv σ ((t - v) / r₀ ^ 2) * G y v =
          -(2 / r₀) * ((1 / r₀ ^ 2) * ∫ v in A..B, dilDeriv σ ((t - v) / r₀ ^ 2) * G y v) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun v _ ↦ by ring
      rw [hpull]
      congr 1
      rw [integral_eq_of_eq_zero_outside (f := fun v ↦ dilDeriv σ ((t - v) / r₀ ^ 2) * G y v)
        (a := t - r₀ ^ 2) (b := t) (c := A) (d := B)
        (by dsimp only [A]; nlinarith [hr₀]) (by linarith) (by dsimp only [B]; nlinarith [hr₀])
        ((hDσ.1.continuous.comp ((continuous_const.sub continuous_id).div_const _)).mul
          (hG.comp (continuous_const.prodMk continuous_id))) fun v hv ↦ by
            rcases hv with hle | hge
            · rw [hDσ.2 ((t - v) / r₀ ^ 2) (Or.inr (by rw [le_div_iff₀ hr02]; linarith)), zero_mul]
            · rw [hDσ.2 ((t - v) / r₀ ^ 2) (Or.inl (by rw [div_le_iff₀ hr02]; linarith)), zero_mul]
        ]
      have hcomp := intervalIntegral.integral_comp_sub_mul
        (f := fun v ↦ dilDeriv σ ((t - v) / r₀ ^ 2) * G y v) (a := 0) (b := 1) (c := r₀ ^ 2)
        (d := t) hr02.ne'
      have hcongr : ∫ τ in (0 : ℝ)..1, dilDeriv σ τ * G y (t - r₀ ^ 2 * τ) =
          ∫ τ in (0 : ℝ)..1,
            dilDeriv σ ((t - (t - r₀ ^ 2 * τ)) / r₀ ^ 2) * G y (t - r₀ ^ 2 * τ) :=
        intervalIntegral.integral_congr fun τ _ ↦ by
          have : (t - (t - r₀ ^ 2 * τ)) / r₀ ^ 2 = τ := by field_simp [hr02.ne']; ring
          rw [this]
      rw [hcongr, hcomp]
      simp [smul_eq_mul, one_div]
  | k + 1, κ, σ, r₀, hr₀, G, y, t, hκ, hσ, hG => by
      have hκ' : ∀ j < k, IsGoodKernel (-2 / 3) (2 / 3) (κ j) :=
        fun j hj ↦ hκ j (Nat.lt_succ_of_lt hj)
      have hκc : ∀ j < k, Continuous (κ j) := fun j hj ↦ (hκ' j hj).1.continuous
      have hκk := hκ k (Nat.lt_succ_self k)
      have hDκk := isGoodKernel_dilDeriv hκk
      have hDσ := isGoodKernel_dilDeriv hσ
      let e_k : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (coordIdx hn k) 1
      let y_perp : EuclideanSpace ℝ (Fin n) := y - y (coordIdx hn k) • e_k
      let yk : ℝ := y (coordIdx hn k)
      let Φ : ℝ → ℝ → ℝ := fun r v ↦ mollifyAux hn k κ σ r G (y_perp + v • e_k) t
      let dΦ : ℝ → ℝ → ℝ := fun r v ↦
        -(2 / r) * mollifyAux hn k κ (dilDeriv σ) r G (y_perp + v • e_k) t -
          (1 / r) * ∑ j ∈ Finset.range k,
            mollifyAux hn k (Function.update κ j (dilDeriv (κ j))) σ r G (y_perp + v • e_k) t
      have hΦ_cont : Continuous (uncurry Φ) :=
        (mollifyAux_continuous hn k κ σ G hκc hσ.1.continuous hG).comp
          (continuous_fst.prodMk ((continuous_const.add
            (continuous_snd.smul continuous_const)).prodMk continuous_const))
      have hdΦ_cont : ContinuousOn (uncurry dΦ) (Ioo (4 / 5 * r₀) (6 / 5 * r₀) ×ˢ univ) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ -(2 / p.1) *
            mollifyAux hn k κ (dilDeriv σ) p.1 G (y_perp + p.2 • e_k) t)
            (Ioo (4 / 5 * r₀) (6 / 5 * r₀) ×ˢ univ) :=
          (((continuousOn_const (c := (2 : ℝ))).div continuous_fst.continuousOn
            fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)).neg).mul
            ((mollifyAux_continuous hn k κ (dilDeriv σ) G hκc hDσ.1.continuous hG).comp
              (continuous_fst.prodMk ((continuous_const.add
                (continuous_snd.smul continuous_const)).prodMk continuous_const))).continuousOn
        have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / p.1) * ∑ j ∈ Finset.range k,
            mollifyAux hn k (Function.update κ j (dilDeriv (κ j))) σ p.1 G
              (y_perp + p.2 • e_k) t)
            (Ioo (4 / 5 * r₀) (6 / 5 * r₀) ×ˢ univ) := by
          refine ((continuousOn_const (c := (1 : ℝ))).div continuous_fst.continuousOn
            fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)).mul ?_
          refine continuousOn_finsetSum _ fun j hj ↦ ?_
          have hκuc : ∀ i < k, Continuous (Function.update κ j (dilDeriv (κ j)) i) := fun i hi ↦ by
            by_cases hij : i = j
            · subst hij; simpa using (isGoodKernel_dilDeriv (hκ' i hi)).1.continuous
            · simpa [Function.update_of_ne hij] using hκc i hi
          exact ((mollifyAux_continuous hn k (Function.update κ j (dilDeriv (κ j))) σ G
            hκuc hσ.1.continuous hG).comp (continuous_fst.prodMk ((continuous_const.add
              (continuous_snd.smul continuous_const)).prodMk continuous_const))).continuousOn
        exact h1.sub h2
      let A : ℝ := yk - 2 * r₀
      let B : ℝ := yk + 2 * r₀
      let u : Set ℝ := Ioo (4 / 5 * r₀) (6 / 5 * r₀)
      have hu : u ∈ 𝓝 r₀ := Ioo_mem_nhds (by linarith) (by linarith)
      have hdecomp : ∀ (r s : ℝ), y - (r * s) • e_k = y_perp + (yk - r * s) • e_k := fun r s ↦ by
        dsimp only [y_perp, yk]; rw [sub_smul]; abel
      have hrewrite : ∀ r ∈ u,
          mollifyAux hn (k + 1) κ σ r G y t =
            ∫ v in A..B, (1 / r) * κ k ((yk - v) / r) * Φ r v := fun r hr ↦ by
        have hr_pos : 0 < r := by linarith [hr.1]
        simp only [mollifyAux]
        have hcomp := intervalIntegral.integral_comp_sub_mul
          (f := fun v ↦ κ k ((yk - v) / r) * Φ r v) (a := -1) (b := 1) (c := r)
          (d := yk) hr_pos.ne'
        have hcongr : ∫ s in (-1 : ℝ)..1, κ k s * mollifyAux hn k κ σ r G
            (y - (r * s) • e_k) t =
            ∫ s in (-1 : ℝ)..1, κ k ((yk - (yk - r * s)) / r) * Φ r (yk - r * s) :=
          intervalIntegral.integral_congr fun s _ ↦ by
            rw [hdecomp r s]
            have : (yk - (yk - r * s)) / r = s := by field_simp [hr_pos.ne']; ring
            rw [this]
        rw [hcongr, hcomp]
        simp only [mul_neg, mul_one, sub_neg_eq_add, smul_eq_mul]
        have hpull : r⁻¹ * ∫ v in (yk - r)..(yk + r), κ k ((yk - v) / r) * Φ r v =
            ∫ v in (yk - r)..(yk + r), (1 / r) * κ k ((yk - v) / r) * Φ r v := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hpull]
        refine (integral_eq_of_eq_zero_outside
          (f := fun v ↦ (1 / r) * κ k ((yk - v) / r) * Φ r v)
          (a := yk - r) (b := yk + r) (c := A) (d := B)
          (by dsimp only [A]; linarith [hr.2]) (by linarith) (by dsimp only [B]; linarith [hr.2])
          ((continuous_const.mul (hκk.1.continuous.comp
            ((continuous_const.sub continuous_id).div_const r))).mul
              (hΦ_cont.comp (continuous_const.prodMk continuous_id))) ?_).symm
        intro v hv
        rcases hv with hle | hge
        · rw [hκk.2 ((yk - v) / r) (Or.inr (by rw [le_div_iff₀ hr_pos]; linarith)),
            mul_zero, zero_mul]
        · rw [hκk.2 ((yk - v) / r) (Or.inl (by rw [div_le_iff₀ hr_pos]; linarith)),
            mul_zero, zero_mul]
      have hdiff_int := hasDerivAt_intervalIntegral_of_continuousOn
        (F := fun r v ↦ (1 / r) * κ k ((yk - v) / r) * Φ r v)
        (F' := fun r v ↦ (-(1 / r) * (1 / r) * dilDeriv (κ k) ((yk - v) / r)) * Φ r v +
          ((1 / r) * κ k ((yk - v) / r)) * dΦ r v)
        (x₀ := r₀) (a := A) (b := B) (u := u) hu
        (by
          refine ContinuousOn.mul ?_ hΦ_cont.continuousOn
          exact ((continuousOn_const (c := (1 : ℝ))).div continuous_fst.continuousOn
            fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)).mul
            (hκk.1.continuous.comp_continuousOn
              ((continuous_const.sub continuous_snd).continuousOn.div
              continuous_fst.continuousOn fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0))))
        (fun v _ r hr ↦ by
          have hr_pos : 0 < r := by linarith [hr.1]
          have hd1 : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / r ^ 2)) r := by
            simpa only [one_div] using hasDerivAt_inv hr_pos.ne'
          have hd_arg : HasDerivAt (fun s : ℝ ↦ (yk - v) / s) (-((yk - v) / r ^ 2)) r := by
            have h1 : HasDerivAt (fun s : ℝ ↦ (yk - v) * (1 / s)) (-((yk - v) / r ^ 2)) r :=
              (hd1.const_mul (yk - v)).congr_deriv (by ring)
            simpa only [mul_one_div] using h1
          have hd2 : HasDerivAt (fun s : ℝ ↦ κ k ((yk - v) / s))
              (deriv (κ k) ((yk - v) / r) * (-((yk - v) / r ^ 2))) r :=
            ((hκk.1.differentiable (by simp) _).hasDerivAt).comp r hd_arg
          have hd_kern : HasDerivAt (fun s : ℝ ↦ (1 / s) * κ k ((yk - v) / s))
              (-(1 / r) * (1 / r) * dilDeriv (κ k) ((yk - v) / r)) r := by
            refine (hd1.mul hd2).congr_deriv ?_
            rw [dilDeriv_eq (hκk.1.differentiable (by simp))]
            field_simp [hr_pos.ne']; ring
          have hd_phi : HasDerivAt (fun s : ℝ ↦ Φ s v) (dΦ r v) r :=
            hasDerivAt_mollifyAux_rad hn k κ σ hr_pos (y_perp + v • e_k) t hκ' hσ hG
          exact hd_kern.mul hd_phi)
        (by
          refine ContinuousOn.add ?_ ?_
          · refine ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.mul
              (((continuousOn_const (c := (1 : ℝ))).div continuous_fst.continuousOn
                fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)).neg)
              ((continuousOn_const (c := (1 : ℝ))).div continuous_fst.continuousOn
                fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)))
              (hDκk.1.continuous.comp_continuousOn
                ((continuous_const.sub continuous_snd).continuousOn.div
                  continuous_fst.continuousOn
                  fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)))) hΦ_cont.continuousOn
          · refine ContinuousOn.mul ?_ (hdΦ_cont.mono (Set.prod_mono subset_rfl (subset_univ _)))
            exact ((continuousOn_const (c := (1 : ℝ))).div continuous_fst.continuousOn
              fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0)).mul
              (hκk.1.continuous.comp_continuousOn
                ((continuous_const.sub continuous_snd).continuousOn.div
                  continuous_fst.continuousOn
                  fun p hp ↦ (by linarith [hp.1.1] : p.1 ≠ 0))))
      have hderiv_raw := hdiff_int.congr_of_eventuallyEq (Filter.eventually_of_mem hu hrewrite)
      refine hderiv_raw.congr_deriv ?_
      have hcont_t1 : Continuous (fun v ↦
          (-(1 / r₀) * (1 / r₀) * dilDeriv (κ k) ((yk - v) / r₀)) * Φ r₀ v) :=
        ((continuous_const.mul (hDκk.1.continuous.comp
          ((continuous_const.sub continuous_id).div_const r₀))).mul
            (hΦ_cont.comp (continuous_const.prodMk continuous_id)))
      have hd_v : Continuous (fun v ↦ dΦ r₀ v) := by
        have hm : Continuous (fun v : ℝ ↦ (r₀, v)) := by fun_prop
        exact continuousOn_univ.mp (hdΦ_cont.comp (s := univ) hm.continuousOn
          fun v _ ↦ ⟨⟨by linarith, by linarith⟩, mem_univ v⟩)
      have hcont_t2 : Continuous (fun v ↦ (1 / r₀) * κ k ((yk - v) / r₀) * dΦ r₀ v) :=
        (continuous_const.mul (hκk.1.continuous.comp
          ((continuous_const.sub continuous_id).div_const r₀))).mul hd_v
      rw [intervalIntegral.integral_add (hcont_t1.intervalIntegrable _ _)
        (hcont_t2.intervalIntegrable _ _)]
      have hback : ∀ (f_k : ℝ → ℝ) (Ψ : ℝ → ℝ),
          IsGoodKernel (-2 / 3) (2 / 3) f_k → Continuous Ψ →
          (1 / r₀) * ∫ v in A..B, f_k ((yk - v) / r₀) * Ψ v =
            ∫ s in (-1 : ℝ)..1, f_k s * Ψ (yk - r₀ * s) := fun f_k Ψ hfk hΨ ↦ by
        rw [integral_eq_of_eq_zero_outside (f := fun v ↦ f_k ((yk - v) / r₀) * Ψ v)
          (a := yk - r₀) (b := yk + r₀) (c := A) (d := B)
          (by dsimp only [A]; linarith) (by linarith) (by dsimp only [B]; linarith)
          ((hfk.1.continuous.comp ((continuous_const.sub continuous_id).div_const r₀)).mul hΨ)
          fun v hv ↦ by
            rcases hv with hle | hge
            · rw [hfk.2 ((yk - v) / r₀) (Or.inr (by rw [le_div_iff₀ hr₀]; linarith)), zero_mul]
            · rw [hfk.2 ((yk - v) / r₀) (Or.inl (by rw [div_le_iff₀ hr₀]; linarith)), zero_mul]
          ]
        have hcomp := intervalIntegral.integral_comp_sub_mul
          (f := fun v ↦ f_k ((yk - v) / r₀) * Ψ v) (a := -1) (b := 1) (c := r₀)
          (d := yk) hr₀.ne'
        have hcongr : ∫ s in (-1 : ℝ)..1, f_k s * Ψ (yk - r₀ * s) =
            ∫ s in (-1 : ℝ)..1, f_k ((yk - (yk - r₀ * s)) / r₀) * Ψ (yk - r₀ * s) :=
          intervalIntegral.integral_congr fun s _ ↦ by
            have : (yk - (yk - r₀ * s)) / r₀ = s := by field_simp [hr₀.ne']; ring
            rw [this]
        rw [hcongr, hcomp]
        simp [mul_neg, smul_eq_mul, one_div]
      have hpart1 : ∫ v in A..B,
          -(1 / r₀) * (1 / r₀) * dilDeriv (κ k) ((yk - v) / r₀) * Φ r₀ v =
          -(1 / r₀) * mollifyAux hn (k + 1) (Function.update κ k (dilDeriv (κ k))) σ r₀ G y t := by
        have hpull : ∫ v in A..B, -(1 / r₀) * (1 / r₀) * dilDeriv (κ k) ((yk - v) / r₀) * Φ r₀ v =
            -(1 / r₀) * ((1 / r₀) * ∫ v in A..B, dilDeriv (κ k) ((yk - v) / r₀) * Φ r₀ v) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hpull, hback _ (fun v ↦ Φ r₀ v) hDκk
          (hΦ_cont.comp (by fun_prop : Continuous fun v : ℝ ↦ (r₀, v)))]
        congr 1
        simp only [mollifyAux, Function.update_self]
        have hup : ∀ m ≤ k, ∀ z,
            mollifyAux hn m (Function.update κ k (dilDeriv (κ k))) σ r₀ G z t =
              mollifyAux hn m κ σ r₀ G z t := by
          intro m; induction m with
          | zero => intro _ z; rfl
          | succ m ih =>
              intro hm z
              simp only [mollifyAux, Function.update_of_ne (by omega : m ≠ k)]
              exact intervalIntegral.integral_congr fun s' _ ↦ by rw [ih (by omega)]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [hup k le_rfl, hdecomp r₀ s]
      have hpart2 : ∫ v in A..B, (1 / r₀) * κ k ((yk - v) / r₀) * dΦ r₀ v =
          -(2 / r₀) * mollifyAux hn (k + 1) κ (dilDeriv σ) r₀ G y t -
            (1 / r₀) * ∑ j ∈ Finset.range k,
              mollifyAux hn (k + 1) (Function.update κ j (dilDeriv (κ j))) σ r₀ G y t := by
        have hpull : ∫ v in A..B, (1 / r₀) * κ k ((yk - v) / r₀) * dΦ r₀ v =
            (1 / r₀) * ∫ v in A..B, κ k ((yk - v) / r₀) * dΦ r₀ v := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hpull, hback _ (fun v ↦ dΦ r₀ v) hκk hd_v]
        have hterm_cont : ∀ j ∈ Finset.range k, Continuous (fun s ↦
            κ k s * mollifyAux hn k (Function.update κ j (dilDeriv (κ j))) σ r₀ G
              (y_perp + (yk - r₀ * s) • e_k) t) := fun j _ ↦ by
          have hκuc : ∀ i < k, Continuous (Function.update κ j (dilDeriv (κ j)) i) := fun i hi ↦ by
            by_cases hij : i = j
            · subst hij; simpa using (isGoodKernel_dilDeriv (hκ' i hi)).1.continuous
            · simpa [Function.update_of_ne hij] using hκc i hi
          have hm : Continuous (fun s : ℝ ↦ (r₀, y_perp + (yk - r₀ * s) • e_k, t)) := by fun_prop
          exact hκk.1.continuous.mul
            ((mollifyAux_continuous hn k (Function.update κ j (dilDeriv (κ j))) σ G
              hκuc hσ.1.continuous hG).comp hm)
        have hsplit : ∫ s in (-1 : ℝ)..1, κ k s * dΦ r₀ (yk - r₀ * s) =
            (∫ s in (-1 : ℝ)..1, -(2 / r₀) * (κ k s * mollifyAux hn k κ (dilDeriv σ) r₀ G
              (y_perp + (yk - r₀ * s) • e_k) t)) -
            (∫ s in (-1 : ℝ)..1, (1 / r₀) * ∑ j ∈ Finset.range k,
              κ k s * mollifyAux hn k (Function.update κ j (dilDeriv (κ j))) σ r₀ G
                (y_perp + (yk - r₀ * s) • e_k) t) := by
          have hm : Continuous (fun s : ℝ ↦ (r₀, y_perp + (yk - r₀ * s) • e_k, t)) := by fun_prop
          have h1c : Continuous (fun s ↦ -(2 / r₀) * (κ k s * mollifyAux hn k κ (dilDeriv σ) r₀ G
              (y_perp + (yk - r₀ * s) • e_k) t)) :=
            continuous_const.mul (hκk.1.continuous.mul
              ((mollifyAux_continuous hn k κ (dilDeriv σ) G hκc hDσ.1.continuous hG).comp hm))
          have h2c : Continuous (fun s ↦ (1 / r₀) * ∑ j ∈ Finset.range k,
              κ k s * mollifyAux hn k (Function.update κ j (dilDeriv (κ j))) σ r₀ G
                (y_perp + (yk - r₀ * s) • e_k) t) :=
            continuous_const.mul (continuous_finsetSum _ hterm_cont)
          rw [← intervalIntegral.integral_sub (h1c.intervalIntegrable _ _)
            (h2c.intervalIntegrable _ _)]
          exact intervalIntegral.integral_congr fun s _ ↦ by
            dsimp only [dΦ]
            rw [mul_sub, ← mul_assoc (κ k s) (1 / r₀), mul_comm (κ k s) (1 / r₀), mul_assoc,
              Finset.mul_sum]
            ring
        rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        congr 1
        · congr 1; simp only [mollifyAux]
          exact intervalIntegral.integral_congr fun s _ ↦ by rw [hdecomp r₀ s]
        · congr 1
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : k ≠ j := (Finset.mem_range.mp hj).ne'
            simp only [mollifyAux, Function.update_of_ne hne]
            exact intervalIntegral.integral_congr fun s _ ↦ by rw [hdecomp r₀ s]
          · exact fun j hj ↦ (hterm_cont j hj).intervalIntegrable _ _
      rw [hpart1, hpart2, Finset.sum_range_succ]
      ring


/-- `projTang` is invariant under translation in the last coordinate. -/
@[simp]
theorem projTang_add_last (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    projTang hn (y + a • EuclideanSpace.single (lastIdx hn) 1) = projTang hn y := by
  ext i
  by_cases hi : i = lastIdx hn
  · subst hi; simp [projTang]
  · simp [projTang, Ne.symm hi]

/-- `projTang` fixes points on `{y_{n-1} = 0}`. -/
theorem projTang_eq_self_of_last_zero (hn : 0 < n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y (lastIdx hn) = 0) : projTang hn y = y := by
  simp [projTang, hy]

/-- `IsGoodKernel` exposes smoothness and compact support. -/
@[simp]
theorem isGoodKernel_iff {a b : ℝ} {f : ℝ → ℝ} :
    IsGoodKernel a b f ↔ ContDiff ℝ ∞ f ∧ ∀ x, x ≤ a ∨ b ≤ x → f x = 0 :=
  Iff.rfl

/-- `radCutoff` has zero derivative for `r ≥ 1`. -/
theorem radCutoff_deriv_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : deriv radCutoff r = 0 := by
  by_cases hgt : 1 < r
  · have hev : radCutoff =ᶠ[𝓝 r] 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ radCutoff_zero hs.le
    rw [hev.deriv_eq]; simp
  · have heq : r = 1 := le_antisymm (not_lt.mp hgt) hr
    subst heq
    have hcont := (contDiff_infty_iff_deriv.mp contDiff_radCutoff).2.continuous
    have ht1 : Tendsto (deriv radCutoff) (𝓝[>] 1) (𝓝 (deriv radCutoff 1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (deriv radCutoff) (𝓝[>] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hev : radCutoff =ᶠ[𝓝 s] 0 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hs) fun w hw ↦ radCutoff_zero hw.le
        rw [hev.deriv_eq]; simp)
    exact tendsto_nhds_unique ht1 ht2

/-- `mollifyAux` is invariant under shifting `y` along `e_{n-1}` when `G` is. -/
theorem mollifyAux_add_last (hn : 0 < n)
    {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hG_last : ∀ x (a : ℝ) u, G (x + a • EuclideanSpace.single (lastIdx hn) 1) u = G x u) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (r a : ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      mollifyAux hn k κ σ r G (y + a • EuclideanSpace.single (lastIdx hn) 1) t =
        mollifyAux hn k κ σ r G y t
  | 0, _, σ, r, a, y, t => by
      simp only [mollifyAux]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [hG_last]
  | k + 1, κ, σ, r, a, y, t => by
      simp only [mollifyAux]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have heq : y + a • EuclideanSpace.single (lastIdx hn) 1 -
          (r * s) • EuclideanSpace.single (coordIdx hn k) 1 =
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) +
            a • EuclideanSpace.single (lastIdx hn) 1 := by abel
      rw [heq, mollifyAux_add_last hn hG_last k κ σ r a _ t]

/-- Translating `(y, t)` commutes with `mollifyAux` at fixed radius `r`. -/
theorem mollifyAux_shift (hn : 0 < n) (dy : EuclideanSpace ℝ (Fin n)) (dt : ℝ) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (r : ℝ)
      (G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      mollifyAux hn k κ σ r G (y + dy) (t + dt) =
        mollifyAux hn k κ σ r (fun x s ↦ G (x + dy) (s + dt)) y t
  | 0, _, σ, r, G, y, t => by
      simp only [mollifyAux]
      exact intervalIntegral.integral_congr fun τ _ ↦ by congr 2; ring
  | k + 1, κ, σ, r, G, y, t => by
      simp only [mollifyAux]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have heq : y + dy - (r * s) • EuclideanSpace.single (coordIdx hn k) 1 =
          (y - (r * s) • EuclideanSpace.single (coordIdx hn k) 1) + dy := by abel
      rw [heq, mollifyAux_shift hn dy dt k κ σ r G _ t]

/-- `mollifyAux` vanishes at time `t₀` whenever `G` vanishes on all times `≤ t₀`. -/
theorem mollifyAux_eq_zero_of_le (hn : 0 < n) {t₀ : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hG0 : ∀ x s, s ≤ t₀ → G x s = 0) :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (r : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      mollifyAux hn k κ σ r G y t₀ = 0
  | 0, _, σ, r, y => by
      simp only [mollifyAux]
      refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le zero_le_one] at hτ
      have hle : t₀ - r ^ 2 * τ ≤ t₀ := by nlinarith [sq_nonneg r, hτ.1]
      rw [hG0 y _ hle, mul_zero]
  | k + 1, κ, σ, r, y => by
      simp only [mollifyAux]
      refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans intervalIntegral.integral_zero
      rw [mollifyAux_eq_zero_of_le hn hG0 k κ σ r _, mul_zero]

/-- The integral mass of `(κ, σ)` is bounded by `kernelWeight`. -/
theorem abs_kernelMass_le :
    ∀ k (κ : ℕ → ℝ → ℝ) (σ : ℝ → ℝ),
      |(∫ τ in (0 : ℝ)..1, σ τ) * ∏ j ∈ Finset.range k, ∫ s in (-1 : ℝ)..1, κ j s| ≤
        kernelWeight k κ σ
  | 0, _, σ => by
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, kernelWeight]
      exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
  | k + 1, κ, σ => by
      rw [Finset.prod_range_succ, ← mul_assoc, abs_mul,
        mul_comm _ (|∫ s in (-1 : ℝ)..1, κ k s|)]
      simp only [kernelWeight]
      exact mul_le_mul (intervalIntegral.abs_integral_le_integral_abs (by norm_num))
        (abs_kernelMass_le k κ σ) (abs_nonneg _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _)

end Mollifier

end TauCeti.PDE

end
