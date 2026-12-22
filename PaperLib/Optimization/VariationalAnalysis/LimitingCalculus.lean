/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
public import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Finite-Dimensional Limiting Maximum Rule and Calculus Witnesses

Finite-dimensional Mordukhovich limiting calculus in real Hilbert spaces, extending
`LimitingCoincidence` and `LimitingSumRule` with:

1. **Finite pointwise maximum rule**: local Lipschitz persistence (`isLocallyLipschitzAt_sup'`) and
   active-simplex limiting subdifferential inclusions for `Finset.univ.sup'` on real and
   locally finite locally Lipschitz extended-real families.
2. **Non-vacuity and sharpness witnesses**: positive `[Nontrivial]` witnesses for the constrained
   indicator sum rule and the pointwise maximum rule, plus a counterexample showing failure of the
   sum rule without local Lipschitz continuity.

## Main declarations

- `VariationalAnalysis.isLocallyLipschitzAt_sup'`,
  `VariationalAnalysis.innerLimitingSubdiff_sup'_subset`,
  `VariationalAnalysis.limitingSubdiff_sup'_subset`,
  `VariationalAnalysis.innerLimitingSubdiff_sup'_ereal_subset`.
- `VariationalAnalysis.exists_nontrivial_limiting_sum_rule`,
  `VariationalAnalysis.exists_nontrivial_limiting_max_rule`,
  `VariationalAnalysis.exists_nontrivial_not_limiting_sum_rule_of_not_lipschitz`.

## References

* Nguyen Huy Hung, Hoang Ngoc Tuan, Nguyen Van Tuyen, *On approximate quasi Pareto solutions in
  nonsmooth semi-infinite interval-valued vector optimization problems*, arXiv:2201.09000 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))
    (by simpa using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hbc))

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma tendsto_finset_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma innerFrechetSubdiff_of_quad_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {b g : H} {c : ℝ} (hc : 0 ≤ c)
    (hmin : ∀ᶠ y in 𝓝 b, f b + ⟪g, y - b⟫_ℝ - c * ‖y - b‖ ^ 2 ≤ f y) :
    g ∈ innerFrechetSubdiff (fun z ↦ (f z : EReal)) b := by
  rw [mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hmin
  refine ⟨min r (ε / (c + 1)), lt_min hr (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  have h1 : f b + ⟪g, y - b⟫_ℝ - c * ‖y - b‖ ^ 2 ≤ f y :=
    hball (Metric.mem_ball.2 (by simpa [dist_eq_norm] using hy.trans_le (min_le_left _ _)))
  have hlt : c * ‖y - b‖ ≤ ε := calc
    c * ‖y - b‖ ≤ (c + 1) * ‖y - b‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ (c + 1) * (ε / (c + 1)) :=
      mul_le_mul_of_nonneg_left (hy.trans_le (min_le_right _ _)).le (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)
  have h2 : c * ‖y - b‖ ^ 2 ≤ ε * ‖y - b‖ := by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hlt (norm_nonneg _)
  linarith

/-! ### Finite Pointwise Maximum Rule -/

section MaxRule

/-- Finite pointwise maximum of locally Lipschitz real functions is locally Lipschitz. -/
theorem isLocallyLipschitzAt_sup' {H ι : Type*} [SeminormedAddCommGroup H]
    (s : Finset ι) (hs : s.Nonempty)
    {φ : ι → H → ℝ} {xBar : H} (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) xBar) :
    IsLocallyLipschitzAt (fun z ↦ s.sup' hs fun l ↦ φ l z) xBar := by
  classical
  have hhex : ∀ l ∈ s, ∃ K : ℝ, 0 ≤ K ∧ ∃ U ∈ 𝓝 xBar, ∀ y ∈ U, ∀ z ∈ U,
      |φ l y - φ l z| ≤ K * ‖y - z‖ := fun l hl ↦ hφ l hl
  choose K hK_nn U hU hlip using fun l : s ↦ hhex l.val l.property
  let K₀ : ℝ := Finset.univ.sup' ⟨⟨hs.choose, hs.choose_spec⟩, Finset.mem_univ _⟩
    (fun l : s ↦ K l)
  have hK₀ : 0 ≤ K₀ := (hK_nn ⟨hs.choose, hs.choose_spec⟩).trans
    (Finset.le_sup' (fun l : s ↦ K l) (Finset.mem_univ _))
  let U₀ : Set H := ⋂ l : s, U l
  have hU₀ : U₀ ∈ 𝓝 xBar := Filter.iInter_mem.2 fun l ↦ hU l
  refine ⟨K₀, hK₀, U₀, hU₀, fun y hy z hz ↦ ?_⟩
  have hside : ∀ a b : H, a ∈ U₀ → b ∈ U₀ →
      (s.sup' hs fun l ↦ φ l a) - (s.sup' hs fun l ↦ φ l b) ≤ K₀ * ‖a - b‖ := by
    intro a b ha hb
    have hsup : s.sup' hs (fun l ↦ φ l a) ≤ (s.sup' hs fun l ↦ φ l b) + K₀ * ‖a - b‖ := by
      refine Finset.sup'_le hs _ fun l hl ↦ ?_
      have h1 := hlip ⟨l, hl⟩ a (Set.mem_iInter.1 ha ⟨l, hl⟩) b (Set.mem_iInter.1 hb ⟨l, hl⟩)
      have hKl : K ⟨l, hl⟩ ≤ K₀ := Finset.le_sup' (fun j : s ↦ K j) (Finset.mem_univ _)
      have hsub := (abs_le.1 h1).2.trans (mul_le_mul_of_nonneg_right hKl (norm_nonneg (a - b)))
      have hle_b := Finset.le_sup' (fun j ↦ φ j b) hl
      linarith
    linarith
  rw [abs_le]
  exact ⟨by have h := hside z y hz hy; rw [norm_sub_rev] at h; linarith, hside y z hy hz⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Finite pointwise maximum rule** (Mordukhovich Thm. 3.46, primal Hilbert form):
`innerLimitingSubdiff (max_l φ l) xBar ⊆ ⋃ w ∈ Λ(xBar), innerLimitingSubdiff (∑ l, w l * φ l) xBar`.
-/
theorem innerLimitingSubdiff_sup'_subset {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : ι → H → ℝ} {xBar : H} (hφ : ∀ l, IsLocallyLipschitzAt (φ l) xBar) :
    innerLimitingSubdiff
        (fun z ↦ ((Finset.univ.sup' Finset.univ_nonempty fun l ↦ φ l z : ℝ) : EReal)) xBar ⊆
      ⋃ w ∈ {w : ι → ℝ | (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧
          ∀ l, w l * (φ l xBar - Finset.univ.sup' Finset.univ_nonempty fun j ↦ φ j xBar) = 0},
        innerLimitingSubdiff (fun z ↦ ((∑ l, w l * φ l z : ℝ) : EReal)) xBar := by
  classical
  let m : EuclideanSpace ℝ ι → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty fun l ↦ y l
  let F : H → EuclideanSpace ℝ ι := fun z ↦ WithLp.toLp 2 fun l ↦ φ l z
  let Φ : H → ℝ := fun z ↦ m (F z)
  have hm_lip : LipschitzWith 1 m := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    have hside : ∀ a b : EuclideanSpace ℝ ι, m a - m b ≤ dist a b := fun a b ↦ by
      have ha : m a ≤ m b + dist a b := Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ by
        have hcomp : |a l - b l| ≤ dist a b := by
          simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (a - b) l
        have hle := Finset.le_sup' (fun j ↦ b j) (Finset.mem_univ l)
        linarith [(abs_le.1 hcomp).2]
      linarith
    exact ⟨by have h := hside y₂ y₁; rw [dist_comm] at h; linarith, hside y₁ y₂⟩
  have hhex : ∀ l : ι, ∃ K : ℝ, 0 ≤ K ∧ ∃ U ∈ 𝓝 xBar, ∀ y ∈ U, ∀ z ∈ U,
      |φ l y - φ l z| ≤ K * ‖y - z‖ := fun l ↦ hφ l
  choose Kl hKl_nn Ul hUl hlipl using hhex
  obtain ⟨R, hR, hR_ball⟩ := Metric.mem_nhds_iff.1 (Filter.iInter_mem.2 hUl)
  let K₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty Kl
  have hK₀ : 0 ≤ K₀ := (hKl_nn (Classical.arbitrary ι)).trans
    (Finset.le_sup' Kl (Finset.mem_univ _))
  let KF : ℝ := (Fintype.card ι : ℝ) * K₀
  have hKF : 0 ≤ KF := by positivity
  have hF_lip : ∀ y ∈ Metric.ball xBar R, ∀ z ∈ Metric.ball xBar R,
      ‖F y - F z‖ ≤ KF * ‖y - z‖ := fun y hy z hz ↦ by
    have hsq : ‖F y - F z‖ ^ 2 ≤ (KF * ‖y - z‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ l : ι, ‖(F y - F z) l‖ ^ 2
          = ∑ l : ι, |φ l y - φ l z| ^ 2 := Finset.sum_congr rfl fun l _ ↦ by
            simp only [F, Real.norm_eq_abs, sq_abs]; rfl
        _ ≤ ∑ _l : ι, (K₀ * ‖y - z‖) ^ 2 := Finset.sum_le_sum fun l _ ↦ by
            have h1 := hlipl l y (Set.mem_iInter.1 (hR_ball hy) l)
              z (Set.mem_iInter.1 (hR_ball hz) l)
            have hle := h1.trans (mul_le_mul_of_nonneg_right
              (Finset.le_sup' Kl (Finset.mem_univ l)) (norm_nonneg _))
            exact sq_le_sq' (by linarith [abs_nonneg (φ l y - φ l z)]) hle
        _ = (Fintype.card ι : ℝ) * (K₀ * ‖y - z‖) ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ (Fintype.card ι : ℝ) ^ 2 * (K₀ * ‖y - z‖) ^ 2 := by
            have hc1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
              exact_mod_cast Fintype.card_pos (α := ι)
            have hc_sq : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right hc_sq (sq_nonneg _)
        _ = (KF * ‖y - z‖) ^ 2 := by dsimp [KF]; ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hF_cont : ContinuousOn F (Metric.ball xBar R) :=
    (LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal KF hKF] using hF_lip y hy z hz :
      LipschitzOnWith KF.toNNReal F (Metric.ball xBar R)).continuousOn
  have hm_fre_char : ∀ (y₀ μ : EuclideanSpace ℝ ι),
      μ ∈ innerFrechetSubdiff (fun y ↦ (m y : EReal)) y₀ →
        (∀ l, 0 ≤ μ l) ∧ (∑ l, μ l = 1) ∧ ∀ l, μ l * (y₀ l - m y₀) = 0 := by
    intro y₀ μ hμ
    rw [mem_innerFrechetSubdiff_iff_exists_pos] at hμ
    have hsingle_norm : ∀ l : ι, ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := fun l ↦
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := ι)).1 l
    have hnn : ∀ l : ι, 0 ≤ μ l := fun l ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := hμ.2.2 ε hε
      let t : ℝ := δ / 2
      have ht : 0 < t := half_pos hδ
      let y : EuclideanSpace ℝ ι := y₀ - t • EuclideanSpace.single l (1 : ℝ)
      have hy_norm : ‖y - y₀‖ = t := by
        rw [show y - y₀ = -(t • EuclideanSpace.single l (1 : ℝ)) by dsimp [y]; abel, norm_neg,
          norm_smul, Real.norm_of_nonneg ht.le, hsingle_norm, mul_one]
      have hm_le : m y ≤ m y₀ := Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
        have hj : y j ≤ y₀ j := by
          by_cases hjl : j = l
          · subst hjl
            simp [y, PiLp.sub_apply, PiLp.smul_apply, ht.le]
          · simp [y, PiLp.sub_apply, PiLp.smul_apply, hjl]
        exact hj.trans (Finset.le_sup' (fun k ↦ y₀ k) (Finset.mem_univ j))
      have hineq := EReal.coe_le_coe_iff.1 (hball y (hy_norm.symm ▸ half_lt_self hδ))
      rw [EReal.toReal_coe] at hineq
      have hinner : ⟪μ, y - y₀⟫_ℝ = -t * μ l := by
        rw [show y - y₀ = (-t) • EuclideanSpace.single l (1 : ℝ) by dsimp [y]; simp [neg_smul],
          real_inner_smul_right, real_inner_comm, EuclideanSpace.inner_single_left]
        simp
      rw [hinner, hy_norm] at hineq
      have hmul : t * (-μ l) ≤ t * ε := by linarith
      linarith [(mul_le_mul_iff_right₀ ht).1 hmul]
    let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
    have hones_pos : 0 < ‖ones‖ := norm_pos_iff.2 fun h ↦ by
      have h0 : ones (Classical.arbitrary ι) = 0 := by rw [h]; rfl
      simp [ones] at h0
    have hsum_one : ∑ l : ι, μ l = 1 := by
      have hm_shift : ∀ t : ℝ, m (y₀ + t • ones) = m y₀ + t := fun t ↦ by
        obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun l ↦ y₀ l)
        refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_) ?_
        · simpa [ones, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply] using
            add_le_add_right (Finset.le_sup' (fun j ↦ y₀ j) (Finset.mem_univ l)) t
        · exact (Finset.le_sup' (fun j ↦ (y₀ + t • ones) j) (Finset.mem_univ l₀)).trans_eq'
            (by dsimp [m]; rw [hl₀]; simp [ones])
      have hinner_ones : ⟪μ, ones⟫_ℝ = ∑ l : ι, μ l := by
        simp [ones, PiLp.inner_apply]
      have hside : ∀ s : ℝ, s = 1 ∨ s = -1 → s * (∑ l : ι, μ l - 1) ≤ 0 := fun s hs ↦
        le_of_forall_pos_le_add fun ε hε ↦ by
          obtain ⟨δ, hδ, hball⟩ := hμ.2.2 (ε / ‖ones‖) (div_pos hε hones_pos)
          let t : ℝ := δ / (2 * ‖ones‖)
          have ht : 0 < t := div_pos hδ (by positivity)
          have hsn : |s| = 1 := by rcases hs with rfl | rfl <;> simp
          have hy_norm : ‖(s * t) • ones‖ = t * ‖ones‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, hsn, one_mul, abs_of_pos ht]
          have hlt : ‖(y₀ + (s * t) • ones) - y₀‖ < δ := by
            rw [add_sub_cancel_left, hy_norm]
            calc t * ‖ones‖ = δ / 2 := by dsimp [t]; field_simp [hones_pos.ne']
              _ < δ := half_lt_self hδ
          have hineq := EReal.coe_le_coe_iff.1 (hball _ hlt)
          rw [EReal.toReal_coe, add_sub_cancel_left, real_inner_smul_right, hinner_ones,
            hy_norm, hm_shift (s * t)] at hineq
          have hcancel : (ε / ‖ones‖) * (t * ‖ones‖) = t * ε := by
            field_simp [hones_pos.ne']
          have hmul : t * (s * (∑ l : ι, μ l - 1)) ≤ t * ε := by linarith
          linarith [(mul_le_mul_iff_right₀ ht).1 hmul]
      linarith [hside 1 (Or.inl rfl), hside (-1) (Or.inr rfl)]
    refine ⟨hnn, hsum_one, fun l ↦ ?_⟩
    by_cases hlt : y₀ l < m y₀
    · have hzero : μ l = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨δ, hδ, hball⟩ := hμ.2.2 ε hε
        let t : ℝ := min (δ / 2) ((m y₀ - y₀ l) / 2)
        have ht : 0 < t := lt_min (half_pos hδ) (half_pos (sub_pos.2 hlt))
        let y : EuclideanSpace ℝ ι := y₀ + t • EuclideanSpace.single l (1 : ℝ)
        have hy_norm : ‖y - y₀‖ = t := by
          rw [show y - y₀ = t • EuclideanSpace.single l (1 : ℝ) by dsimp [y]; abel, norm_smul,
            Real.norm_of_nonneg ht.le, hsingle_norm, mul_one]
        have hm_le : m y ≤ m y₀ := Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
          by_cases hjl : j = l
          · subst hjl
            simp only [y, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
              mul_one, ↓reduceIte]
            linarith [min_le_right (δ / 2) ((m y₀ - y₀ j) / 2)]
          · simp only [y, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
              hjl, ↓reduceIte, mul_zero, add_zero]
            exact Finset.le_sup' (fun k ↦ y₀ k) (Finset.mem_univ j)
        have hineq := EReal.coe_le_coe_iff.1
          (hball y (hy_norm.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hδ)))
        rw [EReal.toReal_coe, hy_norm] at hineq
        have hinner : ⟪μ, y - y₀⟫_ℝ = t * μ l := by
          rw [show y - y₀ = t • EuclideanSpace.single l (1 : ℝ) by dsimp [y]; abel,
            real_inner_smul_right, real_inner_comm, EuclideanSpace.inner_single_left]
          simp
        rw [hinner] at hineq
        have hmul : t * μ l ≤ t * ε := by linarith
        linarith [(mul_le_mul_iff_right₀ ht).1 hmul]) (hnn l)
      simp [hzero]
    · have heq : y₀ l = m y₀ :=
        le_antisymm (Finset.le_sup' (fun j ↦ y₀ j) (Finset.mem_univ l)) (not_lt.1 hlt)
      simp [heq]
  intro g hg
  rw [mem_innerLimitingSubdiff_iff_exists_seq] at hg
  rcases hg with ⟨_, _, u, d, hmem, hu, _, hd⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds xBar (half_pos hR)))
  have hstep (n : ℕ) : ∃ a w : H, ∃ lam b : EuclideanSpace ℝ ι,
      dist a (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      dist b (F (u (n + N))) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      dist w (d (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      w ∈ innerFrechetSubdiff (fun z ↦ (⟪lam, F z⟫_ℝ : EReal)) a ∧
      (∀ l, 0 ≤ lam l) ∧ (∑ l, lam l = 1) ∧ (∀ l, lam l * (b l - m b) = 0) ∧ ‖lam‖ ≤ 2 := by
    let un := u (n + N); let dn := d (n + N)
    have hun_b : un ∈ Metric.ball xBar (R / 2) := hN (n + N) (Nat.le_add_left N n)
    have hcont_iff := mem_innerFrechetSubdiff_iff_exists_contDiff
      (f := fun z ↦ (Φ z : EReal)) (x := un) (d := dn) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    obtain ⟨U, h, hU, hc1, hx_eq, hgrad_h, hle⟩ := hcont_iff.1 (hmem (n + N))
    rw [EReal.toReal_coe] at hx_eq
    have hgrad_cont : Continuous (gradient h) :=
      (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hc1.continuous_fderiv one_ne_zero)
    have hgrad_un : gradient h un = dn := hgrad_h.gradient
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU
      ((hgrad_cont.tendsto un).eventually
        (Metric.ball_mem_nhds (gradient h un) (half_pos (inv_nat_pos n)))))
    let δ : ℝ := min (min (R / 4) (r₀ / 2)) ((1 : ℝ) / (2 * ((n : ℝ) + 1) * (KF + 1)))
    have hδ : 0 < δ := lt_min (lt_min (by positivity) (half_pos hr₀)) (by positivity)
    have hcb_R : Metric.closedBall un δ ⊆ Metric.ball xBar R := fun z hz ↦ Metric.mem_ball.2 <| by
      linarith [dist_triangle z un xBar, Metric.mem_ball.1 hun_b,
        (Metric.mem_closedBall.1 hz).trans ((min_le_left _ _).trans (min_le_left _ _))]
    have hcb_r₀ : Metric.closedBall un δ ⊆ Metric.ball un r₀ := fun z hz ↦
      Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt
        (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₀)))
    let RY : ℝ := KF * δ + 2
    have hRY : 0 < RY := by positivity
    let S : Set (H × EuclideanSpace ℝ ι) := Metric.closedBall un δ ×ˢ Metric.closedBall (F un) RY
    let Ψ : ℕ → H × EuclideanSpace ℝ ι → ℝ := fun k p ↦
      m p.2 - h p.1 + (((k : ℝ) + 1) / 2) * ‖F p.1 - p.2‖ ^ 2 + (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2
    have hΨ_cont (k : ℕ) : ContinuousOn (Ψ k) S := by
      have hm_on : ContinuousOn (fun p : H × EuclideanSpace ℝ ι ↦ m p.2) S :=
        hm_lip.continuous.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
      have hh_on : ContinuousOn
          (fun p : H × EuclideanSpace ℝ ι ↦ -h p.1 + (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2) S :=
        ((hc1.continuous.comp continuous_fst).neg.add
          (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2))).continuousOn
      have hF_on : ContinuousOn
          (fun p : H × EuclideanSpace ℝ ι ↦ (((k : ℝ) + 1) / 2) * ‖F p.1 - p.2‖ ^ 2) S :=
        continuousOn_const.mul
          (((hF_cont.comp (continuousOn_fst (s := S)) fun _ hp ↦ hcb_R hp.1).sub
            continuousOn_snd).norm.pow 2)
      have hsum : Ψ k =
          (fun p : H × EuclideanSpace ℝ ι ↦ m p.2 + (-h p.1 + (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2)) +
          fun p : H × EuclideanSpace ℝ ι ↦ (((k : ℝ) + 1) / 2) * ‖F p.1 - p.2‖ ^ 2 :=
        funext fun p ↦ by dsimp [Ψ]; ring
      exact hsum ▸ (hm_on.add hh_on).add hF_on
    have hun_cb : un ∈ Metric.closedBall un δ := Metric.mem_closedBall_self hδ.le
    choose p hpS hp_min using fun k : ℕ ↦
      ((isCompact_closedBall un δ).prod (isCompact_closedBall (F un) RY)).exists_isMinOn
        ⟨(un, F un), hun_cb, Metric.mem_closedBall_self hRY.le⟩ (hΨ_cont k)
    have hF_cb_Y : ∀ z ∈ Metric.closedBall un δ, F z ∈ Metric.closedBall (F un) (KF * δ) :=
      fun z hz ↦ Metric.mem_closedBall.2 <| by
        rw [dist_eq_norm]
        refine (hF_lip z (hcb_R hz) un (hcb_R hun_cb)).trans
          (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hz) hKF)
    have hdiff_bd (k : ℕ) : (1 / 2 : ℝ) * ‖(p k).1 - un‖ ^ 2 +
        (((k : ℝ) + 1) / 2) * ‖F (p k).1 - (p k).2‖ ^ 2 ≤ ‖F (p k).1 - (p k).2‖ := by
      have h0 := isMinOn_iff.1 (hp_min k) (un, F un) ⟨hun_cb, Metric.mem_closedBall_self hRY.le⟩
      have hΨ0 : Ψ k (un, F un) = 0 := by simp [Ψ, Φ, hx_eq]
      rw [hΨ0] at h0
      have h1 := EReal.coe_le_coe_iff.1 (hle _ (hr₀U (hcb_r₀ (hpS k).1)).1)
      have hm_d := hm_lip.dist_le_mul (F (p k).1) (p k).2
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at hm_d
      dsimp [Ψ, Φ] at h0 h1; linarith [(abs_le.1 hm_d).2]
    have hab_le (k : ℕ) : ‖F (p k).1 - (p k).2‖ ≤ 2 * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      rcases eq_or_ne (F (p k).1 - (p k).2) 0 with h0 | hne
      · rw [h0, norm_zero]; positivity
      · have : 0 < ‖F (p k).1 - (p k).2‖ := norm_pos_iff.2 hne
        rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        nlinarith [sq_nonneg ‖(p k).1 - un‖, hdiff_bd k]
    have hau_sq (k : ℕ) : ‖(p k).1 - un‖ ^ 2 ≤ 4 * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      have hnonneg : 0 ≤ (((k : ℝ) + 1) / 2) * ‖F (p k).1 - (p k).2‖ ^ 2 := by positivity
      linarith [(le_add_of_nonneg_right hnonneg).trans (hdiff_bd k), hab_le k]
    have hlim_a : Tendsto (fun k : ℕ ↦ ‖(p k).1 - un‖) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using (squeeze_zero (fun _ ↦ sq_nonneg _) hau_sq
        (by simpa [mul_zero] using tendsto_inv_nat.const_mul 4)).sqrt
    have hlim_Fb : Tendsto (fun k : ℕ ↦ ‖F (p k).1 - (p k).2‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) hab_le
        (by simpa [mul_zero] using tendsto_inv_nat.const_mul 2)
    let εt : ℝ := min (δ / 2) ((1 : ℝ) / (2 * ((n : ℝ) + 1)))
    have hεt : 0 < εt := lt_min (half_pos hδ) (by positivity)
    obtain ⟨k, hk_a, hk_Fb⟩ := ((hlim_a.eventually (Iio_mem_nhds (half_pos hεt))).and
      (hlim_Fb.eventually (Iio_mem_nhds
        (lt_min one_pos (div_pos one_pos (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))))))).exists
    let a := (p k).1; let b := (p k).2
    have ha_lt : ‖a - un‖ < εt := hk_a.trans (half_lt_self hεt)
    have ha_ball : a ∈ Metric.ball un δ := Metric.mem_ball.2 <| by
      rw [dist_eq_norm]; exact ha_lt.trans_le ((min_le_left _ _).trans (half_le_self hδ.le))
    have hb_ball : b ∈ Metric.ball (F un) RY := Metric.mem_ball.2 <| by
      have h1 := Metric.mem_closedBall.1 (hF_cb_Y a (hpS k).1)
      have h2 : dist b (F a) < 1 := by
        rw [dist_eq_norm, norm_sub_rev]; exact hk_Fb.trans_le (min_le_left _ _)
      linarith [dist_triangle b (F a) (F un)]
    let lam : EuclideanSpace ℝ ι := ((k : ℝ) + 1) • (F a - b)
    let w : H := gradient h a - (a - un)
    have hεt_le : εt ≤ (1 : ℝ) / ((n : ℝ) + 1) :=
      (min_le_right _ _).trans (by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ (by positivity) hn]; linarith)
    refine ⟨a, w, lam, b, by rw [dist_eq_norm]; exact ha_lt.trans_le hεt_le, ?_, ?_, ?_, ?_⟩
    · have h1 := Metric.mem_closedBall.1 (hF_cb_Y a (hpS k).1)
      have hFa_lt : dist (F a) (F un) < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by
        have hδ_le : δ ≤ (1 : ℝ) / (2 * ((n : ℝ) + 1) * (KF + 1)) := min_le_right _ _
        have hKF_lt : KF < KF + 1 := lt_add_one KF
        have hden1 : (KF + 1) ≠ 0 := by positivity
        have hden2 : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
        calc dist (F a) (F un) ≤ KF * δ := h1
          _ ≤ KF * ((1 : ℝ) / (2 * ((n : ℝ) + 1) * (KF + 1))) :=
              mul_le_mul_of_nonneg_left hδ_le hKF
          _ = (KF / (KF + 1)) * ((1 : ℝ) / (2 * ((n : ℝ) + 1))) := by field_simp
          _ < 1 * ((1 : ℝ) / (2 * ((n : ℝ) + 1))) :=
              mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 hKF_lt) (by positivity)
          _ = (1 : ℝ) / (2 * ((n : ℝ) + 1)) := one_mul _
      have h2 : dist b (F a) < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by
        rw [dist_eq_norm, norm_sub_rev]; exact hk_Fb.trans_le (min_le_right _ _)
      linarith [dist_triangle b (F a) (F un),
        show (1 : ℝ) / (2 * ((n : ℝ) + 1)) + (1 : ℝ) / (2 * ((n : ℝ) + 1)) =
          (1 : ℝ) / ((n : ℝ) + 1) by field_simp; ring]
    · have hgd : dist (gradient h a) (gradient h un) < (1 : ℝ) / ((n : ℝ) + 1) / 2 :=
        Metric.mem_ball.1 (hr₀U (hcb_r₀ (Metric.ball_subset_closedBall ha_ball))).2
      rw [hgrad_un, dist_eq_norm] at hgd
      rw [dist_eq_norm, show w - dn = (gradient h a - dn) - (a - un) by dsimp [w]; abel]
      linarith [norm_sub_le (gradient h a - dn) (a - un), add_halves ((1 : ℝ) / ((n : ℝ) + 1)),
        (min_le_right (δ / 2) ((1 : ℝ) / (2 * ((n : ℝ) + 1)))).trans_eq
          (by rw [mul_comm 2, ← div_div])]
    · have hlin_quad : ∀ z ∈ Metric.ball un δ,
          ⟪lam, F a⟫_ℝ + (h z - h a) - (1 / 2 : ℝ) * (‖z - un‖ ^ 2 - ‖a - un‖ ^ 2) -
            (((k : ℝ) + 1) / 2) * KF ^ 2 * ‖z - a‖ ^ 2 ≤ ⟪lam, F z⟫_ℝ := fun z hz ↦ by
        have hmin_z := isMinOn_iff.1 (hp_min k) (z, b) ⟨Metric.ball_subset_closedBall hz, (hpS k).2⟩
        have hsq : ‖F z - b‖ ^ 2 - ‖F a - b‖ ^ 2 =
            ‖F z - F a‖ ^ 2 + 2 * ⟪F a - b, F z - F a⟫_ℝ := by
          have h1 := norm_add_sq_real (F z - F a) (F a - b)
          rw [show (F z - F a) + (F a - b) = F z - b by abel] at h1
          linarith [real_inner_comm (F z - F a) (F a - b)]
        have hFz_le : ‖F z - F a‖ ^ 2 ≤ KF ^ 2 * ‖z - a‖ ^ 2 := by
          have hlip := hF_lip z (hcb_R (Metric.ball_subset_closedBall hz)) a (hcb_R (hpS k).1)
          exact (sq_le_sq' (by linarith [norm_nonneg (F z - F a)]) hlip).trans_eq (mul_pow _ _ 2)
        have hinner_sub : ⟪lam, F z⟫_ℝ - ⟪lam, F a⟫_ℝ =
            ((k : ℝ) + 1) * ⟪F a - b, F z - F a⟫_ℝ := by
          rw [← inner_sub_right, real_inner_smul_left]
        change m b - h a + (((k : ℝ) + 1) / 2) * ‖F a - b‖ ^ 2 + (1 / 2 : ℝ) * ‖a - un‖ ^ 2 ≤
          m b - h z + (((k : ℝ) + 1) / 2) * ‖F z - b‖ ^ 2 + (1 / 2 : ℝ) * ‖z - un‖ ^ 2 at hmin_z
        have hmin_z' : h z - h a ≤ (((k : ℝ) + 1) / 2) * (‖F z - b‖ ^ 2 - ‖F a - b‖ ^ 2) +
            (1 / 2 : ℝ) * (‖z - un‖ ^ 2 - ‖a - un‖ ^ 2) := by linarith
        have hstep_sq : (((k : ℝ) + 1) / 2) * (‖F z - b‖ ^ 2 - ‖F a - b‖ ^ 2) =
            (((k : ℝ) + 1) / 2) * ‖F z - F a‖ ^ 2 + (⟪lam, F z⟫_ℝ - ⟪lam, F a⟫_ℝ) := by
          rw [hsq, hinner_sub]; ring
        have hpen : (((k : ℝ) + 1) / 2) * ‖F z - F a‖ ^ 2 ≤
            (((k : ℝ) + 1) / 2) * KF ^ 2 * ‖z - a‖ ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 by positivity, hFz_le]
        linarith
      let q : H → ℝ := fun z ↦
        h z - (1 / 2 : ℝ) * ‖z - un‖ ^ 2 - (((k : ℝ) + 1) / 2) * KF ^ 2 * ‖z - a‖ ^ 2
      have hdh := (hasGradientAt_iff_hasFDerivAt.1
        (hc1.differentiable one_ne_zero a).hasGradientAt).congr_fderiv (by rw [toDual_eq_innerSL])
      have hdq₁ : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖z - un‖ ^ 2) (innerSL ℝ (a - un)) a :=
        (((hasStrictFDerivAt_norm_sq (a - un)).hasFDerivAt.comp a
          ((hasFDerivAt_id a).sub_const un)).const_mul (1 / 2)).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp)
      have hdq₂ : HasFDerivAt (fun z ↦ (((k : ℝ) + 1) / 2) * KF ^ 2 * ‖z - a‖ ^ 2) (0 : H →L[ℝ] ℝ)
          a := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
        intro c hc
        have htend : Tendsto (fun y : H ↦ (((k : ℝ) + 1) / 2) * KF ^ 2 * ‖y‖) (𝓝 0) (𝓝 0) := by
          simpa using ((continuous_norm (E := H)).continuousAt (x := 0)).tendsto.const_mul
            ((((k : ℝ) + 1) / 2) * KF ^ 2)
        filter_upwards [htend.eventually (Iio_mem_nhds hc)] with y hy
        simp only [add_sub_cancel_left, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
          sub_zero, zero_apply, norm_mul, Real.norm_of_nonneg
            (by positivity : 0 ≤ (((k : ℝ) + 1) / 2) * KF ^ 2), norm_pow, norm_norm]
        calc (((k : ℝ) + 1) / 2) * KF ^ 2 * ‖y‖ ^ 2
            = ((((k : ℝ) + 1) / 2) * KF ^ 2 * ‖y‖) * ‖y‖ := by ring
          _ ≤ c * ‖y‖ := mul_le_mul_of_nonneg_right hy.le (norm_nonneg y)
      have hdq : HasFDerivAt q (innerSL ℝ w) a :=
        ((hdh.sub hdq₁).sub hdq₂).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [w])
      rw [mem_innerFrechetSubdiff_iff_exists_pos]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1
        (Filter.inter_mem (Metric.isOpen_ball.mem_nhds ha_ball) (hdq.isLittleO.bound hε))
      refine ⟨r₁, hr₁, fun z hz ↦ ?_⟩
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
      obtain ⟨hz_B, hz_err⟩ := hball₁ (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
      have hz_err' : ‖q z - q a - (innerSL ℝ w) (z - a)‖ ≤ ε * ‖z - a‖ := hz_err
      rw [Real.norm_eq_abs, innerSL_apply_apply] at hz_err'
      have h1 := hlin_quad z hz_B
      dsimp [q] at hz_err'
      have h2 := (abs_le.1 hz_err').1
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h2
      linarith
    · have hb_fre : lam ∈ innerFrechetSubdiff (fun y ↦ (m y : EReal)) b := by
        refine innerFrechetSubdiff_of_quad_support (c := ((k : ℝ) + 1) / 2) (by positivity) ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hb_ball] with y hy
        have hmin_y := isMinOn_iff.1 (hp_min k) (a, y) ⟨(hpS k).1, Metric.ball_subset_closedBall hy⟩
        dsimp [Ψ, a, b] at hmin_y
        have h1 := norm_sub_sq_real (F a - b) (y - b)
        rw [show (F a - b) - (y - b) = F a - y by abel] at h1
        have hsq : ‖F a - b‖ ^ 2 - ‖F a - y‖ ^ 2 = 2 * ⟪F a - b, y - b⟫_ℝ - ‖y - b‖ ^ 2 := by
          linarith
        have h2 : (((k : ℝ) + 1) / 2) * (‖F a - b‖ ^ 2 - ‖F a - y‖ ^ 2) =
            ⟪lam, y - b⟫_ℝ - (((k : ℝ) + 1) / 2) * ‖y - b‖ ^ 2 := by
          rw [hsq, real_inner_smul_left]; ring
        linarith
      rcases hm_fre_char b lam hb_fre with ⟨hnn, hsum1, hcomp⟩
      refine ⟨hnn, hsum1, hcomp, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (hab_le k) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      rwa [show ((k : ℝ) + 1) * (2 * ((1 : ℝ) / ((k : ℝ) + 1))) = 2 by
        field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]] at h1
  choose an wn lamn bn ha_u hb_F hw_d hw_fre hlam_nn hlam_sum hlam_comp hlam_bd using hstep
  have ha_lim := tendsto_of_dist_lt_one_div ha_u (hu.comp (tendsto_add_atTop_nat N))
  have hFu_lim : Tendsto (fun n ↦ F (u (n + N))) atTop (𝓝 (F xBar)) :=
    (hF_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).tendsto.comp
      (hu.comp (tendsto_add_atTop_nat N))
  have hb_lim := tendsto_of_dist_lt_one_div hb_F hFu_lim
  have hw_lim := tendsto_of_dist_lt_one_div hw_d (hd.comp (tendsto_add_atTop_nat N))
  obtain ⟨lam, _, ψ, hψ, hlam_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) 2).tendsto_subseq
      fun n ↦ by simpa [dist_zero_right] using hlam_bd n
  have hlam_coord : ∀ l : ι, Tendsto (fun j ↦ lamn (ψ j) l) atTop (𝓝 (lam l)) := fun l ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) l).tendsto lam).comp hlam_lim
  have hlam_mem_nn : ∀ l, 0 ≤ lam l := fun l ↦
    ge_of_tendsto' (hlam_coord l) fun j ↦ hlam_nn (ψ j) l
  have hlam_mem_sum : ∑ l : ι, lam l = 1 := tendsto_nhds_unique
    (tendsto_finset_sum_nhds Finset.univ fun l _ ↦ hlam_coord l)
    (tendsto_const_nhds.congr fun j ↦ (hlam_sum (ψ j)).symm)
  have hlam_mem_comp : ∀ l, lam l * (φ l xBar - Φ xBar) = 0 := fun l ↦ by
    have hm_lim : Tendsto (fun j ↦ m (bn (ψ j))) atTop (𝓝 (m (F xBar))) :=
      hm_lip.continuous.continuousAt.tendsto.comp (hb_lim.comp hψ.tendsto_atTop)
    have hb_coord : Tendsto (fun j ↦ bn (ψ j) l) atTop (𝓝 (F xBar l)) :=
      ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) l).tendsto (F xBar)).comp
        (hb_lim.comp hψ.tendsto_atTop)
    have hprod := (hlam_coord l).mul (hb_coord.sub hm_lim)
    simpa [F, Φ] using tendsto_nhds_unique hprod
      (tendsto_const_nhds.congr fun j ↦ (hlam_comp (ψ j) l).symm)
  have hlam_mem : (fun l ↦ lam l) ∈ {w : ι → ℝ | (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧
      ∀ l, w l * (φ l xBar - Finset.univ.sup' Finset.univ_nonempty fun j ↦ φ j xBar) = 0} :=
    ⟨hlam_mem_nn, hlam_mem_sum, hlam_mem_comp⟩
  refine Set.mem_iUnion₂.2 ⟨lam, hlam_mem, ?_⟩
  have ha_ev : ∀ᶠ j in atTop, an (ψ j) ∈ Metric.ball xBar (R / 2) :=
    (ha_lim.comp hψ.tendsto_atTop).eventually (Metric.ball_mem_nhds xBar (half_pos hR))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ha_ev
  have hstep2 (j : ℕ) : ∃ z v : H, dist z (an (ψ (j + J))) < (1 : ℝ) / ((j : ℝ) + 1) ∧
      v ∈ innerFrechetSubdiff (fun z ↦ (⟪lam, F z⟫_ℝ : EReal)) z ∧
      dist v (wn (ψ (j + J))) ≤
        2 * (KF * ‖lamn (ψ (j + J)) - lam‖ + (1 : ℝ) / (2 * ((j : ℝ) + 1))) := by
    let idx := ψ (j + J); let aj := an idx; let wj := wn idx; let lj := lamn idx
    have haj_b : aj ∈ Metric.ball xBar (R / 2) := hJ (j + J) (Nat.le_add_left J j)
    obtain ⟨δj, hδj, hj_ball⟩ :=
      (mem_innerFrechetSubdiff_iff_exists_pos.1 (hw_fre idx)).2.2
        (1 / (2 * ((j : ℝ) + 1))) (by positivity)
    let r₀ : ℝ := min (R / 4) (min (δj / 2) ((1 : ℝ) / ((j : ℝ) + 1)))
    have hr₀ : 0 < r₀ := lt_min (by positivity) (lt_min (half_pos hδj) (inv_nat_pos j))
    have hcb_R : Metric.closedBall aj r₀ ⊆ Metric.ball xBar R := fun z hz ↦ Metric.mem_ball.2 <| by
      linarith [dist_triangle z aj xBar, Metric.mem_ball.1 haj_b,
        (Metric.mem_closedBall.1 hz).trans (min_le_left _ _)]
    have hcont_lin : ContinuousOn (fun z ↦ ⟪lam, F z⟫_ℝ) (Metric.closedBall aj r₀) :=
      continuousOn_const.inner (hF_cont.mono hcb_R)
    have hineq : ∀ z ∈ Metric.closedBall aj r₀,
        ⟪lam, F aj⟫_ℝ + ⟪wj, z - aj⟫_ℝ -
          (KF * ‖lj - lam‖ + (1 : ℝ) / (2 * ((j : ℝ) + 1))) * ‖z - aj‖ ≤ ⟪lam, F z⟫_ℝ :=
      fun z hz ↦ by
        have hza : ‖z - aj‖ < δj := by
          rw [← dist_eq_norm]
          exact (Metric.mem_closedBall.1 hz).trans_lt
            (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδj))
        have hfre := EReal.coe_le_coe_iff.1 (hj_ball z hza)
        rw [EReal.toReal_coe] at hfre
        have hFz : ‖F z - F aj‖ ≤ KF * ‖z - aj‖ :=
          hF_lip z (hcb_R hz) aj (hcb_R (Metric.mem_closedBall_self hr₀.le))
        have herr : ⟪lj - lam, F z - F aj⟫_ℝ ≤ (KF * ‖lj - lam‖) * ‖z - aj‖ :=
          (real_inner_le_norm (lj - lam) (F z - F aj)).trans <|
            (mul_le_mul_of_nonneg_left hFz (norm_nonneg _)).trans_eq (by ring)
        have hsplit : ⟪lj, F z⟫_ℝ - ⟪lj, F aj⟫_ℝ =
            (⟪lam, F z⟫_ℝ - ⟪lam, F aj⟫_ℝ) + ⟪lj - lam, F z - F aj⟫_ℝ := by
          rw [← inner_sub_right, ← inner_sub_right, ← inner_add_left, add_sub_cancel]
        linarith
    obtain ⟨z₀, v₀, hz₀_lt, hv₀_mem, hv₀_bd⟩ :=
      exists_innerFrechetSubdiff_of_analyticEpsSubdiff_real hr₀ (by positivity)
        (by positivity : (0 : ℝ) < (1 : ℝ) / (2 * ((j : ℝ) + 1))) hcont_lin hineq
    exact ⟨z₀, v₀,
      by rw [dist_eq_norm]; exact hz₀_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      hv₀_mem, by simpa [dist_eq_norm] using hv₀_bd⟩
  choose z_seq v_seq hz_dist hv_fre hv_dist using hstep2
  have hz_lim := tendsto_of_dist_lt_one_div hz_dist
    ((ha_lim.comp hψ.tendsto_atTop).comp (tendsto_add_atTop_nat J))
  have hv_lim : Tendsto v_seq atTop (𝓝 g) := by
    have hdiff_lim : Tendsto (fun j ↦ dist (v_seq j) (wn (ψ (j + J)))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) hv_dist ?_
      have hlam_diff : Tendsto (fun j ↦ KF * ‖lamn (ψ (j + J)) - lam‖) atTop (𝓝 0) := by
        have hsub : Tendsto (fun j ↦ lamn (ψ (j + J)) - lam) atTop (𝓝 0) := by
          simpa [sub_self] using ((hlam_lim.comp (tendsto_add_atTop_nat J)).sub_const lam)
        simpa using hsub.norm.const_mul KF
      have hhalf : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (2 * ((j : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_assoc] using tendsto_inv_nat.const_mul (1 / 2 : ℝ)
      simpa using (hlam_diff.add hhalf).const_mul 2
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun j ↦ dist_triangle (v_seq j) (wn (ψ (j + J))) g) ?_
    simpa using hdiff_lim.add
      (((tendsto_iff_dist_tendsto_zero.1 hw_lim).comp hψ.tendsto_atTop).comp
        (tendsto_add_atTop_nat J))
  have hinner_eq : (fun z ↦ (⟪lam, F z⟫_ℝ : EReal)) =
      fun z ↦ ((∑ l : ι, lam l * φ l z : ℝ) : EReal) := funext fun z ↦ by
    congr 1; simp [PiLp.inner_apply, F, mul_comm]
  have hval_lim : Tendsto (fun j ↦ ((∑ l : ι, lam l * φ l (z_seq j) : ℝ) : EReal).toReal)
      atTop (𝓝 ((∑ l : ι, lam l * φ l xBar : ℝ) : EReal).toReal) := by
    simp only [EReal.toReal_coe]
    exact tendsto_finset_sum_nhds Finset.univ fun l _ ↦
      (continuousAt_const.mul (hφ l).continuousAt).tendsto.comp hz_lim
  exact mem_innerLimitingSubdiff_iff_exists_seq.2
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, z_seq, v_seq,
      fun j ↦ hinner_eq ▸ hv_fre j, hz_lim, hval_lim, hv_lim⟩

/-- **Dual finite pointwise maximum rule** (Mordukhovich Thm. 3.46). -/
theorem limitingSubdiff_sup'_subset {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : ι → H → ℝ} {xBar : H} (hφ : ∀ l, IsLocallyLipschitzAt (φ l) xBar) :
    limitingSubdiff
        (fun z ↦ ((Finset.univ.sup' Finset.univ_nonempty fun l ↦ φ l z : ℝ) : EReal)) xBar ⊆
      ⋃ w ∈ {w : ι → ℝ | (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧
          ∀ l, w l * (φ l xBar - Finset.univ.sup' Finset.univ_nonempty fun j ↦ φ j xBar) = 0},
        limitingSubdiff (fun z ↦ ((∑ l, w l * φ l z : ℝ) : EReal)) xBar := fun ξ hξ ↦ by
  let v := (InnerProductSpace.toDual ℝ H).symm ξ
  have hv : v ∈ innerLimitingSubdiff
      (fun z ↦ ((Finset.univ.sup' Finset.univ_nonempty fun l ↦ φ l z : ℝ) : EReal)) xBar := by
    simpa [v, mem_innerLimitingSubdiff_iff, innerSL_toDual_symm] using hξ
  obtain ⟨w, hw, hvS⟩ := Set.mem_iUnion₂.1 (innerLimitingSubdiff_sup'_subset hφ hv)
  exact Set.mem_iUnion₂.2 ⟨w, hw, by simpa [v, innerSL_toDual_symm] using hvS⟩

private lemma coe_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) :
    ((s.sup' hs g : ℝ) : EReal) = s.sup' hs fun l ↦ (g l : EReal) := by
  refine le_antisymm ?_
    (Finset.sup'_le hs _ fun l hl ↦ EReal.coe_le_coe_iff.2 (Finset.le_sup' g hl))
  obtain ⟨l, hl, hle⟩ := Finset.exists_mem_eq_sup' hs g
  exact hle ▸ (EReal.coe_le_coe_iff.2 le_rfl).trans (Finset.le_sup' (fun j ↦ (g j : EReal)) hl)

/-- **Extended-real finite pointwise maximum rule** (Mordukhovich Thm. 3.46): when each
`f l : H → EReal` agrees on a neighborhood of `xBar` with a locally Lipschitz real function,
`innerLimitingSubdiff (max_l f l) xBar ⊆ ⋃ w ∈ Λ(xBar), innerLimitingSubdiff (∑ l, w l • f l) xBar`.
-/
theorem innerLimitingSubdiff_sup'_ereal_subset {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → H → EReal} {xBar : H}
    (hf : ∀ l, ∃ g : H → ℝ, IsLocallyLipschitzAt g xBar ∧ ∀ᶠ z in 𝓝 xBar, f l z = (g z : EReal)) :
    innerLimitingSubdiff (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun l ↦ f l z) xBar ⊆
      ⋃ w ∈ {w : ι → ℝ | (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧
          ∀ l, w l * ((f l xBar).toReal -
            (Finset.univ.sup' Finset.univ_nonempty fun j ↦ f j xBar).toReal) = 0},
        innerLimitingSubdiff (fun z ↦ ∑ l, (w l : EReal) * f l z) xBar := by
  classical
  choose g hg_lip hg_eq using hf
  have hall : ∀ᶠ z in 𝓝 xBar, ∀ l, f l z = (g l z : EReal) := Filter.eventually_all.2 hg_eq
  have hsup_eq : (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun l ↦ f l z) =ᶠ[𝓝 xBar]
      fun z ↦ ((Finset.univ.sup' Finset.univ_nonempty fun l ↦ g l z : ℝ) : EReal) :=
    hall.mono fun z hz ↦ by
      simp_rw [hz]
      exact (coe_finset_sup' Finset.univ Finset.univ_nonempty fun l ↦ g l z).symm
  have hx_val : ∀ l, (f l xBar).toReal = g l xBar := fun l ↦ by
    rw [EventuallyEq.eq_of_nhds (hg_eq l), EReal.toReal_coe]
  have hsup_val : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ f j xBar).toReal =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ g j xBar := by
    rw [hsup_eq.eq_of_nhds, EReal.toReal_coe]
  intro v hv
  rw [innerLimitingSubdiff_congr_nhds hsup_eq] at hv
  obtain ⟨w, hw, hvS⟩ := Set.mem_iUnion₂.1 (innerLimitingSubdiff_sup'_subset hg_lip hv)
  refine Set.mem_iUnion₂.2 ⟨w, by simpa only [hx_val, hsup_val] using hw, ?_⟩
  have hsum_eq : (fun z ↦ ∑ l, (w l : EReal) * f l z) =ᶠ[𝓝 xBar]
      fun z ↦ ((∑ l, w l * g l z : ℝ) : EReal) :=
    hall.mono fun z hz ↦ by
      dsimp only
      rw [ereal_coe_finset_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hz l, EReal.coe_mul]
  rwa [innerLimitingSubdiff_congr_nhds hsum_eq]

end MaxRule

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma isLocallyLipschitzAt_linear_real (c : ℝ) (x : ℝ) :
    IsLocallyLipschitzAt (fun t : ℝ ↦ c * t) x :=
  ⟨|c|, abs_nonneg c, Set.univ, univ_mem, fun y _ z _ ↦ by
    rw [← mul_sub, abs_mul]; rfl⟩

/-- `[Nontrivial]` positive witness for the indicator sum rule on `ℝ` at `0`:
`0 ∈ innerLimitingSubdiff id 0 + innerLimitingNormalCone (Set.Ici 0) 0`. -/
theorem exists_nontrivial_limiting_sum_rule :
    (0 : ℝ) ∈ innerLimitingSubdiff (fun t : ℝ ↦ (t : EReal)) 0 +
      innerLimitingNormalCone (Set.Ici (0 : ℝ)) 0 :=
  zero_mem_innerLimitingSubdiff_add_innerLimitingNormalCone_of_isLocalMinOn
    (Set.mem_Ici.2 le_rfl) ⟨1, zero_lt_one, isClosed_Ici.inter Metric.isClosed_closedBall⟩
    (by simpa using isLocallyLipschitzAt_linear_real 1 0)
    (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ hy ↦ Set.mem_Ici.1 hy))

/-- `[Nontrivial]` positive witness for the pointwise maximum rule on `ℝ` at `0`: for
`φ₀(t) = t` and `φ₁(t) = -t`, `-1 ∈ innerLimitingSubdiff (fun t ↦ (max t (-t) : EReal)) 0` is
realized by `(0, 1) ∈ Λ(0)`. -/
theorem exists_nontrivial_limiting_max_rule :
    ∃ (φ : Fin 2 → ℝ → ℝ), (∀ l, IsLocallyLipschitzAt (φ l) 0) ∧
      (-1 : ℝ) ∈ innerLimitingSubdiff
        (fun z ↦ ((Finset.univ.sup' Finset.univ_nonempty fun l ↦ φ l z : ℝ) : EReal)) 0 ∧
      ∃ w ∈ {w : Fin 2 → ℝ | (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧
          ∀ l, w l * (φ l 0 - Finset.univ.sup' Finset.univ_nonempty fun j ↦ φ j 0) = 0},
        (-1 : ℝ) ∈ innerLimitingSubdiff (fun z ↦ ((∑ l, w l * φ l z : ℝ) : EReal)) 0 := by
  let φ : Fin 2 → ℝ → ℝ := fun l t ↦ if l = 0 then t else -t
  have hφ : ∀ l : Fin 2, IsLocallyLipschitzAt (φ l) 0 := fun l ↦ by
    fin_cases l
    · simpa [φ] using isLocallyLipschitzAt_linear_real 1 0
    · simpa [φ] using isLocallyLipschitzAt_linear_real (-1) 0
  have hmax_eq : (fun z : ℝ ↦ ((Finset.univ.sup' Finset.univ_nonempty fun l ↦ φ l z : ℝ) : EReal)) =
      fun z : ℝ ↦ (‖z‖ : EReal) := funext fun z ↦ by
    simp only [Real.norm_eq_abs, EReal.coe_eq_coe_iff]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_) ?_
    · fin_cases l
      · exact le_abs_self z
      · exact neg_le_abs z
    · exact abs_le.2 ⟨neg_le.1 (by simp [φ]), by simp [φ]⟩
  have hm1_mem : (-1 : ℝ) ∈ innerLimitingSubdiff
      (fun z ↦ ((Finset.univ.sup' Finset.univ_nonempty fun l ↦ φ l z : ℝ) : EReal)) 0 := by
    rw [hmax_eq]
    have hnorm := innerLimitingSubdiff_norm_sub_self_eq_closedBall (0 : ℝ)
    simp only [sub_zero] at hnorm
    rw [hnorm, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_one]
  refine ⟨φ, hφ, hm1_mem, fun l ↦ if l = 0 then 0 else 1, ?_, ?_⟩
  · refine ⟨fun l ↦ by fin_cases l <;> norm_num, by simp, fun l ↦ by fin_cases l <;> simp [φ]⟩
  · have hsum_eq :
        (fun z : ℝ ↦ ((∑ l : Fin 2, (if l = 0 then (0 : ℝ) else 1) * φ l z : ℝ) : EReal)) =
        fun z : ℝ ↦ ((-id z : ℝ) : EReal) := funext fun z ↦ by
      congr 1; simp [Fin.sum_univ_two, φ]
    rw [hsum_eq, mem_innerLimitingSubdiff_iff,
      limitingSubdiff_coe_eq_singleton_of_contDiffAt (contDiffAt_id.neg), mem_singleton_iff]
    have hd : HasFDerivAt (fun x : ℝ ↦ -id x) (-(ContinuousLinearMap.id ℝ ℝ)) 0 :=
      (hasFDerivAt_id (0 : ℝ)).neg
    rw [hd.fderiv]
    ext; simp

/-- `[Nontrivial]` hypothesis-sharpness witness for the sum rule: without local Lipschitz
continuity, `f₁ = charIndicator {0}` and `f₂(t) = -√|t|` attain a global minimum at `0`, so
`0 ∈ innerLimitingSubdiff (f₁ + f₂) 0`, whereas `innerLimitingSubdiff f₂ 0 = ∅`. -/
theorem exists_nontrivial_not_limiting_sum_rule_of_not_lipschitz :
    let f₁ : ℝ → EReal := charIndicator ({0} : Set ℝ)
    let f₂ : ℝ → ℝ := fun t ↦ -Real.sqrt |t|
    (0 : ℝ) ∈ innerLimitingSubdiff (fun t ↦ f₁ t + (f₂ t : EReal)) 0 ∧
      (0 : ℝ) ∉ innerLimitingSubdiff f₁ 0 + innerLimitingSubdiff (fun t ↦ (f₂ t : EReal)) 0 := by
  dsimp only
  let f₂ : ℝ → ℝ := fun t ↦ -Real.sqrt |t|
  have heq : (fun t : ℝ ↦ charIndicator ({0} : Set ℝ) t + ((f₂ t : ℝ) : EReal)) =
      charIndicator ({0} : Set ℝ) := funext fun t ↦ by
    by_cases ht : t = 0
    · subst ht; simp [f₂]
    · simp [charIndicator_of_notMem (Set.notMem_singleton_iff.2 ht)]
  have hmem0 : (0 : ℝ) ∈ innerLimitingSubdiff
      (fun t : ℝ ↦ charIndicator ({0} : Set ℝ) t + ((f₂ t : ℝ) : EReal)) 0 := by
    rw [heq, mem_innerLimitingSubdiff_iff,
      mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone (Set.mem_singleton (0 : ℝ)),
      limitingNormalCone_singleton_self]
    trivial
  have hempty : innerLimitingSubdiff (fun t ↦ (f₂ t : EReal)) 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv ↦ ?_
    rcases mem_innerLimitingSubdiff_iff_exists_seq.1 hv with ⟨_, _, u, d, hmem, hu, _, hd⟩
    have hno_zero : ∀ n, u n ≠ 0 := fun n hu0 ↦ by
      have hn := mem_innerFrechetSubdiff_iff_exists_pos.1 (hu0 ▸ hmem n)
      obtain ⟨δ, hδ, hball⟩ := hn.2.2 1 zero_lt_one
      let C : ℝ := |d n| + 2
      let y : ℝ := min (δ / 2) (1 / (4 * C ^ 2))
      have hy_pos : 0 < y := lt_min (half_pos hδ) (by positivity)
      have htest := EReal.coe_le_coe_iff.1 (hball y (by
        rw [sub_zero, Real.norm_of_nonneg hy_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)))
      rw [EReal.toReal_coe] at htest
      have hf0 : f₂ 0 = 0 := by simp [f₂]
      have hfy : f₂ y = -Real.sqrt y := by dsimp [f₂]; rw [abs_of_pos hy_pos]
      rw [hf0, hfy, sub_zero, Real.norm_of_nonneg hy_pos.le, real_inner_comm] at htest
      have hinner : ⟪y, d n⟫_ℝ = y * d n := mul_comm _ _
      rw [hinner] at htest
      have hle1 : Real.sqrt y ≤ C * y := by dsimp [C]; nlinarith [neg_abs_le (d n)]
      have hsq : y ≤ C ^ 2 * y ^ 2 := by
        simpa [Real.sq_sqrt hy_pos.le, mul_pow] using pow_le_pow_left₀ (Real.sqrt_nonneg y) hle1 2
      have hmul : C ^ 2 * y ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg C)).trans_eq (by
          have hC : C ≠ 0 := by dsimp [C]; positivity
          field_simp [hC])
      nlinarith
    have hd_abs : ∀ n, ‖d n‖ = 1 / (2 * Real.sqrt |u n|) := fun n ↦ by
      have hsub := mem_innerFrechetSubdiff_iff.1 (hmem n)
      by_cases hpos : 0 < u n
      · have hd_at : HasDerivAt f₂ (-(1 / (2 * Real.sqrt (u n)))) (u n) :=
          ((Real.hasDerivAt_sqrt hpos.ne').fun_neg).congr_of_eventuallyEq
            (eventually_of_mem (isOpen_Ioi.mem_nhds hpos) fun t ht ↦ by
              dsimp [f₂]; rw [abs_of_pos ht])
        rw [hd_at.hasFDerivAt.frechetSubdiff_coe_eq_singleton, mem_singleton_iff] at hsub
        have hval : d n = -(1 / (2 * Real.sqrt (u n))) := by
          simpa using DFunLike.congr_fun hsub (1 : ℝ)
        rw [hval, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), abs_of_pos hpos]
      · have hneg : u n < 0 := lt_of_le_of_ne (not_lt.1 hpos) (hno_zero n)
        have hneg_pos : 0 < -u n := neg_pos.2 hneg
        have hc : HasDerivAt (fun t ↦ -Real.sqrt (-t)) (1 / (2 * Real.sqrt (-u n))) (u n) := by
          have hc0 := ((hasDerivAt_id (u n)).fun_neg.sqrt hneg_pos.ne').fun_neg
          rwa [neg_div, neg_neg] at hc0
        have hd_at : HasDerivAt f₂ (1 / (2 * Real.sqrt (-u n))) (u n) :=
          hc.congr_of_eventuallyEq (eventually_of_mem (isOpen_Iio.mem_nhds hneg) fun t ht ↦ by
            dsimp [f₂]; rw [abs_of_neg ht])
        rw [hd_at.hasFDerivAt.frechetSubdiff_coe_eq_singleton, mem_singleton_iff] at hsub
        have hval : d n = 1 / (2 * Real.sqrt (-u n)) := by
          simpa using DFunLike.congr_fun hsub (1 : ℝ)
        rw [hval, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_neg hneg]
    have hsqrt0 : Tendsto (fun n ↦ 2 * Real.sqrt |u n|) atTop (𝓝 0) := by
      have h1 := ((Real.continuous_sqrt.tendsto 0).comp (by simpa using hu.abs)).const_mul 2
      rwa [Real.sqrt_zero, mul_zero] at h1
    have hprod : Tendsto (fun n ↦ (2 * Real.sqrt |u n|) * ‖d n‖) atTop (𝓝 (0 * ‖v‖)) :=
      hsqrt0.mul hd.norm
    rw [zero_mul] at hprod
    have hconst : ∀ n, (2 * Real.sqrt |u n|) * ‖d n‖ = 1 := fun n ↦ by
      rw [hd_abs n]
      have hpos : 0 < 2 * Real.sqrt |u n| :=
        mul_pos zero_lt_two (Real.sqrt_pos.2 (abs_pos.2 (hno_zero n)))
      exact mul_one_div_cancel hpos.ne'
    linarith [tendsto_nhds_unique hprod (tendsto_const_nhds.congr fun n ↦ (hconst n).symm)]
  have hempty' : innerLimitingSubdiff (fun t : ℝ ↦ -(Real.sqrt |t| : EReal)) 0 = ∅ := by
    simpa [f₂] using hempty
  exact ⟨hmem0, by simp [hempty']⟩

end Witnesses

end VariationalAnalysis
