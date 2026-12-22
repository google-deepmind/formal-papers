/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Finite-Dimensional Limiting Sum Rules and Constrained Fermat Optimality

Extended-real and real finite-dimensional Mordukhovich limiting subdifferential sum rules and
constrained local optimality in real Hilbert spaces, extending `LimitingCoincidence` and
`Coderivative`:

1. **Binary extended-real plus locally Lipschitz sum rule**: `innerLimitingSubdiff` and
   `limitingSubdiff` inclusions for `f₁ + g₂` when `f₁` is locally lower semicontinuous at `xBar`
   (or globally lower semicontinuous avoiding `⊥` near `xBar`) and `g₂` is locally Lipschitz.
2. **Finite extended-real sum rule**: `innerLimitingSubdiff` and `limitingSubdiff` inclusions for
   finite sums `∑ l, f l` with one locally lower semicontinuous summand and all remaining summands
   locally Lipschitz near `xBar`.
3. **Constrained Fermat rule**: `0 ∈ innerLimitingSubdiff g xBar + innerLimitingNormalCone Ω xBar`
   at a local minimum `xBar ∈ Ω` of a locally Lipschitz function `g` on a locally closed set `Ω`.

## Main declarations

- `VariationalAnalysis.innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt`,
  `VariationalAnalysis.innerLimitingSubdiff_add_coe_subset_of_lowerSemicontinuous`,
  `VariationalAnalysis.limitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt`,
  `VariationalAnalysis.innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt`,
  `VariationalAnalysis.innerLimitingSubdiff_sum_ereal_subset`,
  `VariationalAnalysis.limitingSubdiff_sum_ereal_subset`.
- `VariationalAnalysis.zero_mem_innerLimitingSubdiff_add_innerLimitingNormalCone_of_isLocalMinOn`.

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

private lemma image_finset_sum_innerSL {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : Finset ι) (A : ι → Set H) :
    innerSL ℝ '' (∑ l ∈ s, A l) = ∑ l ∈ s, (innerSL ℝ '' A l) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ξ; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Set.image_add, ih]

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

private lemma lsc_add_coe_on {α : Type*} [TopologicalSpace α] {s : Set α}
    {f : α → EReal} {g : α → ℝ} (hf : LowerSemicontinuousOn f s)
    (hf_bot : ∀ x ∈ s, f x ≠ ⊥) (hg : ContinuousOn g s) :
    LowerSemicontinuousOn (fun x ↦ f x + (g x : EReal)) s := fun x hx a ha ↦ by
  change a < f x + (g x : EReal) at ha
  have hfx_bot := hf_bot x hx
  rcases eq_or_ne (f x) ⊤ with htop | hntop
  · cases a using EReal.rec with
    | bot =>
      filter_upwards [self_mem_nhdsWithin] with y hy
      change (⊥ : EReal) < f y + (g y : EReal)
      cases hfy : f y with
      | bot => exact False.elim (hf_bot y hy hfy)
      | top => rw [EReal.top_add_coe]; exact bot_lt_iff_ne_bot.2 top_ne_bot
      | coe r => rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
    | top => rw [htop, EReal.top_add_coe] at ha; exact False.elim (lt_irrefl _ ha)
    | coe a₀ =>
      let M : ℝ := a₀ + 1 - g x
      have hM : (M : EReal) < f x := by rw [htop]; exact EReal.coe_lt_top M
      filter_upwards [hf x hx (M : EReal) hM,
        hg x hx (Ioi_mem_nhds (sub_lt_self (g x) zero_lt_one))] with y hyf hyg
      change (a₀ : EReal) < f y + (g y : EReal)
      cases hfy : f y with
      | bot => rw [hfy] at hyf; exact False.elim ((EReal.bot_lt_coe M).not_ge hyf.le)
      | top => rw [EReal.top_add_coe]; exact EReal.coe_lt_top a₀
      | coe r =>
        have hyf' : M < r := EReal.coe_lt_coe_iff.1 (by rwa [hfy] at hyf)
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        have hg_lt : g x - 1 < g y := hyg
        dsimp [M] at hyf'; linarith
  · have hfx_eq : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hntop hfx_bot).symm
    obtain ⟨b, hab, hb⟩ : ∃ b : ℝ, a < (b : EReal) ∧ b < (f x).toReal + g x := by
      cases a using EReal.rec with
      | bot => exact ⟨(f x).toReal + g x - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => rw [hfx_eq, ← EReal.coe_add] at ha; exact False.elim (not_top_lt ha)
      | coe a₀ =>
        rw [hfx_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
        exact ⟨(a₀ + ((f x).toReal + g x)) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    let τ : ℝ := ((f x).toReal + g x - b) / 2
    have hτ : 0 < τ := by dsimp [τ]; linarith
    have hf_lt : (((f x).toReal - τ : ℝ) : EReal) < f x := by
      conv_rhs => rw [hfx_eq]
      rw [EReal.coe_lt_coe_iff]; linarith
    filter_upwards [hf x hx _ hf_lt,
      hg x hx (Ioi_mem_nhds (sub_lt_self (g x) hτ))] with y hyf hyg
    change a < f y + (g y : EReal)
    cases hfy : f y with
    | bot => rw [hfy] at hyf; exact False.elim ((EReal.bot_lt_coe _).not_ge hyf.le)
    | top => rw [EReal.top_add_coe]; exact hab.trans (EReal.coe_lt_top b)
    | coe r =>
      have hyf' : (f x).toReal - τ < r := EReal.coe_lt_coe_iff.1 (by rwa [hfy] at hyf)
      have hg_lt : g x - τ < g y := hyg
      exact hab.trans (EReal.coe_lt_coe_iff.2 (by dsimp [τ] at *; linarith))

private lemma dual_inner_add_subset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S₁ S₂ S₃ : Set (H →L[ℝ] ℝ)}
    (h : {v : H | innerSL ℝ v ∈ S₁} ⊆ {v : H | innerSL ℝ v ∈ S₂} + {v : H | innerSL ℝ v ∈ S₃}) :
    S₁ ⊆ S₂ + S₃ := fun ξ hξ ↦ by
  let v := (InnerProductSpace.toDual ℝ H).symm ξ
  have hv : v ∈ {w : H | innerSL ℝ w ∈ S₁} := by simpa [v, innerSL_toDual_symm] using hξ
  obtain ⟨v₂, hv₂, v₃, hv₃, hv_eq⟩ := h hv
  refine ⟨innerSL ℝ v₂, hv₂, innerSL ℝ v₃, hv₃, ?_⟩
  change v₂ + v₃ = v at hv_eq
  change innerSL ℝ v₂ + innerSL ℝ v₃ = ξ
  rw [← map_add (innerSL ℝ), hv_eq, innerSL_toDual_symm]

private lemma isLocallyLipschitzAt_finset_sum {H ι : Type*} [SeminormedAddCommGroup H]
    {s : Finset ι} {φ : ι → H → ℝ} {xBar : H} (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) xBar) :
    IsLocallyLipschitzAt (fun z ↦ ∑ i ∈ s, φ i z) xBar := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
  | insert a s ha ih =>
    have h₁ := hφ a (Finset.mem_insert_self a s)
    have h₂ := ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have hsum : (fun z ↦ ∑ i ∈ insert a s, φ i z) = φ a + fun z ↦ ∑ i ∈ s, φ i z :=
      funext fun z ↦ Finset.sum_insert ha
    exact hsum ▸ h₁.add h₂

/-! ### Extended-Real Finite Sum Rule and Constrained Fermat Optimality -/

section SumRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Binary extended-real plus locally Lipschitz sum rule** on a finite-dimensional real Hilbert
space (local lower semicontinuity version). -/
theorem innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
    {f₁ : H → EReal} {g₂ : H → ℝ} {xBar : H}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ xBar) (hg₂ : IsLocallyLipschitzAt g₂ xBar) :
    innerLimitingSubdiff (fun z ↦ f₁ z + (g₂ z : EReal)) xBar ⊆
      innerLimitingSubdiff f₁ xBar + innerLimitingSubdiff (fun z ↦ (g₂ z : EReal)) xBar := by
  obtain ⟨hbot₁, htop₁, ε₀, hε₀, hcl₁⟩ := isLocallyLowerSemicontinuousAt_iff.1 hf₁
  have hlow_lt : (((f₁ xBar).toReal - 1 : ℝ) : EReal) < f₁ xBar := by
    conv_rhs => rw [← EReal.coe_toReal htop₁ hbot₁]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨r_bot, hr_bot, hball_bot⟩ :=
    Metric.mem_nhds_iff.1 (IsLocallyLowerSemicontinuousAt.lowerSemicontinuousAt hf₁ _ hlow_lt)
  obtain ⟨K₂, U₂, hU₂, hlip₂⟩ := locallyLipschitzAt_iff_isLocallyLipschitzAt.2 hg₂
  obtain ⟨R, hR, hR_ball⟩ := Metric.mem_nhds_iff.1 hU₂
  have hLip₂ := hlip₂.mono hR_ball
  let r_lim : ℝ := min (r_bot / 2) (min (ε₀ / 2) (R / 2))
  have hr_lim : 0 < r_lim := lt_min (half_pos hr_bot) (lt_min (half_pos hε₀) (half_pos hR))
  let α₀ : ℝ := (f₁ xBar).toReal + ε₀
  let K₀ : Set H := {v : H | ‖v - xBar‖ ≤ ε₀ ∧ f₁ v ≤ (α₀ : EReal)}
  let K₁ : Set H := K₀ ∩ Metric.closedBall xBar r_lim
  have hK₀_cl : IsClosed K₀ := hcl₁ α₀ le_rfl
  have hK₁_cpt : IsCompact K₁ :=
    (isCompact_closedBall xBar r_lim).of_isClosed_subset
      (hK₀_cl.inter Metric.isClosed_closedBall) inter_subset_right
  have hf₁_bot_K₁ : ∀ v ∈ K₁, f₁ v ≠ ⊥ := fun v hv hbot ↦ by
    have hv_norm : ‖v - xBar‖ ≤ r_lim := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv.2
    have hlt : (((f₁ xBar).toReal - 1 : ℝ) : EReal) < f₁ v := hball_bot (Metric.mem_ball.2 <| by
      rw [dist_eq_norm]
      exact hv_norm.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_bot)))
    rw [hbot] at hlt
    exact (EReal.bot_lt_coe _).not_ge hlt.le
  have hf₁_lsc : LowerSemicontinuousOn f₁ K₁ := fun v hv a ha ↦ by
    change a < f₁ v at ha
    cases a using EReal.rec with
    | bot =>
      rw [eventually_nhdsWithin_iff]
      exact Eventually.of_forall fun y hy ↦ bot_lt_iff_ne_bot.2 (hf₁_bot_K₁ y hy)
    | top => exact False.elim (not_top_lt ha)
    | coe a₀ =>
      by_cases ha₀ : a₀ ≤ α₀
      · have hnot : v ∉ {w : H | ‖w - xBar‖ ≤ ε₀ ∧ f₁ w ≤ (a₀ : EReal)} := fun hw ↦
          ha.not_ge hw.2
        rw [eventually_nhdsWithin_iff]
        filter_upwards [(hcl₁ a₀ ha₀).isOpen_compl.mem_nhds hnot] with y hy hyK₁
        exact not_le.1 fun hle ↦ hy ⟨hyK₁.1.1, hle⟩
      · exact False.elim (ha.not_ge (hv.1.2.trans (EReal.coe_le_coe_iff.2 (le_of_not_ge ha₀))))
  intro g hg
  rw [mem_innerLimitingSubdiff_iff_exists_seq] at hg
  rcases hg with ⟨_, _, u, d, hmem, hu, hval_sum, hd⟩
  have hf_fin : ∀ n, f₁ (u n) ≠ ⊥ ∧ f₁ (u n) ≠ ⊤ := fun n ↦
    ⟨fun h ↦ (hmem n).1 (by simp [h]), fun h ↦ (hmem n).2.1 (by simp [h])⟩
  have hval₁ : Tendsto (fun n ↦ (f₁ (u n)).toReal) atTop (𝓝 (f₁ xBar).toReal) := by
    have hsum_x : (f₁ xBar + (g₂ xBar : EReal)).toReal = (f₁ xBar).toReal + g₂ xBar := by
      conv_lhs => rw [← EReal.coe_toReal htop₁ hbot₁, ← EReal.coe_add, EReal.toReal_coe]
    have hsum_n : ∀ n, (f₁ (u n) + (g₂ (u n) : EReal)).toReal =
        (f₁ (u n)).toReal + g₂ (u n) := fun n ↦ by
      conv_lhs =>
        rw [← EReal.coe_toReal (hf_fin n).2 (hf_fin n).1, ← EReal.coe_add, EReal.toReal_coe]
    have hg_tend : Tendsto (fun n ↦ g₂ (u n)) atTop (𝓝 (g₂ xBar)) :=
      hg₂.continuousAt.tendsto.comp hu
    have hsub := hval_sum.sub hg_tend
    rw [hsum_x, add_sub_cancel_right] at hsub
    exact hsub.congr fun n ↦ by rw [hsum_n n, add_sub_cancel_right]
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hu.eventually (Metric.ball_mem_nhds xBar (half_pos hr_lim))).and
      (hval₁.eventually (Metric.ball_mem_nhds (f₁ xBar).toReal (ε := ε₀ / 4) (by positivity))))
  have hstep (n : ℕ) : ∃ a b v₁ v₂ : H, dist a (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      dist b (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      v₁ ∈ innerFrechetSubdiff f₁ a ∧
      dist (f₁ a).toReal (f₁ (u (n + N))).toReal < (1 : ℝ) / ((n : ℝ) + 1) ∧
      v₂ ∈ innerFrechetSubdiff (fun z ↦ (g₂ z : EReal)) b ∧
      dist (v₁ + v₂) (d (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧ ‖v₂‖ ≤ 2 * (K₂ : ℝ) := by
    let un := u (n + N); let dn := d (n + N)
    have hun_b : un ∈ Metric.ball xBar (r_lim / 2) := (hN (n + N) (Nat.le_add_left N n)).1
    have hun_val : |(f₁ un).toReal - (f₁ xBar).toReal| < ε₀ / 4 := by
      simpa [Real.dist_eq] using (hN (n + N) (Nat.le_add_left N n)).2
    have hun_R : un ∈ Metric.ball xBar R := Metric.ball_subset_ball (by
      have h1 : r_lim / 2 ≤ r_lim := half_le_self hr_lim.le
      have h2 : r_lim ≤ R / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith) hun_b
    have hmem_n := hmem (n + N)
    have hmem_pos := mem_innerFrechetSubdiff_iff_exists_pos.1 hmem_n
    have hcont_iff := mem_innerFrechetSubdiff_iff_exists_contDiff
      (f := fun z ↦ f₁ z + (g₂ z : EReal)) (x := un) (d := dn) hmem_pos.1 hmem_pos.2.1
    obtain ⟨U, h, hU, hc1, hx_eq, hgrad_h, hle⟩ := hcont_iff.1 hmem_n
    have hx_eq' : h un = (f₁ un).toReal + g₂ un := by
      rw [hx_eq]
      conv_lhs =>
        rw [← EReal.coe_toReal (hf_fin (n + N)).2 (hf_fin (n + N)).1, ← EReal.coe_add,
          EReal.toReal_coe]
    have hgrad_cont : Continuous (gradient h) :=
      (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hc1.continuous_fderiv one_ne_zero)
    have hgrad_un : gradient h un = dn := hgrad_h.gradient
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU
      (Filter.inter_mem ((hgrad_cont.tendsto un).eventually
          (Metric.ball_mem_nhds (gradient h un) (half_pos (inv_nat_pos n))))
        ((hc1.continuous.tendsto un).eventually
          (Metric.ball_mem_nhds (h un) (ε := ε₀ / 8) (by positivity)))))
    obtain ⟨r_g, hr_g, hr_gball⟩ := Metric.mem_nhds_iff.1
      (((hLip₂.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hun_R)).tendsto).eventually
        (Metric.ball_mem_nhds (g₂ un) (ε := ε₀ / 8) (by positivity)))
    let δ : ℝ := min (min (r_lim / 2) (r₀ / 2)) (min (r_g / 2) ((1 : ℝ) / (2 * ((n : ℝ) + 1))))
    have hδ : 0 < δ := lt_min (lt_min (half_pos hr_lim) (half_pos hr₀))
      (lt_min (half_pos hr_g) (by positivity))
    have hcb_rlim : Metric.closedBall un δ ⊆ Metric.closedBall xBar r_lim := fun z hz ↦
      Metric.mem_closedBall.2 <| by
        linarith [dist_triangle z un xBar, Metric.mem_ball.1 hun_b,
          (Metric.mem_closedBall.1 hz).trans ((min_le_left _ _).trans (min_le_left _ _))]
    have hcb_R : Metric.closedBall un δ ⊆ Metric.ball xBar R := fun z hz ↦
      Metric.mem_ball.2 <| by
        have hz_lim := Metric.mem_closedBall.1 (hcb_rlim hz)
        have hle_R : r_lim ≤ R / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
    have hcb_r₀ : Metric.closedBall un δ ⊆ Metric.ball un r₀ := fun z hz ↦
      Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt
        (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₀)))
    have hcb_rg : Metric.closedBall un δ ⊆ Metric.ball un r_g := fun z hz ↦
      Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt
        (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_g)))
    let S₁ : Set H := K₁ ∩ Metric.closedBall un δ
    have hS₁_cpt : IsCompact S₁ := hK₁_cpt.inter_right Metric.isClosed_closedBall
    have hun_S₁ : un ∈ S₁ := ⟨⟨⟨by
        have h1 := Metric.mem_ball.1 hun_b
        have h2 : r_lim / 2 ≤ ε₀ / 2 :=
          (half_le_self hr_lim.le).trans ((min_le_right _ _).trans (min_le_left _ _))
        rw [dist_eq_norm] at h1; linarith,
      by
        rw [← EReal.coe_toReal (hf_fin (n + N)).2 (hf_fin (n + N)).1, EReal.coe_le_coe_iff]
        dsimp [α₀]; linarith [(abs_lt.1 hun_val).2]⟩,
      Metric.mem_closedBall.2 ((Metric.mem_ball.1 hun_b).le.trans (half_le_self hr_lim.le))⟩,
      Metric.mem_closedBall_self hδ.le⟩
    let S : Set (H × H) := S₁ ×ˢ Metric.closedBall un δ
    let contTerm : ℕ → H × H → ℝ := fun k p ↦
      g₂ p.2 - h p.1 + (((k : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2 + (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2
    let Φ : ℕ → H × H → EReal := fun k p ↦ f₁ p.1 + (contTerm k p : EReal)
    have hΦ_lsc (k : ℕ) : LowerSemicontinuousOn (Φ k) S := by
      have hf1_on : LowerSemicontinuousOn (fun p : H × H ↦ f₁ p.1) S := fun p hp a ha ↦
        (continuous_fst.continuousWithinAt (x := p) (s := S) |>.tendsto_nhdsWithin (t := K₁)
          fun _ hq ↦ hq.1.1).eventually (hf₁_lsc p.1 hp.1.1 a ha)
      have hg2_on : ContinuousOn (fun p : H × H ↦ g₂ p.2) S :=
        (hLip₂.continuousOn.mono hcb_R).comp continuousOn_snd fun _ hp ↦ hp.2
      have hquad : Continuous (fun p : H × H ↦ -h p.1 + (((k : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2 +
          (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2) :=
        ((hc1.continuous.comp continuous_fst).neg.add
          (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))).add
          (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2))
      have hcont_on : ContinuousOn (contTerm k) S := by
        have hsum : contTerm k = (fun p : H × H ↦ g₂ p.2) +
            fun p : H × H ↦ -h p.1 + (((k : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2 +
              (1 / 2 : ℝ) * ‖p.1 - un‖ ^ 2 :=
          funext fun p ↦ by dsimp [contTerm]; ring
        exact hsum ▸ hg2_on.add hquad.continuousOn
      exact lsc_add_coe_on hf1_on (fun p hp ↦ hf₁_bot_K₁ p.1 hp.1.1) hcont_on
    have hS_cpt : IsCompact S := hS₁_cpt.prod (isCompact_closedBall un δ)
    choose p hpS hp_min using fun k : ℕ ↦ LowerSemicontinuousOn.exists_isMinOn (s := S)
      ⟨(un, un), hun_S₁, Metric.mem_closedBall_self hδ.le⟩ hS_cpt (hΦ_lsc k)
    have hp_bot (k : ℕ) : f₁ (p k).1 ≠ ⊥ := hf₁_bot_K₁ (p k).1 (hpS k).1.1
    have hp_val (k : ℕ) : Φ k (p k) ≤ 0 := by
      have h0 := isMinOn_iff.1 (hp_min k) (un, un) ⟨hun_S₁, Metric.mem_closedBall_self hδ.le⟩
      have hΦ0 : Φ k (un, un) = 0 := by
        dsimp [Φ]
        rw [← EReal.coe_toReal (hf_fin (n + N)).2 (hf_fin (n + N)).1, ← EReal.coe_add,
          ← EReal.coe_zero, EReal.coe_eq_coe_iff]
        dsimp [contTerm]; simp [un, hx_eq']
      rwa [hΦ0] at h0
    have hp_top (k : ℕ) : f₁ (p k).1 ≠ ⊤ := fun htop ↦ by
      have hle := hp_val k
      dsimp [Φ] at hle
      rw [htop, EReal.top_add_coe] at hle
      exact EReal.coe_ne_top _ (top_le_iff.1 hle)
    have hp_real_le (k : ℕ) : (f₁ (p k).1).toReal + contTerm k (p k) ≤ 0 := by
      have h1 := hp_val k
      dsimp [Φ] at h1
      rw [← EReal.coe_toReal (hp_top k) (hp_bot k), ← EReal.coe_add, ← EReal.coe_zero,
        EReal.coe_le_coe_iff] at h1
      exact h1
    have hdiff_bd (k : ℕ) : (1 / 2 : ℝ) * ‖(p k).1 - un‖ ^ 2 +
        (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 ≤ (K₂ : ℝ) * ‖(p k).1 - (p k).2‖ := by
      have h1 := hle _ (hr₀U (hcb_r₀ (hpS k).1.2)).1
      rw [← EReal.coe_toReal (hp_top k) (hp_bot k), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h1
      have h2 := hLip₂.dist_le_mul (p k).1 (hcb_R (hpS k).1.2) (p k).2 (hcb_R (hpS k).2)
      rw [Real.dist_eq, dist_eq_norm] at h2
      have h3 := hp_real_le k
      dsimp [contTerm] at h3
      linarith [(abs_le.1 h2).2]
    have hab_le (k : ℕ) : ‖(p k).1 - (p k).2‖ ≤ 2 * (K₂ : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      rcases eq_or_ne ((p k).1 - (p k).2) 0 with h0 | hne
      · rw [h0, norm_zero]; positivity
      · have : 0 < ‖(p k).1 - (p k).2‖ := norm_pos_iff.2 hne
        rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        nlinarith [sq_nonneg ‖(p k).1 - un‖, hdiff_bd k]
    have hau_sq (k : ℕ) :
        ‖(p k).1 - un‖ ^ 2 ≤ 4 * (K₂ : ℝ) ^ 2 * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      have hnonneg : 0 ≤ (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 := by positivity
      linarith [(le_add_of_nonneg_right hnonneg).trans
        ((hdiff_bd k).trans (mul_le_mul_of_nonneg_left (hab_le k) K₂.coe_nonneg))]
    have hlim_a : Tendsto (fun k : ℕ ↦ ‖(p k).1 - un‖) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using (squeeze_zero (fun _ ↦ sq_nonneg _) hau_sq
        (by simpa [mul_zero] using tendsto_inv_nat.const_mul (4 * (K₂ : ℝ) ^ 2))).sqrt
    have hlim_ab : Tendsto (fun k : ℕ ↦ ‖(p k).1 - (p k).2‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) hab_le
        (by simpa [mul_zero] using tendsto_inv_nat.const_mul (2 * (K₂ : ℝ)))
    have hlim_b : Tendsto (fun k : ℕ ↦ ‖(p k).2 - un‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ (norm_sub_le_norm_sub_add_norm_sub (p k).2 (p k).1 un).trans_eq
          (by rw [norm_sub_rev (p k).2 (p k).1]))
        (by simpa using hlim_ab.add hlim_a)
    have hval_a_lim : Tendsto (fun k ↦ (f₁ (p k).1).toReal) atTop (𝓝 (f₁ un).toReal) := by
      have h_a_nhds : Tendsto (fun k ↦ (p k).1) atTop (𝓝 un) :=
        tendsto_iff_norm_sub_tendsto_zero.2 hlim_a
      have h_b_nhds : Tendsto (fun k ↦ (p k).2) atTop (𝓝 un) :=
        tendsto_iff_norm_sub_tendsto_zero.2 hlim_b
      have hh_lim : Tendsto (fun k ↦ h (p k).1) atTop (𝓝 (h un)) :=
        hc1.continuous.continuousAt.tendsto.comp h_a_nhds
      have hg_at : ContinuousAt g₂ un :=
        hLip₂.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hun_R)
      have hg_a_lim : Tendsto (fun k ↦ g₂ (p k).1) atTop (𝓝 (g₂ un)) :=
        hg_at.tendsto.comp h_a_nhds
      have hg_b_lim : Tendsto (fun k ↦ g₂ (p k).2) atTop (𝓝 (g₂ un)) :=
        hg_at.tendsto.comp h_b_nhds
      have hlo (k : ℕ) : h (p k).1 - g₂ (p k).1 ≤ (f₁ (p k).1).toReal := by
        have h1 := hle _ (hr₀U (hcb_r₀ (hpS k).1.2)).1
        rw [← EReal.coe_toReal (hp_top k) (hp_bot k), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h1
        linarith
      have hhi (k : ℕ) : (f₁ (p k).1).toReal ≤ h (p k).1 - g₂ (p k).2 := by
        have h3 := hp_real_le k
        have hquad : 0 ≤ (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 +
            (1 / 2 : ℝ) * ‖(p k).1 - un‖ ^ 2 := by positivity
        dsimp [contTerm] at h3; linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa [hx_eq'] using hh_lim.sub hg_a_lim)
        (by simpa [hx_eq'] using hh_lim.sub hg_b_lim) hlo hhi
    let εt : ℝ := min (δ / 2) ((1 : ℝ) / ((n : ℝ) + 1) / 2)
    have hεt : 0 < εt := lt_min (half_pos hδ) (half_pos (inv_nat_pos n))
    obtain ⟨k, ⟨hk_a, hk_b⟩, hk_v⟩ := (((hlim_a.eventually (Iio_mem_nhds (half_pos hεt))).and
      (hlim_ab.eventually (Iio_mem_nhds (half_pos hεt)))).and
      (hval_a_lim.eventually (Metric.ball_mem_nhds (f₁ un).toReal (inv_nat_pos n)))).exists
    let a := (p k).1; let b := (p k).2
    have ha_lt : ‖a - un‖ < εt := hk_a.trans (half_lt_self hεt)
    have hb_lt : ‖b - un‖ < εt := (norm_sub_le_norm_sub_add_norm_sub b a un).trans_lt
      (by rw [norm_sub_rev b a]; linarith [add_halves εt])
    have ha_ball : a ∈ Metric.ball un δ := Metric.mem_ball.2 <| by
      rw [dist_eq_norm]; exact ha_lt.trans_le ((min_le_left _ _).trans (half_le_self hδ.le))
    have hb_ball : b ∈ Metric.ball un δ := Metric.mem_ball.2 <| by
      rw [dist_eq_norm]; exact hb_lt.trans_le ((min_le_left _ _).trans (half_le_self hδ.le))
    let v₂ : H := ((k : ℝ) + 1) • (a - b)
    let v₁ : H := gradient h a - v₂ - (a - un)
    have hεt_le : εt ≤ (1 : ℝ) / ((n : ℝ) + 1) :=
      (min_le_right _ _).trans (half_le_self (inv_nat_pos n).le)
    refine ⟨a, b, v₁, v₂, by rw [dist_eq_norm]; exact ha_lt.trans_le hεt_le,
      by rw [dist_eq_norm]; exact hb_lt.trans_le hεt_le, ?_, hk_v, ?_, ?_, ?_⟩
    · let ψ₁ : H → ℝ := fun z ↦
        -h z + (((k : ℝ) + 1) / 2) * ‖z - b‖ ^ 2 + (1 / 2 : ℝ) * ‖z - un‖ ^ 2
      have hdh := (hasGradientAt_iff_hasFDerivAt.1
        (hc1.differentiable one_ne_zero a).hasGradientAt).congr_fderiv (by rw [toDual_eq_innerSL])
      have hdq₁ : HasFDerivAt (fun z ↦ (((k : ℝ) + 1) / 2) * ‖z - b‖ ^ 2) (innerSL ℝ v₂) a :=
        (((hasStrictFDerivAt_norm_sq (a - b)).hasFDerivAt.comp a
          ((hasFDerivAt_id a).sub_const b)).const_mul (((k : ℝ) + 1) / 2)).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ by simp [v₂]; ring)
      have hdq₂ : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖z - un‖ ^ 2) (innerSL ℝ (a - un)) a :=
        (((hasStrictFDerivAt_norm_sq (a - un)).hasFDerivAt.comp a
          ((hasFDerivAt_id a).sub_const un)).const_mul (1 / 2)).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ by simp)
      have hdψ₁ : HasFDerivAt ψ₁ (innerSL ℝ (-v₁)) a :=
        ((hdh.neg.add hdq₁).add hdq₂).congr_fderiv <| ContinuousLinearMap.ext fun w ↦ by
          simp [v₁]; ring
      rw [mem_innerFrechetSubdiff_iff_exists_pos]
      refine ⟨hp_bot k, hp_top k, fun ε hε ↦ ?_⟩
      obtain ⟨r₁, hr₁, hψ₁_b⟩ := Metric.mem_nhds_iff.1
        (Filter.inter_mem (Metric.isOpen_ball.mem_nhds ha_ball) (hdψ₁.isLittleO.bound hε))
      refine ⟨r₁, hr₁, fun z hz ↦ ?_⟩
      obtain ⟨hz_δ, hz_err⟩ := hψ₁_b (Metric.mem_ball.2 (by rwa [dist_eq_norm]))
      have hz_cb : z ∈ Metric.closedBall un δ := Metric.ball_subset_closedBall hz_δ
      have hz_err' : ‖ψ₁ z - ψ₁ a - (innerSL ℝ (-v₁)) (z - a)‖ ≤ ε * ‖z - a‖ := hz_err
      rw [Real.norm_eq_abs, innerSL_apply_apply, inner_neg_left] at hz_err'
      have hz_min : Φ k (a, b) ≤ Φ k (z, b) := by
        by_cases hfz : f₁ z ≤ (α₀ : EReal)
        · have hz_S₁ : z ∈ S₁ := ⟨⟨⟨by
            have hzx := Metric.mem_closedBall.1 (hcb_rlim hz_cb)
            rw [dist_eq_norm] at hzx
            have hr_e : r_lim ≤ ε₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
            linarith, hfz⟩, hcb_rlim hz_cb⟩, hz_cb⟩
          exact isMinOn_iff.1 (hp_min k) (z, b) ⟨hz_S₁, (hpS k).2⟩
        · push Not at hfz
          have hz_big : 0 ≤ contTerm k (z, b) + (f₁ xBar).toReal + ε₀ := by
            have hh_bd : |h z - h un| < ε₀ / 8 := by
              simpa [Real.dist_eq] using Metric.mem_ball.1 (hr₀U (hcb_r₀ hz_cb)).2.2
            have hg_bd : |g₂ b - g₂ un| < ε₀ / 8 := by
              simpa [Real.dist_eq] using Metric.mem_ball.1 (hr_gball (hcb_rg (hpS k).2))
            have hquad : 0 ≤ (((k : ℝ) + 1) / 2) * ‖z - b‖ ^ 2 + (1 / 2 : ℝ) * ‖z - un‖ ^ 2 :=
              by positivity
            dsimp [contTerm, b] at hquad ⊢
            linarith [(abs_lt.1 hh_bd).2, (abs_lt.1 hg_bd).1, (abs_lt.1 hun_val).2]
          refine (hp_val k).trans ?_
          dsimp [Φ]
          have hfz' : (α₀ : EReal) ≤ f₁ z := hfz.le
          have hsum := add_le_add_left hfz' (contTerm k (z, b) : EReal)
          rw [add_comm] at hsum
          refine le_trans ?_ hsum
          rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
          dsimp [α₀]; linarith
      cases hfz : f₁ z with
      | bot =>
        have hlt : (((f₁ xBar).toReal - 1 : ℝ) : EReal) < f₁ z :=
          hball_bot (Metric.mem_ball.2 ((Metric.mem_closedBall.1 (hcb_rlim hz_cb)).trans_lt
            ((min_le_left _ _).trans_lt (half_lt_self hr_bot))))
        rw [hfz] at hlt
        exact False.elim ((EReal.bot_lt_coe _).not_ge hlt.le)
      | top => exact le_top
      | coe s =>
        rw [EReal.coe_le_coe_iff]
        dsimp [Φ, a, b] at hz_min
        rw [hfz, ← EReal.coe_toReal (hp_top k) (hp_bot k), ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hz_min
        dsimp [contTerm] at hz_min
        dsimp [ψ₁] at hz_err'
        linarith [(abs_le.1 hz_err').2]
    · refine innerFrechetSubdiff_of_quad_support (c := ((k : ℝ) + 1) / 2) (by positivity) ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hb_ball] with y hy
      have hmin_y := isMinOn_iff.1 (hp_min k) (a, y) ⟨(hpS k).1, Metric.ball_subset_closedBall hy⟩
      dsimp [Φ, a, b] at hmin_y
      rw [← EReal.coe_toReal (hp_top k) (hp_bot k), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin_y
      dsimp [contTerm] at hmin_y
      have h1 := norm_sub_sq_real (a - b) (y - b)
      rw [show (a - b) - (y - b) = a - y by abel] at h1
      have hsq : ‖a - b‖ ^ 2 - ‖a - y‖ ^ 2 = 2 * ⟪a - b, y - b⟫_ℝ - ‖y - b‖ ^ 2 := by linarith
      have h2 : (((k : ℝ) + 1) / 2) * (‖a - b‖ ^ 2 - ‖a - y‖ ^ 2) =
          ⟪v₂, y - b⟫_ℝ - (((k : ℝ) + 1) / 2) * ‖y - b‖ ^ 2 := by
        rw [hsq, real_inner_smul_left]; ring
      linarith
    · have hgd : dist (gradient h a) (gradient h un) < (1 : ℝ) / ((n : ℝ) + 1) / 2 :=
        Metric.mem_ball.1 (hr₀U (hcb_r₀ (Metric.ball_subset_closedBall ha_ball))).2.1
      rw [hgrad_un, dist_eq_norm] at hgd
      rw [dist_eq_norm, show v₁ + v₂ - dn = (gradient h a - dn) - (a - un) by dsimp [v₁]; abel]
      linarith [norm_sub_le (gradient h a - dn) (a - un), add_halves ((1 : ℝ) / ((n : ℝ) + 1)),
        show εt ≤ (1 : ℝ) / ((n : ℝ) + 1) / 2 from min_le_right _ _]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (hab_le k) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      rwa [show ((k : ℝ) + 1) * (2 * (K₂ : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1))) = 2 * (K₂ : ℝ) by
        field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]] at h1
  choose an bn v₁n v₂n ha_u hb_u hv₁ ha_val hv₂ hsum_d hv₂_bd using hstep
  have ha_lim := tendsto_of_dist_lt_one_div ha_u (hu.comp (tendsto_add_atTop_nat N))
  have hb_lim := tendsto_of_dist_lt_one_div hb_u (hu.comp (tendsto_add_atTop_nat N))
  have ha_val_lim := tendsto_of_dist_lt_one_div ha_val (hval₁.comp (tendsto_add_atTop_nat N))
  have hsum_lim := tendsto_of_dist_lt_one_div hsum_d (hd.comp (tendsto_add_atTop_nat N))
  obtain ⟨w₂, _, φ, hφ, hw₂_lim⟩ := (isCompact_closedBall (0 : H) (2 * (K₂ : ℝ))).tendsto_subseq
    fun n ↦ by simpa [dist_zero_right] using hv₂_bd n
  let w₁ : H := g - w₂
  have hw₁_lim : Tendsto (fun k ↦ v₁n (φ k)) atTop (𝓝 w₁) := by
    simpa [w₁] using (hsum_lim.comp hφ.tendsto_atTop).sub hw₂_lim
  have hval₂ : Tendsto (fun k ↦ ((g₂ (bn (φ k)) : EReal)).toReal) atTop
      (𝓝 ((g₂ xBar : EReal).toReal)) := by
    simpa only [EReal.toReal_coe, Function.comp_def] using
      hg₂.continuousAt.tendsto.comp (hb_lim.comp hφ.tendsto_atTop)
  exact ⟨w₁, mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨hbot₁, htop₁, an ∘ φ, v₁n ∘ φ, fun k ↦ hv₁ (φ k),
        ha_lim.comp hφ.tendsto_atTop, ha_val_lim.comp hφ.tendsto_atTop, hw₁_lim⟩,
    w₂, mem_innerLimitingSubdiff_iff_exists_seq.2
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, bn ∘ φ, v₂n ∘ φ, fun k ↦ hv₂ (φ k),
        hb_lim.comp hφ.tendsto_atTop, hval₂, hw₂_lim⟩, by simp [w₁]⟩

/-- **Binary extended-real plus locally Lipschitz sum rule** under global lower semicontinuity
and local non-attainment of `⊥` near `xBar`. -/
theorem innerLimitingSubdiff_add_coe_subset_of_lowerSemicontinuous
    {f₁ : H → EReal} {g₂ : H → ℝ} {xBar : H} (hf₁ : LowerSemicontinuous f₁)
    (hf₁_bot : ∀ᶠ z in 𝓝 xBar, f₁ z ≠ ⊥) (hg₂ : IsLocallyLipschitzAt g₂ xBar) :
    innerLimitingSubdiff (fun z ↦ f₁ z + (g₂ z : EReal)) xBar ⊆
      innerLimitingSubdiff f₁ xBar + innerLimitingSubdiff (fun z ↦ (g₂ z : EReal)) xBar := by
  have hbot := hf₁_bot.self_of_nhds
  by_cases htop : f₁ xBar = ⊤
  · intro g hg
    exfalso
    exact (mem_innerLimitingSubdiff_iff.1 hg).2.1 (by simp [htop])
  · exact innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
      (hf₁.isLocallyLowerSemicontinuousAt hbot htop) hg₂

/-- **Dual binary extended-real plus locally Lipschitz sum rule** on a finite-dimensional real
Hilbert space. -/
theorem limitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
    {f₁ : H → EReal} {g₂ : H → ℝ} {xBar : H}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ xBar) (hg₂ : IsLocallyLipschitzAt g₂ xBar) :
    limitingSubdiff (fun z ↦ f₁ z + (g₂ z : EReal)) xBar ⊆
      limitingSubdiff f₁ xBar + limitingSubdiff (fun z ↦ (g₂ z : EReal)) xBar :=
  dual_inner_add_subset
    (innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt hf₁ hg₂)

/-- **Finite-sum rule** for locally Lipschitz real functions on a finite-dimensional real Hilbert
space. -/
theorem innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt {ι : Type*} (s : Finset ι)
    {φ : ι → H → ℝ} {xBar : H} (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) xBar) :
    innerLimitingSubdiff (fun z ↦ ((∑ i ∈ s, φ i z : ℝ) : EReal)) xBar ⊆
      ∑ i ∈ s, innerLimitingSubdiff (fun z ↦ (φ i z : EReal)) xBar := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    simp only [Finset.sum_empty] at hg ⊢
    rw [mem_innerLimitingSubdiff_iff,
      limitingSubdiff_coe_eq_singleton_of_contDiffAt (contDiffAt_const (c := (0 : ℝ))),
      mem_singleton_iff, (hasFDerivAt_const (0 : ℝ) xBar).fderiv] at hg
    have hg0 : g = 0 := by
      simpa [innerSL_apply_apply] using DFunLike.congr_fun hg g
    simp [hg0]
  | insert a s ha ih =>
    have h₁ := hφ a (Finset.mem_insert_self a s)
    have h₂_mem : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) xBar :=
      fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have h₂ := isLocallyLipschitzAt_finset_sum h₂_mem
    have hadd := innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt h₁ h₂
    intro g hg
    have hg' : g ∈ innerLimitingSubdiff (fun z ↦ ((φ a z + ∑ i ∈ s, φ i z : ℝ) : EReal)) xBar :=
      by simpa [Finset.sum_insert ha] using hg
    obtain ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩ := hadd hg'
    rw [Finset.sum_insert ha]
    exact hv_eq ▸ Set.add_mem_add hv₁ (ih h₂_mem hv₂)

/-- **Extended-real finite sum rule** (Mordukhovich Thm. 3.36, primal Hilbert form): for
`l₀ : ι`, if `f l₀` is locally lower semicontinuous at `xBar` and all `f l` (`l ≠ l₀`) agree near
`xBar` with locally Lipschitz real functions, then
`innerLimitingSubdiff (fun z ↦ ∑ l, f l z) xBar ⊆ ∑ l, innerLimitingSubdiff (f l) xBar`. -/
theorem innerLimitingSubdiff_sum_ereal_subset {ι : Type*} [Fintype ι] (l₀ : ι)
    {f : ι → H → EReal} {xBar : H}
    (hf₀ : IsLocallyLowerSemicontinuousAt (f l₀) xBar)
    (hf_lip : ∀ l ≠ l₀, ∃ g : H → ℝ,
      IsLocallyLipschitzAt g xBar ∧ ∀ᶠ z in 𝓝 xBar, f l z = (g z : EReal)) :
    innerLimitingSubdiff (fun z ↦ ∑ l : ι, f l z) xBar ⊆
      ∑ l : ι, innerLimitingSubdiff (f l) xBar := by
  classical
  have hex : ∀ l : ι, ∃ g : H → ℝ,
      (l ≠ l₀ → IsLocallyLipschitzAt g xBar ∧ ∀ᶠ z in 𝓝 xBar, f l z = (g z : EReal)) :=
    fun l ↦ by
      by_cases h : l = l₀
      · exact ⟨fun _ ↦ 0, fun hl ↦ absurd h hl⟩
      · obtain ⟨g, hlip, hev⟩ := hf_lip l h; exact ⟨g, fun _ ↦ ⟨hlip, hev⟩⟩
  choose g hg using hex
  let s : Finset ι := Finset.univ.erase l₀
  have hs_lip : ∀ l ∈ s, IsLocallyLipschitzAt (g l) xBar := fun l hl ↦
    (hg l (Finset.ne_of_mem_erase hl)).1
  have hs_eq : (fun z ↦ ∑ l : ι, f l z) =ᶠ[𝓝 xBar]
      fun z ↦ f l₀ z + ((∑ l ∈ s, g l z : ℝ) : EReal) := by
    have hall : ∀ᶠ z in 𝓝 xBar, ∀ l ∈ s, f l z = (g l z : EReal) :=
      (Filter.eventually_all_finset s).2 fun l hl ↦ (hg l (Finset.ne_of_mem_erase hl)).2
    filter_upwards [hall] with z hz
    rw [← Finset.add_sum_erase Finset.univ (fun l ↦ f l z) (Finset.mem_univ l₀),
      ereal_coe_finset_sum]
    congr 1
    exact Finset.sum_congr rfl fun l hl ↦ hz l hl
  intro v hv
  rw [innerLimitingSubdiff_congr_nhds hs_eq] at hv
  obtain ⟨v₀, hv₀, vs, hvs, hv_eq⟩ :=
    innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt hf₀
      (isLocallyLipschitzAt_finset_sum hs_lip) hv
  have hvs' : vs ∈ ∑ l ∈ s, innerLimitingSubdiff (f l) xBar := by
    have hsum := innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt s hs_lip hvs
    have hcongr : ∑ l ∈ s, innerLimitingSubdiff (fun z ↦ (g l z : EReal)) xBar =
        ∑ l ∈ s, innerLimitingSubdiff (f l) xBar := Finset.sum_congr rfl fun l hl ↦
      innerLimitingSubdiff_congr_nhds (EventuallyEq.symm (hg l (Finset.ne_of_mem_erase hl)).2)
    rwa [hcongr] at hsum
  rw [← Finset.add_sum_erase Finset.univ (fun l ↦ innerLimitingSubdiff (f l) xBar)
    (Finset.mem_univ l₀)]
  exact hv_eq ▸ Set.add_mem_add hv₀ hvs'

/-- **Dual extended-real finite sum rule** (Mordukhovich Thm. 3.36). -/
theorem limitingSubdiff_sum_ereal_subset {ι : Type*} [Fintype ι] (l₀ : ι)
    {f : ι → H → EReal} {xBar : H}
    (hf₀ : IsLocallyLowerSemicontinuousAt (f l₀) xBar)
    (hf_lip : ∀ l ≠ l₀, ∃ g : H → ℝ,
      IsLocallyLipschitzAt g xBar ∧ ∀ᶠ z in 𝓝 xBar, f l z = (g z : EReal)) :
    limitingSubdiff (fun z ↦ ∑ l : ι, f l z) xBar ⊆
      ∑ l : ι, limitingSubdiff (f l) xBar := fun ξ hξ ↦ by
  let v := (InnerProductSpace.toDual ℝ H).symm ξ
  have hv : v ∈ innerLimitingSubdiff (fun z ↦ ∑ l : ι, f l z) xBar := by
    simpa [v, mem_innerLimitingSubdiff_iff, innerSL_toDual_symm] using hξ
  have hv_mem := innerLimitingSubdiff_sum_ereal_subset l₀ hf₀ hf_lip hv
  have himg : innerSL ℝ '' (∑ l : ι, innerLimitingSubdiff (f l) xBar) =
      ∑ l : ι, limitingSubdiff (f l) xBar := by
    rw [image_finset_sum_innerSL]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ext ζ
    simp only [Set.mem_image, mem_innerLimitingSubdiff_iff]
    exact ⟨fun ⟨w, hw, hweq⟩ ↦ hweq ▸ hw,
      fun hζ ↦ ⟨(InnerProductSpace.toDual ℝ H).symm ζ, by simpa [innerSL_toDual_symm] using hζ,
        innerSL_toDual_symm ζ⟩⟩
  rw [← himg]
  exact ⟨v, hv_mem, innerSL_toDual_symm ξ⟩

/-- Constrained Fermat rule via the limiting sum rule: if `Ω` is locally closed at `xBar ∈ Ω` and
`g : H → ℝ` is locally Lipschitz at `xBar` with local minimum at `xBar` on `Ω`, then
`0 ∈ innerLimitingSubdiff g xBar + innerLimitingNormalCone Ω xBar`. -/
theorem zero_mem_innerLimitingSubdiff_add_innerLimitingNormalCone_of_isLocalMinOn
    {g : H → ℝ} {Ω : Set H} {xBar : H} (hxBar : xBar ∈ Ω)
    (hΩ_cl : ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall xBar r))
    (hg : IsLocallyLipschitzAt g xBar) (hmin : IsLocalMinOn g Ω xBar) :
    (0 : H) ∈
      innerLimitingSubdiff (fun z ↦ (g z : EReal)) xBar + innerLimitingNormalCone Ω xBar := by
  have hmin_sum : IsLocalMin (fun z ↦ charIndicator Ω z + (g z : EReal)) xBar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hmin] with y hy
    by_cases hyΩ : y ∈ Ω
    · simp only [charIndicator_of_mem hxBar, charIndicator_of_mem hyΩ, zero_add,
        EReal.coe_le_coe_iff]
      exact hy hyΩ
    · simp [charIndicator_of_notMem hyΩ]
  have h0_mem := zero_mem_limitingSubdiff_of_isLocalMin
    (by simp [charIndicator_of_mem hxBar]) (by simp [charIndicator_of_mem hxBar]) hmin_sum
  have h0_inner : (0 : H) ∈ innerLimitingSubdiff (fun z ↦ charIndicator Ω z + (g z : EReal)) xBar :=
    by simpa [mem_innerLimitingSubdiff_iff] using h0_mem
  have hsum := innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
    (isLocallyLowerSemicontinuousAt_charIndicator hxBar hΩ_cl) hg h0_inner
  obtain ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩ := hsum
  refine ⟨v₂, hv₂, v₁, ?_, by simpa [add_comm] using hv_eq⟩
  rwa [mem_innerLimitingNormalCone_iff,
    ← mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hxBar]

end SumRule

end VariationalAnalysis
