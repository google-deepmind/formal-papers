/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InfinityLipschitz
public import PaperLib.Optimization.VariationalAnalysis.LimitingCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Directional Normal Cone Calculus for Constraint Systems at Infinity

Finite-dimensional Mordukhovich directional normal cone multiplier rules at infinity for
inequality-equality constraint systems on real inner product spaces, extending
`InfinityLipschitz` and `LimitingCalculus`:

1. **Constraint system normal cone rule at infinity**: under lower semicontinuity of `g i`,
   `h j`, and `-h j`, directional Lipschitzness at infinity in unit direction `u` of `g i` and
   `h j`, local closedness of the ambient geometric constraint set `Ω`, and the directional
   limiting constraint qualification at infinity (`LCQ_u^∞`), every directional normal at
   infinity to `{x ∈ Ω | (∀ i ∈ I, g i x ≤ 0) ∧ (∀ j ∈ J, h j x = 0)}` admits nonnegative
   multipliers combining directional limiting subgradients at infinity of `g i`, `h j`, and
   `-h j` with a directional normal at infinity to `Ω`.
2. **Non-vacuity witness**: a constraint system on `EuclideanSpace ℝ (Fin 3)` in
   direction `(√2)⁻¹ • (1, 1, 0)` satisfying all hypotheses jointly with a nonzero normal vector.

## Main declarations

- `VariationalAnalysis.innerDirInfNormalCone_constraintSet_subset`.
- `VariationalAnalysis.exists_nontrivial_innerDirInfNormalCone_constraintSet`.

## References

* Le Ngoc Kien, Nguyen Van Tuyen, Tran Van Nghi, *Directional Subdifferentials at Infinity and
  Its Applications*, arXiv:2510.09179 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma dirTendstoAtInf_subseq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℕ → H} {u : H} (hdir : dirTendstoAtInf x u) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    dirTendstoAtInf (fun k ↦ x (φ k)) u := ⟨hdir.1.comp hφ, hdir.2.comp hφ⟩

private lemma tendsto_finset_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma mem_finset_sum_set {ι H : Type*} [AddCommMonoid H] (s : Finset ι) (A : ι → Set H)
    {v : H} (hv : v ∈ ∑ i ∈ s, A i) :
    ∃ f : ι → H, (∀ i ∈ s, f i ∈ A i) ∧ ∑ i ∈ s, f i = v := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero] at hv
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [hv]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hv
    obtain ⟨xa, hxa, xs, hxs, rfl⟩ := Set.mem_add.1 hv
    obtain ⟨f, hf_mem, hf_sum⟩ := ih hxs
    refine ⟨fun i ↦ if i = a then xa else f i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | his
      · simp [hxa]
      · simp [show i ≠ a from fun h ↦ ha (h ▸ his), hf_mem i his]
    · simp only [Finset.sum_insert ha, ↓reduceIte]; congr 1; rw [← hf_sum]
      exact Finset.sum_congr rfl fun i his ↦ by simp [show i ≠ a from fun h ↦ ha (h ▸ his)]

private lemma unbounded_subseq_ge_one {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hunb : ¬ ∃ C : ℝ, ∀ k, a k ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ k, 1 ≤ a (ψ k)) ∧
      Tendsto (fun k ↦ (a (ψ k))⁻¹) atTop (𝓝 0) := by
  have htail : ∀ (N : ℕ) (C : ℝ), ∃ n ≥ N, C ≤ a n := fun N C ↦ by
    by_contra h; push Not at h
    refine hunb ⟨max C ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ a), fun n ↦ ?_⟩
    by_cases hn : n < N + 1
    · exact le_max_of_le_right (Finset.le_sup' a (Finset.mem_range.2 hn))
    · exact le_max_of_le_left (h n (by omega)).le
  choose next hnext_ge hnext_val using fun (k prev : ℕ) ↦ htail (prev + 1) ((k : ℝ) + 1)
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (htail 0 1)) fun k pk ↦ next (k + 1) pk
  have hψ_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ a (ψ k) := fun k ↦ by
    cases k with
    | zero => simpa [ψ] using (Classical.choose_spec (htail 0 1)).2
    | succ k => simpa [ψ] using hnext_val (k + 1) (ψ k)
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnext_ge (k + 1) (ψ k)),
    fun k ↦ le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k]) (hψ_ge k),
    squeeze_zero (fun k ↦ inv_nonneg.2 (ha (ψ k)))
      (fun k ↦ by rw [one_div]; exact inv_anti₀ (by positivity) (hψ_ge k)) tendsto_inv_nat⟩

private lemma zero_mem_innerLimitingSubdiff_of_isLocalMin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {z : H} (hmin : IsLocalMin f z) :
    (0 : H) ∈ innerLimitingSubdiff (fun y ↦ (f y : EReal)) z := by
  refine innerFrechetSubdiff_subset_innerLimitingSubdiff _ z ?_
  rw [mem_innerFrechetSubdiff_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  filter_upwards [hmin] with y hy
  simp only [EReal.toReal_coe, innerSL_apply_apply, inner_zero_left, add_zero, EReal.coe_le_coe_iff]
  linarith [mul_nonneg hε.le (norm_nonneg (y - z))]

private lemma innerLimitingSubdiff_neg_inner_sub_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ξ x₀ z : H) :
    innerLimitingSubdiff (fun y : H ↦ (-⟪ξ, y - x₀⟫_ℝ : EReal)) z ⊆ {-ξ} := by
  have hfre : ∀ p w : H,
      w ∈ innerFrechetSubdiff (fun y : H ↦ (-⟪ξ, y - x₀⟫_ℝ : EReal)) p → w = -ξ := fun p w hw ↦ by
    rw [mem_innerFrechetSubdiff_iff_exists_pos] at hw; by_contra hne
    have hnorm_pos : 0 < ‖w + ξ‖ := norm_pos_iff.2 fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)
    obtain ⟨δ, hδ, hball⟩ := hw.2.2 (‖w + ξ‖ / 2) (half_pos hnorm_pos)
    let t : ℝ := δ / (2 * ‖w + ξ‖); have ht : 0 < t := div_pos hδ (by positivity)
    let y : H := p + t • (w + ξ)
    have hy_norm : ‖y - p‖ = t * ‖w + ξ‖ := by
      rw [show y - p = t • (w + ξ) by dsimp [y]; abel, norm_smul, Real.norm_of_nonneg ht.le]
    have hineq := EReal.coe_le_coe_iff.1
      (hball y (by rw [hy_norm]; dsimp [t]; field_simp [hnorm_pos.ne']; linarith))
    rw [← EReal.coe_neg, EReal.toReal_coe, hy_norm] at hineq
    have hdiff : -⟪ξ, y - x₀⟫_ℝ - (-⟪ξ, p - x₀⟫_ℝ) = -⟪ξ, y - p⟫_ℝ := by
      rw [show y - x₀ = (y - p) + (p - x₀) by abel, inner_add_right]; ring
    have hinner : ⟪w, y - p⟫_ℝ + ⟪ξ, y - p⟫_ℝ = t * ‖w + ξ‖ ^ 2 := by
      rw [← inner_add_left, show y - p = t • (w + ξ) by dsimp [y]; abel,
        inner_smul_right, real_inner_self_eq_norm_sq]
    have h3 : (‖w + ξ‖ / 2) * (t * ‖w + ξ‖) = t * (‖w + ξ‖ ^ 2 / 2) := by ring
    have hsq_le : ‖w + ξ‖ ^ 2 ≤ ‖w + ξ‖ ^ 2 / 2 := (mul_le_mul_iff_right₀ ht).1 (by linarith)
    nlinarith [sq_pos_of_pos hnorm_pos]
  intro w hw
  obtain ⟨_, _, p, gs, hgs, _, _, hlim⟩ := mem_innerLimitingSubdiff_iff_exists_seq.1 hw
  have hconst : gs = fun _ ↦ -ξ := funext fun k ↦ hfre (p k) (gs k) (hgs k)
  rw [hconst] at hlim; exact mem_singleton_iff.2 (tendsto_nhds_unique hlim tendsto_const_nhds)

private lemma norm_le_of_mem_innerLimitingSubdiff_lipschitzOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {L : ℝ} (hL : 0 ≤ L) {U : Set H}
    {z g : H} (hU : U ∈ 𝓝 z) (hlip : ∀ a ∈ U, ∀ b ∈ U, |f a - f b| ≤ L * ‖a - b‖)
    (hg : g ∈ innerLimitingSubdiff (fun y ↦ (f y : EReal)) z) : ‖g‖ ≤ L := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨_, _, p, w, hw, hp_lim, _, hw_lim⟩ := mem_innerLimitingSubdiff_iff_exists_seq.1 hg
  have hbnd : ∀ᶠ k in atTop, ‖w k‖ ≤ L := by
    filter_upwards [hp_lim.eventually (Metric.ball_mem_nhds z (half_pos hr))] with k hk
    by_cases hw0 : w k = 0
    · simp [hw0, hL]
    · have hwn_pos : 0 < ‖w k‖ := norm_pos_iff.2 hw0
      let v : H := ‖w k‖⁻¹ • w k
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hwn_pos.le), inv_mul_cancel₀ hwn_pos.ne']
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 (hw k)).2.2 ε hε
      let t : ℝ := min (r / 4) (δ / 2); have ht : 0 < t := lt_min (by positivity) (half_pos hδ)
      let y : H := p k + t • v
      have hyp_norm : ‖y - p k‖ = t := by
        rw [show y - p k = t • v by dsimp [y]; abel, norm_smul,
          Real.norm_of_nonneg ht.le, hv, mul_one]
      have hpk_U : p k ∈ U := hr_sub (Metric.ball_subset_ball (by linarith) hk)
      have hy_U : y ∈ U := hr_sub (Metric.mem_ball.2 <| by
        rw [dist_eq_norm, show y - z = (y - p k) + (p k - z) by abel]
        have h1 : ‖p k - z‖ < r / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hk
        have h2 : ‖y - p k‖ ≤ r / 4 := hyp_norm.le.trans (min_le_left _ _)
        linarith [norm_add_le (y - p k) (p k - z)])
      have hlip_yp : f y - f (p k) ≤ L * t := by
        have h1 := (abs_le.1 (hlip y hy_U (p k) hpk_U)).2; rwa [hyp_norm] at h1
      have hfre := EReal.coe_le_coe_iff.1
        (hball y (hyp_norm.symm ▸ (min_le_right _ _).trans_lt (half_lt_self hδ)))
      simp only [EReal.toReal_coe] at hfre
      have hinner : ⟪w k, y - p k⟫_ℝ = t * ‖w k‖ := by
        rw [show y - p k = t • v by dsimp [y]; abel, inner_smul_right]; dsimp [v]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc ‖w k‖⁻¹,
          inv_mul_cancel₀ hwn_pos.ne', one_mul]
      rw [hinner, hyp_norm] at hfre; exact (mul_le_mul_iff_right₀ ht).1 (by linarith)
  exact le_of_tendsto ((continuous_norm.tendsto g).comp hw_lim) hbnd

private lemma isLocallyLipschitzAt_const_mul {H : Type*} [SeminormedAddCommGroup H]
    {f : H → ℝ} {x : H} {c : ℝ} (hc : 0 ≤ c) (hf : IsLocallyLipschitzAt f x) :
    IsLocallyLipschitzAt (fun y ↦ c * f y) x := by
  obtain ⟨L, hL, U, hU, hlip⟩ := hf
  exact ⟨c * L, mul_nonneg hc hL, U, hU, fun a ha b hb ↦ by
    dsimp only; rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip a ha b hb) hc⟩

private lemma isLocallyLipschitzAt_sub_norm {H : Type*} [NormedAddCommGroup H] (x₀ z : H) :
    IsLocallyLipschitzAt (fun y : H ↦ ‖y - x₀‖) z :=
  ⟨1, zero_le_one, Set.univ, univ_mem, fun a _ b _ ↦ by
    dsimp only; rw [one_mul]
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (a - x₀) (b - x₀)⟩

private lemma isLocallyLipschitzAt_inner_neg_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ξ x₀ z : H) :
    IsLocallyLipschitzAt (fun y : H ↦ -⟪ξ, y - x₀⟫_ℝ) z :=
  ⟨‖ξ‖, norm_nonneg ξ, Set.univ, univ_mem, fun a _ b _ ↦ by
    dsimp only
    have hdiff : -⟪ξ, a - x₀⟫_ℝ - (-⟪ξ, b - x₀⟫_ℝ) = -⟪ξ, a - b⟫_ℝ := by
      rw [show a - x₀ = (a - b) + (b - x₀) by abel, inner_add_right]; ring
    rw [hdiff, abs_neg]; exact abs_real_inner_le_norm ξ (a - b)⟩

private lemma subseq_compact_pair {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (K : Finset α) {C : ℝ} {L : K → ℝ}
    {μ : ℕ → α → ℝ} {g : ℕ → α → H} (hμ : ∀ k, ∀ r ∈ K, 0 ≤ μ k r ∧ μ k r ≤ C)
    (hg : ∀ (k : ℕ) (r : K), g k r.val ∈ Metric.closedBall (0 : H) (L r)) :
    ∃ (μ_lim : K → ℝ) (g_lim : K → H) (ψ : ℕ → ℕ), StrictMono ψ ∧
      (∀ r : K, 0 ≤ μ_lim r ∧ μ_lim r ≤ C) ∧
      (∀ r : K, Tendsto (fun k ↦ μ (ψ k) r.val) atTop (𝓝 (μ_lim r))) ∧
      (∀ r : K, Tendsto (fun k ↦ g (ψ k) r.val) atTop (𝓝 (g_lim r))) ∧
      Tendsto (fun k ↦ ∑ r ∈ K, μ (ψ k) r • g (ψ k) r) atTop
        (𝓝 (∑ r : K, μ_lim r • g_lim r)) := by
  have hS_comp : IsCompact ((Set.univ.pi fun _ : K ↦ Set.Icc (0 : ℝ) C) ×ˢ
      (Set.univ.pi fun r : K ↦ Metric.closedBall (0 : H) (L r))) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun r ↦ isCompact_closedBall (0 : H) (L r))
  obtain ⟨⟨μ_lim, g_lim⟩, hlim_mem, ψ, hψ_mono, ha_lim⟩ := hS_comp.tendsto_subseq
    (x := fun k : ℕ ↦ (fun r : K ↦ μ k r.val, fun r : K ↦ g k r.val))
    (fun k ↦ ⟨fun r _ ↦ hμ k r.val r.property, fun r _ ↦ hg k r⟩)
  have hμ_tend : ∀ r : K, Tendsto (fun k ↦ μ (ψ k) r.val) atTop (𝓝 (μ_lim r)) := fun r ↦
    (continuous_apply r).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp ha_lim)
  have hg_tend : ∀ r : K, Tendsto (fun k ↦ g (ψ k) r.val) atTop (𝓝 (g_lim r)) := fun r ↦
    (continuous_apply r).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp ha_lim)
  refine ⟨μ_lim, g_lim, ψ, hψ_mono, fun r ↦ hlim_mem.1 r (mem_univ _), hμ_tend, hg_tend, ?_⟩
  have heq : (fun k ↦ ∑ r ∈ K, μ (ψ k) r • g (ψ k) r) =
      fun k ↦ ∑ r : K, μ (ψ k) r.val • g (ψ k) r.val :=
    funext fun k ↦ (Finset.sum_coe_sort K fun r ↦ μ (ψ k) r • g (ψ k) r).symm
  rw [heq]; exact tendsto_finset_sum_nhds Finset.univ fun r _ ↦ (hμ_tend r).smul (hg_tend r)

/-! ### Pure Inequality Constraint Systems at Infinity -/

section IneqSystem

variable {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma localMin_penalty_subdiff
    (K : Finset α) (hK : K.Nonempty) [Nonempty K] {φ : α → H → ℝ} {xk ξk z : H} {c₀ ε : ℝ}
    (hc₀ : 0 < c₀) (hε : 0 < ε) (hφ_loc : ∀ r : K, IsLocallyLipschitzAt (φ r.val) z)
    (hz_lmin : IsLocalMin
      (fun y ↦ -⟪ξk, y - xk⟫_ℝ + (2 * ε) * ‖y - xk‖ + c₀ * max (K.sup' hK fun r ↦ φ r y) 0) z) :
    ∃ (μ : α → ℝ) (g : α → H),
      (∀ r ∈ K, 0 ≤ μ r) ∧
      (∀ r ∈ K, g r ∈ innerLimitingSubdiff (fun y ↦ (φ r y : EReal)) z) ∧
      ‖ξk - ∑ r ∈ K, μ r • g r‖ ≤ 2 * ε := by
  classical
  let P : H → ℝ := fun y ↦ max (K.sup' hK fun r ↦ φ r y) 0
  have hP_nonneg : ∀ y : H, 0 ≤ P y := fun _ ↦ le_max_right _ _
  let ψ_idx : Option K → H → ℝ := fun idx y ↦ match idx with | none => 0 | some r => c₀ * φ r.val y
  have hsup_eq : ∀ y : H,
      c₀ * P y = Finset.univ.sup' Finset.univ_nonempty (fun idx ↦ ψ_idx idx y) := fun y ↦ by
    refine le_antisymm ?_ ?_
    · dsimp [P]; rw [mul_max_of_nonneg _ _ hc₀.le, mul_zero]
      refine max_le ?_ (Finset.le_sup' (fun idx ↦ ψ_idx idx y) (Finset.mem_univ none))
      obtain ⟨r, hr, hr_eq⟩ := Finset.exists_mem_eq_sup' hK (fun r ↦ φ r y)
      rw [hr_eq]; exact Finset.le_sup' (fun idx ↦ ψ_idx idx y) (Finset.mem_univ (some ⟨r, hr⟩))
    · refine Finset.sup'_le Finset.univ_nonempty _ fun idx _ ↦ ?_
      cases idx with
      | none => exact mul_nonneg hc₀.le (hP_nonneg y)
      | some r =>
        dsimp [ψ_idx, P]
        exact mul_le_mul_of_nonneg_left
          ((Finset.le_sup' (fun j ↦ φ j y) r.property).trans (le_max_left _ _)) hc₀.le
  let f_vec : Fin 3 → H → ℝ :=
    ![fun y ↦ -⟪ξk, y - xk⟫_ℝ, fun y ↦ (2 * ε) * ‖y - xk‖,
      fun y ↦ Finset.univ.sup' Finset.univ_nonempty fun idx ↦ ψ_idx idx y]
  have hψ_lip : ∀ idx : Option K, IsLocallyLipschitzAt (ψ_idx idx) z := fun idx ↦ by
    cases idx with
    | none => exact ⟨0, le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp [ψ_idx]⟩
    | some r => exact isLocallyLipschitzAt_const_mul hc₀.le (hφ_loc r)
  have hf_vec_lip : ∀ i ∈ (Finset.univ : Finset (Fin 3)), IsLocallyLipschitzAt (f_vec i) z := by
    intro i _; fin_cases i
    · exact isLocallyLipschitzAt_inner_neg_sub ξk xk z
    · exact isLocallyLipschitzAt_const_mul (by positivity) (isLocallyLipschitzAt_sub_norm xk z)
    · exact isLocallyLipschitzAt_sup' Finset.univ Finset.univ_nonempty fun idx _ ↦ hψ_lip idx
  have hΨ_eq : (fun y ↦ ((-⟪ξk, y - xk⟫_ℝ + (2 * ε) * ‖y - xk‖ + c₀ * P y : ℝ) : EReal)) =
      fun y ↦ ((∑ i ∈ (Finset.univ : Finset (Fin 3)), f_vec i y : ℝ) : EReal) :=
    funext fun y ↦ by congr 1; rw [Fin.sum_univ_three]; dsimp [f_vec]; rw [hsup_eq y]
  obtain ⟨vs, hvs_mem, hvs_sum⟩ := mem_finset_sum_set Finset.univ _
    (innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt Finset.univ hf_vec_lip
      (hΨ_eq ▸ zero_mem_innerLimitingSubdiff_of_isLocalMin hz_lmin))
  rw [Fin.sum_univ_three] at hvs_sum
  have hv0 : vs 0 = -ξk := mem_singleton_iff.1
    (innerLimitingSubdiff_neg_inner_sub_subset ξk xk z (hvs_mem 0 (Finset.mem_univ 0)))
  have hv1_norm : ‖vs 1‖ ≤ 2 * ε := by
    have h1 := hvs_mem 1 (Finset.mem_univ 1)
    have h1_eq : (fun y ↦ (f_vec 1 y : EReal)) = fun y ↦ (((2 * ε) * ‖y - xk‖ : ℝ) : EReal) := rfl
    rw [h1_eq, innerLimitingSubdiff_smul_of_nonneg (by positivity)
      (isLocallyLipschitzAt_sub_norm xk z)] at h1
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := Set.mem_smul_set.1 h1
    have hu₁_norm : ‖u₁‖ ≤ 1 := norm_le_of_mem_innerLimitingSubdiff_lipschitzOn zero_le_one
      univ_mem (fun a _ b _ ↦ by
        rw [one_mul]; simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (a - xk) (b - xk))
      hu₁
    rw [← hu₁_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hu₁_norm
  obtain ⟨w, hw_props, hv2_mem⟩ := Set.mem_iUnion₂.1
    (innerLimitingSubdiff_sup'_subset hψ_lip (hvs_mem 2 (Finset.mem_univ 2)))
  have hsum_opt : (fun y ↦ ((∑ idx : Option K, w idx * ψ_idx idx y : ℝ) : EReal)) =
      fun y ↦ ((∑ r : K, (w (some r) * c₀) * φ r.val y : ℝ) : EReal) :=
    funext fun y ↦ by congr 1; rw [Fintype.sum_option]; simp [ψ_idx, mul_assoc]
  rw [hsum_opt] at hv2_mem
  obtain ⟨gs_sub, hgs_sub_mem, hgs_sub_sum⟩ := mem_finset_sum_set Finset.univ _
    (innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt Finset.univ
      (fun r _ ↦ isLocallyLipschitzAt_const_mul
        (mul_nonneg (hw_props.1 (some r)) hc₀.le) (hφ_loc r))
      hv2_mem)
  choose g_sub hg_sub_mem hg_sub_eq using (fun r : K ↦ by
    have hm := hgs_sub_mem r (Finset.mem_univ r)
    rw [innerLimitingSubdiff_smul_of_nonneg (mul_nonneg (hw_props.1 (some r)) hc₀.le)
      (hφ_loc r)] at hm
    obtain ⟨g_r, hg_r, heq⟩ := Set.mem_smul_set.1 hm
    exact ⟨g_r, hg_r, heq.symm⟩ :
    ∀ r : K, ∃ g_r ∈ innerLimitingSubdiff (fun y ↦ (φ r.val y : EReal)) z,
      gs_sub r = (w (some r) * c₀) • g_r)
  refine ⟨fun r ↦ if hr : r ∈ K then w (some ⟨r, hr⟩) * c₀ else 0,
    fun r ↦ if hr : r ∈ K then g_sub ⟨r, hr⟩ else 0,
    fun r hr ↦ by simp only [hr, ↓reduceDIte]; exact mul_nonneg (hw_props.1 (some ⟨r, hr⟩)) hc₀.le,
    fun r hr ↦ by simp only [hr, ↓reduceDIte]; exact hg_sub_mem ⟨r, hr⟩, ?_⟩
  have hsum_K : (∑ r ∈ K, (if hr : r ∈ K then w (some ⟨r, hr⟩) * c₀ else 0) •
        (if hr : r ∈ K then g_sub ⟨r, hr⟩ else 0)) = vs 2 := by
    rw [← Finset.sum_coe_sort K]
    exact (Finset.sum_congr rfl fun r _ ↦ by simp [hg_sub_eq r]).trans hgs_sub_sum
  have heq_diff : ξk - vs 2 = vs 1 := by
    rw [hv0] at hvs_sum
    calc ξk - vs 2 = (-ξk + vs 1 + vs 2) + (ξk - vs 2) := by rw [hvs_sum, zero_add]
      _ = vs 1 := by abel
  rw [hsum_K, heq_diff]; exact hv1_norm

private lemma penalty_approx_step
    (K : Finset α) (hK : K.Nonempty) {φ : α → H → ℝ} {u xk ξk : H} {R₀ δ₀ : ℝ}
    {Lr : K → ℝ} (hLr : ∀ r : K, 0 < Lr r)
    (hlip : ∀ r : K, ∀ a ∈ dirInfNhds R₀ δ₀ u, ∀ b ∈ dirInfNhds R₀ δ₀ u,
      |φ r.val a - φ r.val b| ≤ Lr r * ‖a - b‖)
    (hxk_int : xk ∈ interior (dirInfNhds R₀ δ₀ u))
    (hξk_fre : ξk ∈ innerFrechetNormalCone {x : H | ∀ r ∈ K, φ r x ≤ 0} xk)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : H) (c₀ : ℝ),
      z ∈ interior (dirInfNhds R₀ δ₀ u) ∧ ‖z - xk‖ ≤ ε ∧ 0 < c₀ ∧
      IsLocalMin
        (fun y ↦ -⟪ξk, y - xk⟫_ℝ + (2 * ε) * ‖y - xk‖ + c₀ * max (K.sup' hK fun r ↦ φ r y) 0)
        z := by
  classical
  let C : Set H := {x : H | ∀ r ∈ K, φ r x ≤ 0}
  obtain ⟨r_int, hr_int, hr_int_sub⟩ := Metric.isOpen_iff.1 isOpen_interior xk hxk_int
  obtain ⟨hxk_C, hfr_pos⟩ := mem_innerFrechetNormalCone_iff_exists_pos.1 hξk_fre
  obtain ⟨δ_fr, hδ_fr, hfr_ball⟩ := hfr_pos ε hε
  let ρ : ℝ := min (r_int / 2) (min (δ_fr / 2) ε)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr_int) (lt_min (half_pos hδ_fr) hε)
  have hcb_int : Metric.closedBall xk ρ ⊆ interior (dirInfNhds R₀ δ₀ u) := fun y hy ↦
    hr_int_sub (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr_int)) hy)
  have hφ_loc : ∀ z ∈ Metric.closedBall xk ρ, ∀ r : K, IsLocallyLipschitzAt (φ r.val) z :=
    fun z hz r ↦ ⟨Lr r, (hLr r).le, dirInfNhds R₀ δ₀ u,
      mem_interior_iff_mem_nhds.1 (hcb_int hz), hlip r⟩
  let P : H → ℝ := fun y ↦ max (K.sup' hK fun r ↦ φ r y) 0
  have hC_iff : ∀ y : H, y ∈ C ↔ P y = 0 := fun y ↦ by
    simp only [C, Set.mem_ofPred_eq, P, max_eq_right_iff, Finset.sup'_le_iff]
  have hP_nonneg : ∀ y : H, 0 ≤ P y := fun _ ↦ le_max_right _ _
  have hP_cont : ContinuousOn P (Metric.closedBall xk ρ) :=
    ContinuousOn.sup (fun z hz ↦ (isLocallyLipschitzAt_sup' K hK
      fun r hr ↦ hφ_loc z hz ⟨r, hr⟩).continuousAt.continuousWithinAt) continuousOn_const
  let Ψ : ℕ → H → ℝ := fun n y ↦ -⟪ξk, y - xk⟫_ℝ + (2 * ε) * ‖y - xk‖ + ((n : ℝ) + 1) * P y
  have hΨ_cont : ∀ n : ℕ, ContinuousOn (Ψ n) (Metric.closedBall xk ρ) := fun n ↦
    ((continuous_const.inner (continuous_id.sub continuous_const)).neg.continuousOn.add
      (continuous_const.mul
        (continuous_norm.comp (continuous_id.sub continuous_const))).continuousOn).add
      (continuousOn_const.mul hP_cont)
  choose yn hyn_cb hyn_min using fun n : ℕ ↦
    LowerSemicontinuousOn.exists_isMinOn (Metric.nonempty_closedBall.2 hρ_pos.le)
      (isCompact_closedBall xk ρ) (hΨ_cont n).lowerSemicontinuousOn
  have hyn_le0 : ∀ n : ℕ, Ψ n (yn n) ≤ 0 := fun n ↦ by
    have h0 : Ψ n xk = 0 := by simp [Ψ, (hC_iff xk).1 hxk_C]
    exact h0 ▸ hyn_min n (Metric.mem_closedBall_self hρ_pos.le)
  have hP_lim : Tendsto (fun n ↦ P (yn n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ hP_nonneg (yn n)) (fun n ↦ ?_)
      (by simpa using tendsto_inv_nat.const_mul (‖ξk‖ * ρ))
    have hle := hyn_le0 n
    have hyn_norm : ‖yn n - xk‖ ≤ ρ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hyn_cb n
    have hcs : -⟪ξk, yn n - xk⟫_ℝ ≥ -(‖ξk‖ * ρ) := by
      linarith [real_inner_le_norm ξk (yn n - xk),
        mul_le_mul_of_nonneg_left hyn_norm (norm_nonneg ξk)]
    have hterm2 : 0 ≤ (2 * ε) * ‖yn n - xk‖ := by positivity
    dsimp [Ψ] at hle
    exact (le_mul_inv_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2 (by linarith)
  obtain ⟨yBar, hyBar_cb, ψ, hψ_mono, hyBar_lim⟩ :=
    (isCompact_closedBall xk ρ).tendsto_subseq hyn_cb
  have hyBar_P : P yBar = 0 := tendsto_nhds_unique
    ((hP_cont yBar hyBar_cb).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyBar_lim
        (Eventually.of_forall fun m ↦ hyn_cb (ψ m))))
    (hP_lim.comp hψ_mono.tendsto_atTop)
  have hyBar_eq : yBar = xk := by
    have hfr_yBar : ⟪ξk, yBar - xk⟫_ℝ ≤ ε * ‖yBar - xk‖ :=
      hfr_ball yBar ((hC_iff yBar).2 hyBar_P) <|
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hyBar_cb : ‖yBar - xk‖ ≤ ρ).trans_lt
          (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_fr))
    have hL0_cont : Continuous (fun y : H ↦ -⟪ξk, y - xk⟫_ℝ + (2 * ε) * ‖y - xk‖) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).neg.add
        (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)))
    have hL0_le : -⟪ξk, yBar - xk⟫_ℝ + (2 * ε) * ‖yBar - xk‖ ≤ 0 := by
      refine le_of_tendsto ((hL0_cont.tendsto yBar).comp hyBar_lim)
        (Eventually.of_forall fun m ↦ ?_)
      have hm := hyn_le0 (ψ m)
      have hpos : 0 ≤ (((ψ m : ℝ) + 1) * P (yn (ψ m))) := mul_nonneg (by positivity) (hP_nonneg _)
      dsimp [Ψ] at hm; dsimp [Function.comp_def]; linarith
    exact sub_eq_zero.1 (norm_eq_zero.1
      (le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hε) (norm_nonneg _)))
  rw [hyBar_eq] at hyBar_lim
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    (hyBar_lim.eventually (Metric.ball_mem_nhds xk (half_pos hρ_pos)))
  let n₀ : ℕ := ψ M₀; let z : H := yn n₀; let c₀ : ℝ := (n₀ : ℝ) + 1
  have hc₀ : 0 < c₀ := by positivity
  have hz_ball : z ∈ Metric.ball xk ρ :=
    Metric.ball_subset_ball (half_lt_self hρ_pos).le (hM₀ M₀ le_rfl)
  have hz_cb : z ∈ Metric.closedBall xk ρ := Metric.ball_subset_closedBall hz_ball
  refine ⟨z, c₀, hcb_int hz_cb,
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_cb : ‖z - xk‖ ≤ ρ).trans
      ((min_le_right _ _).trans (min_le_right _ _)), hc₀, ?_⟩
  have hsub : ∀ᶠ y in 𝓝 z, y ∈ Metric.ball xk ρ :=
    Filter.Eventually.mono (Metric.ball_mem_nhds z (sub_pos.2 (Metric.mem_ball.1 hz_ball)))
      fun y hy ↦ Metric.mem_ball.2 ((dist_triangle y z xk).trans_lt
        (by linarith [Metric.mem_ball.1 hy]))
  filter_upwards [hsub] with y hy; exact hyn_min n₀ (Metric.ball_subset_closedBall hy)

end IneqSystem

/-! ### Finite Inequality-Equality Constraint Systems at Infinity -/

section ConstraintSystem

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma abs_subdiff_branch {f : H → ℝ} {z g : H}
    (hf_lip : IsLocallyLipschitzAt f z)
    (hg : g ∈ innerLimitingSubdiff (fun y ↦ ((|f y| : ℝ) : EReal)) z) :
    ∃ (α : ℝ) (v : H), 0 ≤ α ∧ α ≤ 1 ∧ g = α • v ∧
      v ∈ innerLimitingSubdiff (fun y ↦ (f y : EReal)) z ∪
        innerLimitingSubdiff (fun y ↦ (-f y : EReal)) z := by
  have hf_neg_lip : IsLocallyLipschitzAt (fun y ↦ -f y) z := by
    obtain ⟨L, hL, U, hU, hlip⟩ := hf_lip
    exact ⟨L, hL, U, hU, fun a ha b hb ↦ by
      dsimp only; rw [show -f a - -f b = -(f a - f b) by ring, abs_neg]; exact hlip a ha b hb⟩
  let ψ : Fin 2 → H → ℝ := ![f, fun y ↦ -f y]
  have hψ_lip : ∀ l : Fin 2, IsLocallyLipschitzAt (ψ l) z := fun l ↦ by
    fin_cases l
    · exact hf_lip
    · exact hf_neg_lip
  have habs_eq : (fun y ↦ ((|f y| : ℝ) : EReal)) =
      fun y ↦ ((Finset.univ.sup' Finset.univ_nonempty fun l : Fin 2 ↦ ψ l y : ℝ) : EReal) := by
    funext y
    refine congrArg ((↑) : ℝ → EReal) ?_
    apply le_antisymm
    · rcases le_total 0 (f y) with h | h
      · rw [abs_of_nonneg h]
        exact Finset.le_sup' (fun l : Fin 2 ↦ ψ l y) (Finset.mem_univ 0)
      · rw [abs_of_nonpos h]
        exact Finset.le_sup' (fun l : Fin 2 ↦ ψ l y) (Finset.mem_univ 1)
    · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
      fin_cases l
      · exact le_abs_self _
      · exact neg_le_abs _
  rw [habs_eq] at hg
  obtain ⟨w, hw_props, hg_w⟩ := Set.mem_iUnion₂.1 (innerLimitingSubdiff_sup'_subset hψ_lip hg)
  have hw0 : 0 ≤ w 0 := hw_props.1 0
  have hw1 : 0 ≤ w 1 := hw_props.1 1
  have hw_sum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw_props.2.1
  have hlin : (fun y ↦ ((∑ l : Fin 2, w l * ψ l y : ℝ) : EReal)) =
      fun y ↦ (((w 0 - w 1) * f y : ℝ) : EReal) := by
    ext y; congr 1; simp [Fin.sum_univ_two, ψ]; ring
  rw [hlin] at hg_w
  rcases le_total 0 (w 0 - w 1) with hpos | hneg
  · have hα_le : w 0 - w 1 ≤ 1 := by linarith
    rw [innerLimitingSubdiff_smul_of_nonneg hpos hf_lip] at hg_w
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.1 hg_w
    exact ⟨w 0 - w 1, v, hpos, hα_le, rfl, Or.inl hv⟩
  · have hpos : 0 ≤ w 1 - w 0 := by linarith
    have hα_le : w 1 - w 0 ≤ 1 := by linarith
    have hneg_eq : (fun y ↦ (((w 0 - w 1) * f y : ℝ) : EReal)) =
        fun y ↦ (((w 1 - w 0) * (-f y) : ℝ) : EReal) := by
      ext y; congr 1; ring
    rw [hneg_eq, innerLimitingSubdiff_smul_of_nonneg hpos hf_neg_lip] at hg_w
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.1 hg_w
    exact ⟨w 1 - w 0, v, hpos, hα_le, rfl, Or.inr hv⟩

/-- **Directional normal cone multiplier rule at infinity for constraint systems**:
for `S = {x ∈ Ω | (∀ i ∈ I, g i x ≤ 0) ∧ (∀ j ∈ J, h j x = 0)}` with `Ω` locally closed, `g i`,
`h j`, and `-h j` lower semicontinuous, and `g i` and `h j` directionally Lipschitz at infinity
in unit direction `u`, under the directional limiting constraint qualification at infinity
(`LCQ_u^∞`), every directional normal at infinity to `S` in direction `u` admits nonnegative
multipliers combining directional limiting subgradients at infinity of `g i` and `h j` or `-h j`
with a directional normal at infinity to `Ω`. -/
theorem innerDirInfNormalCone_constraintSet_subset
    {Ω : Set H} (hΩ : IsLocallyClosed Ω) (I : Finset ι) (J : Finset κ)
    {g : ι → H → ℝ} {h : κ → H → ℝ} {u : H} (hu : ‖u‖ = 1)
    (hg_lsc : ∀ i ∈ I, LowerSemicontinuous (fun x ↦ (g i x : EReal)))
    (hg_lip : ∀ i ∈ I, IsDirLipschitzAtInf (g i) u)
    (hh_lsc : ∀ j ∈ J, LowerSemicontinuous (fun x ↦ (h j x : EReal)))
    (hh_lip : ∀ j ∈ J, IsDirLipschitzAtInf (h j) u)
    (hh_neg_lsc : ∀ j ∈ J, LowerSemicontinuous (fun x ↦ (-h j x : EReal)))
    (hqual : ∀ (lam : ι → ℝ) (mu : κ → ℝ) (v : ι → H) (w : κ → H) (d : H),
      (∀ i ∈ I, 0 ≤ lam i ∧ v i ∈ innerDirInfLimitingSubdiff (fun x ↦ (g i x : EReal)) u) →
      (∀ j ∈ J, 0 ≤ mu j ∧
        w j ∈ innerDirInfLimitingSubdiff (fun x ↦ (h j x : EReal)) u ∪
          innerDirInfLimitingSubdiff (fun x ↦ (-h j x : EReal)) u) →
      d ∈ innerDirInfNormalCone Ω u →
      (∑ i ∈ I, lam i • v i) + (∑ j ∈ J, mu j • w j) + d = 0 →
      (∀ i ∈ I, lam i = 0) ∧ (∀ j ∈ J, mu j = 0)) :
    innerDirInfNormalCone {x ∈ Ω | (∀ i ∈ I, g i x ≤ 0) ∧ (∀ j ∈ J, h j x = 0)} u ⊆
      {ξ : H | ∃ (lam : ι → ℝ) (mu : κ → ℝ) (v : ι → H) (w : κ → H) (d : H),
        (∀ i ∈ I, 0 ≤ lam i ∧ v i ∈ innerDirInfLimitingSubdiff (fun x ↦ (g i x : EReal)) u) ∧
        (∀ j ∈ J, 0 ≤ mu j ∧
          w j ∈ innerDirInfLimitingSubdiff (fun x ↦ (h j x : EReal)) u ∪
            innerDirInfLimitingSubdiff (fun x ↦ (-h j x : EReal)) u) ∧
        d ∈ innerDirInfNormalCone Ω u ∧
        ξ = (∑ i ∈ I, lam i • v i) + (∑ j ∈ J, mu j • w j) + d} := by
  classical
  let S : Set H := {x ∈ Ω | (∀ i ∈ I, g i x ≤ 0) ∧ (∀ j ∈ J, h j x = 0)}
  by_cases huΩ : u ∈ asymptoticCone ℝ Ω
  · have hzeroΩ : (0 : H) ∈ innerDirInfNormalCone Ω u :=
      zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu huΩ
    let K : Finset (ι ⊕ κ) := I.disjSum J
    let φ : ι ⊕ κ → H → ℝ := fun r x ↦ match r with
      | Sum.inl i => g i x | Sum.inr j => |h j x|
    let C : Set H := {x : H | ∀ r ∈ K, φ r x ≤ 0}
    have hmemI : ∀ i ∈ I, Sum.inl i ∈ K := fun i hi ↦ Finset.mem_disjSum.2 (Or.inl ⟨i, hi, rfl⟩)
    have hmemJ : ∀ j ∈ J, Sum.inr j ∈ K := fun j hj ↦ Finset.mem_disjSum.2 (Or.inr ⟨j, hj, rfl⟩)
    have hsplit : ∀ (μ : ι ⊕ κ → ℝ) (v : ι ⊕ κ → H),
        (∑ r ∈ K, μ r • v r) =
          (∑ i ∈ I, μ (Sum.inl i) • v (Sum.inl i)) +
            (∑ j ∈ J, μ (Sum.inr j) • v (Sum.inr j)) := fun μ v ↦ by
      dsimp [K]; rw [Finset.sum_disjSum]
    have hS_eq : S = C ∩ Ω := by
      ext x; simp only [S, C, K, Set.mem_ofPred_eq, mem_inter_iff, Finset.mem_disjSum]
      refine ⟨fun ⟨hxΩ, hg_le, hh_eq⟩ ↦ ⟨fun r hr ↦ ?_, hxΩ⟩,
        fun ⟨hC, hxΩ⟩ ↦ ⟨hxΩ, fun i hi ↦ hC _ (Or.inl ⟨i, hi, rfl⟩), fun j hj ↦ ?_⟩⟩
      · rcases hr with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · exact hg_le i hi
        · exact abs_nonpos_iff.2 (hh_eq j hj)
      · exact abs_nonpos_iff.1 (hC (Sum.inr j) (Or.inr ⟨j, hj, rfl⟩))
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · have hI_empty : I = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi ↦ by
        have hm := hmemI i hi; rw [hK_empty] at hm; exact Finset.notMem_empty _ hm
      have hJ_empty : J = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun j hj ↦ by
        have hm := hmemJ j hj; rw [hK_empty] at hm; exact Finset.notMem_empty _ hm
      intro ξ hξ; change ξ ∈ innerDirInfNormalCone S u at hξ
      have hC_univ : C = Set.univ := by ext x; simp [C, hK_empty]
      rw [hS_eq, hC_univ, univ_inter] at hξ
      exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, ξ, by simp [hI_empty, hJ_empty, hξ]⟩
    · have : Nonempty K := ⟨⟨hK_ne.choose, hK_ne.choose_spec⟩⟩
      have hφ_lsc : ∀ r ∈ K, LowerSemicontinuous (fun x ↦ (φ r x : EReal)) := fun r hr ↦ by
        rcases Finset.mem_disjSum.1 hr with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · exact hg_lsc i hi
        · rw [lowerSemicontinuous_iff_isClosed_preimage]
          intro a
          have heq : (fun x : H ↦ (φ (Sum.inr j) x : EReal)) ⁻¹' Set.Iic a =
              ((fun x : H ↦ (h j x : EReal)) ⁻¹' Set.Iic a) ∩
                ((fun x : H ↦ (-h j x : EReal)) ⁻¹' Set.Iic a) := by
            ext x
            simp only [φ, Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
            have hmax : ((|h j x| : ℝ) : EReal) = max (h j x : EReal) ((-h j x : ℝ) : EReal) := by
              rcases le_total 0 (h j x) with hnn | hnp
              · rw [abs_of_nonneg hnn, max_eq_left]
                exact EReal.coe_le_coe_iff.2 (by linarith)
              · rw [abs_of_nonpos hnp, max_eq_right]
                exact EReal.coe_le_coe_iff.2 (by linarith)
            change ((|h j x| : ℝ) : EReal) ≤ a ↔ _
            rw [hmax, max_le_iff, ← EReal.coe_neg]
          rw [heq]
          exact ((hh_lsc j hj).isClosed_preimage a).inter ((hh_neg_lsc j hj).isClosed_preimage a)
      have hφ_lip : ∀ r ∈ K, IsDirLipschitzAtInf (φ r) u := fun r hr ↦ by
        rcases Finset.mem_disjSum.1 hr with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · exact hg_lip i hi
        · obtain ⟨L, hL, R, hR, δ, hδ, hlip⟩ := hh_lip j hj
          exact ⟨L, hL, R, hR, δ, hδ, fun a ha b hb ↦
            (abs_abs_sub_abs_le_abs_sub (h j a) (h j b)).trans (hlip a ha b hb)⟩
      have hC_cl : IsClosed C := by
        have heq : C = ⋂ r ∈ K, {x : H | (φ r x : EReal) ≤ (0 : EReal)} := by ext x; simp [C]
        rw [heq]; exact isClosed_biInter fun r hr ↦ (hφ_lsc r hr).isClosed_preimage (0 : EReal)
      have hC_sub : innerDirInfNormalCone C u ⊆
          {η : H | ∃ (lam : ι → ℝ) (mu : κ → ℝ) (v : ι → H) (w : κ → H),
            (∀ i ∈ I, 0 ≤ lam i ∧
              v i ∈ innerDirInfLimitingSubdiff (fun x ↦ (g i x : EReal)) u) ∧
            (∀ j ∈ J, 0 ≤ mu j ∧
              w j ∈ innerDirInfLimitingSubdiff (fun x ↦ (h j x : EReal)) u ∪
                innerDirInfLimitingSubdiff (fun x ↦ (-h j x : EReal)) u) ∧
            η = (∑ i ∈ I, lam i • v i) + (∑ j ∈ J, mu j • w j)} := by
        intro η hη; rw [innerDirInfNormalCone_def] at hη
        obtain ⟨x₀, ξ₀, hξ₀_fre, hx₀_dir, hξ₀_lim⟩ := hη
        have hlip_raw : ∀ r : K,
            ∃ L > (0 : ℝ), ∃ R > (0 : ℝ), ∃ δ > (0 : ℝ),
              ∀ a ∈ dirInfNhds R δ u, ∀ b ∈ dirInfNhds R δ u,
                |(match r.val with | Sum.inl i => g i a | Sum.inr j => h j a) -
                 (match r.val with | Sum.inl i => g i b | Sum.inr j => h j b)| ≤
                  L * ‖a - b‖ := by
          rintro ⟨rval, hr⟩
          cases rval with
          | inl i =>
            exact isDirLipschitzAtInf_iff.1 (hg_lip i (by
              rcases Finset.mem_disjSum.1 hr with ⟨i', hi', h0⟩ | ⟨_, _, h0⟩
              · cases h0; exact hi'
              · cases h0))
          | inr j =>
            exact isDirLipschitzAtInf_iff.1 (hh_lip j (by
              rcases Finset.mem_disjSum.1 hr with ⟨_, _, h0⟩ | ⟨j', hj', h0⟩
              · cases h0
              · cases h0; exact hj'))
        choose Lr hLr Rr hRr δr hδr hlip_r using hlip_raw
        let r₀ : K := ⟨hK_ne.choose, hK_ne.choose_spec⟩
        let R₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty Rr
        let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δr
        have hR₀_pos : 0 < R₀ := (hRr r₀).trans_le (Finset.le_sup' Rr (Finset.mem_univ r₀))
        have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun r _ ↦ hδr r
        have hnhds_sub : ∀ r : K, dirInfNhds R₀ δ₀ u ⊆ dirInfNhds (Rr r) (δr r) u := fun r ↦
          dirInfNhds_mono (Finset.le_sup' Rr (Finset.mem_univ r))
            (Finset.inf'_le δr (Finset.mem_univ r))
        have hlip_φ : ∀ r : K, ∀ a ∈ dirInfNhds R₀ δ₀ u, ∀ b ∈ dirInfNhds R₀ δ₀ u,
            |φ r.val a - φ r.val b| ≤ Lr r * ‖a - b‖ := fun r a ha b hb ↦ by
          rcases r with ⟨rval, hr⟩
          cases rval with
          | inl i =>
            exact hlip_r ⟨Sum.inl i, hr⟩ a (hnhds_sub _ ha) b (hnhds_sub _ hb)
          | inr j =>
            exact (abs_abs_sub_abs_le_abs_sub (h j a) (h j b)).trans
              (hlip_r ⟨Sum.inr j, hr⟩ a (hnhds_sub _ ha) b (hnhds_sub _ hb))
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
          ((dirTendstoAtInf_iff_forall_dirInfNhds hu).1 hx₀_dir (R₀ + 1) (δ₀ / 2)
            (by positivity) (half_pos hδ₀_pos))
        let x : ℕ → H := fun k ↦ x₀ (k + N₀); let ξ : ℕ → H := fun k ↦ ξ₀ (k + N₀)
        have hx_dir : dirTendstoAtInf x u :=
          dirTendstoAtInf_subseq hx₀_dir (tendsto_add_atTop_nat N₀)
        have hξ_lim : Tendsto ξ atTop (𝓝 η) := hξ₀_lim.comp (tendsto_add_atTop_nat N₀)
        have hx_int : ∀ k : ℕ, x k ∈ interior (dirInfNhds R₀ δ₀ u) := fun k ↦
          mem_dirInfNhds_interior_of_lt hR₀_pos.le (by linarith) (half_lt_self hδ₀_pos) hu
            (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
        choose z c₀ hz_int hz_dist hc₀_pos hz_lmin using fun k : ℕ ↦
          penalty_approx_step K hK_ne hLr hlip_φ (hx_int k) (hξ₀_fre (k + N₀)) (inv_nat_pos k)
        have hz_dir : dirTendstoAtInf z u :=
          dirTendstoAtInf_of_sub_tendsto_zero hx_dir
            (squeeze_zero (fun _ ↦ norm_nonneg _) hz_dist tendsto_inv_nat)
        have hφ_loc : ∀ (k : ℕ) (r : K), IsLocallyLipschitzAt (φ r.val) (z k) := fun k r ↦
          ⟨Lr r, (hLr r).le, dirInfNhds R₀ δ₀ u, mem_interior_iff_mem_nhds.1 (hz_int k),
            fun a ha b hb ↦ hlip_φ r a ha b hb⟩
        choose μ₀ gs₀ hμ₀_nn hgs₀_mem hξ_approx₀ using fun k : ℕ ↦
          localMin_penalty_subdiff K hK_ne (hc₀_pos k) (inv_nat_pos k) (hφ_loc k) (hz_lmin k)
        have hh_lip_nhd : ∀ (j : κ) (hj : j ∈ J), ∀ a ∈ dirInfNhds R₀ δ₀ u,
            ∀ b ∈ dirInfNhds R₀ δ₀ u, |h j a - h j b| ≤ Lr ⟨Sum.inr j, hmemJ j hj⟩ * ‖a - b‖ :=
          fun j hj a ha b hb ↦ hlip_r ⟨Sum.inr j, hmemJ j hj⟩ a (hnhds_sub _ ha) b (hnhds_sub _ hb)
        have hh_neg_lip_nhd : ∀ (j : κ) (hj : j ∈ J), ∀ a ∈ dirInfNhds R₀ δ₀ u,
            ∀ b ∈ dirInfNhds R₀ δ₀ u, |-h j a - -h j b| ≤ Lr ⟨Sum.inr j, hmemJ j hj⟩ * ‖a - b‖ :=
          fun j hj a ha b hb ↦ by
            rw [show -h j a - -h j b = -(h j a - h j b) by ring, abs_neg]
            exact hh_lip_nhd j hj a ha b hb
        have hh_loc : ∀ (k : ℕ) (j : J), IsLocallyLipschitzAt (h j.val) (z k) := fun k j ↦
          ⟨Lr ⟨Sum.inr j.val, hmemJ j.val j.property⟩,
              (hLr ⟨Sum.inr j.val, hmemJ j.val j.property⟩).le,
            dirInfNhds R₀ δ₀ u, mem_interior_iff_mem_nhds.1 (hz_int k), hh_lip_nhd j.val j.property⟩
        choose αJ vJ hαJ_nn _ hgs₀_eq hvJ_mem using fun (k : ℕ) (j : J) ↦
          abs_subdiff_branch (hh_loc k j) (hgs₀_mem k (Sum.inr j.val) (hmemJ j.val j.property))
        let μ : ℕ → ι ⊕ κ → ℝ := fun k r ↦ match r with
          | Sum.inl i => μ₀ k (Sum.inl i)
          | Sum.inr j => if hj : j ∈ J then μ₀ k (Sum.inr j) * αJ k ⟨j, hj⟩ else 0
        let gs : ℕ → ι ⊕ κ → H := fun k r ↦ match r with
          | Sum.inl i => gs₀ k (Sum.inl i)
          | Sum.inr j => if hj : j ∈ J then vJ k ⟨j, hj⟩ else 0
        have hμ_nn : ∀ (k : ℕ), ∀ r ∈ K, 0 ≤ μ k r := fun k r hr ↦ by
          rcases Finset.mem_disjSum.1 hr with ⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩
          · exact hμ₀_nn k (Sum.inl i) hr
          · simp only [μ, hj, ↓reduceDIte]
            exact mul_nonneg (hμ₀_nn k (Sum.inr j) hr) (hαJ_nn k ⟨j, hj⟩)
        have hgs_eq_smul : ∀ (k : ℕ), ∀ r ∈ K, μ k r • gs k r = μ₀ k r • gs₀ k r :=
          fun k r hr ↦ by
            rcases Finset.mem_disjSum.1 hr with ⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩
            · rfl
            · simp only [μ, gs, hj, ↓reduceDIte, mul_smul, ← hgs₀_eq k ⟨j, hj⟩]
        have hξ_approx : ∀ (k : ℕ), ‖ξ k - ∑ r ∈ K, μ k r • gs k r‖ ≤
            2 * ((1 : ℝ) / ((k : ℝ) + 1)) := fun k ↦ by
          have heq : (∑ r ∈ K, μ k r • gs k r) = ∑ r ∈ K, μ₀ k r • gs₀ k r :=
            Finset.sum_congr rfl fun r hr ↦ hgs_eq_smul k r hr
          rw [heq]; exact hξ_approx₀ k
        have hgsI_mem : ∀ (k : ℕ) (i : ι), i ∈ I →
            gs k (Sum.inl i) ∈ innerLimitingSubdiff (fun y ↦ (g i y : EReal)) (z k) :=
          fun k i hi ↦ hgs₀_mem k (Sum.inl i) (hmemI i hi)
        have hgs_union : ∀ (k : ℕ) (j : κ), j ∈ J →
            gs k (Sum.inr j) ∈ innerLimitingSubdiff (fun y ↦ (h j y : EReal)) (z k) ∪
              innerLimitingSubdiff (fun y ↦ (-h j y : EReal)) (z k) := fun k j hj ↦ by
          simp only [gs, hj, ↓reduceDIte]; exact hvJ_mem k ⟨j, hj⟩
        have hg_bnd : ∀ (k : ℕ) (r : K), gs k r.val ∈ Metric.closedBall (0 : H) (Lr r) :=
          fun k r ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            rcases Finset.mem_disjSum.1 r.property with ⟨i, hi, hri⟩ | ⟨j, hj, hrj⟩
            · have hi' : gs k r.val = gs k (Sum.inl i) := by rw [← hri]
              rw [hi']
              have hlip_i : ∀ a ∈ dirInfNhds R₀ δ₀ u, ∀ b ∈ dirInfNhds R₀ δ₀ u,
                  |g i a - g i b| ≤ Lr r * ‖a - b‖ := fun a ha b hb ↦ by
                have h1 := hlip_φ r a ha b hb; simpa [φ, ← hri] using h1
              exact norm_le_of_mem_innerLimitingSubdiff_lipschitzOn (hLr r).le
                (mem_interior_iff_mem_nhds.1 (hz_int k)) hlip_i (hgsI_mem k i hi)
            · have hj' : gs k r.val = gs k (Sum.inr j) := by rw [← hrj]
              rw [hj']
              have hLr_eq : Lr ⟨Sum.inr j, hmemJ j hj⟩ = Lr r := by congr 1; exact Subtype.ext hrj
              rcases hgs_union k j hj with hpos | hneg
              · rw [← hLr_eq]
                exact norm_le_of_mem_innerLimitingSubdiff_lipschitzOn (hLr _).le
                  (mem_interior_iff_mem_nhds.1 (hz_int k)) (hh_lip_nhd j hj) hpos
              · rw [← hLr_eq]
                exact norm_le_of_mem_innerLimitingSubdiff_lipschitzOn (hLr _).le
                  (mem_interior_iff_mem_nhds.1 (hz_int k)) (hh_neg_lip_nhd j hj) hneg
        have happrox_lim : Tendsto (fun k ↦ ∑ r ∈ K, μ k r • gs k r) atTop (𝓝 η) := by
          rw [tendsto_iff_dist_tendsto_zero]
          refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
            (by simpa [mul_zero] using
              (tendsto_inv_nat.const_mul 2).add (tendsto_iff_dist_tendsto_zero.1 hξ_lim))
          calc dist (∑ r ∈ K, μ k r • gs k r) η
              ≤ dist (∑ r ∈ K, μ k r • gs k r) (ξ k) + dist (ξ k) η := dist_triangle _ _ _
            _ = ‖ξ k - ∑ r ∈ K, μ k r • gs k r‖ + dist (ξ k) η := by rw [dist_comm, dist_eq_norm]
            _ ≤ 2 * ((k : ℝ) + 1)⁻¹ + dist (ξ k) η := by
                have h1 := hξ_approx k; rw [one_div] at h1; linarith
        let M : ℕ → ℝ := fun k ↦ ∑ r ∈ K, μ k r
        have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ Finset.sum_nonneg fun r hr ↦ hμ_nn k r hr
        have hsub_memI : ∀ {φ_sub : ℕ → ℕ} {g_lim : K → H}, StrictMono φ_sub →
            (∀ r : K, Tendsto (fun k ↦ gs (φ_sub k) r.val) atTop (𝓝 (g_lim r))) →
            ∀ i (hi : i ∈ I), g_lim ⟨Sum.inl i, hmemI i hi⟩ ∈
              innerDirInfLimitingSubdiff (fun x ↦ (g i x : EReal)) u := by
          intro φ_sub g_lim hφ_mono hg_lim_tend i hi
          rw [innerDirInfLimitingSubdiff_eq_limsup_limiting]
          exact ⟨fun k ↦ z (φ_sub k), fun k ↦ gs (φ_sub k) (Sum.inl i),
            fun k ↦ hgsI_mem (φ_sub k) i hi,
            dirTendstoAtInf_subseq hz_dir hφ_mono.tendsto_atTop,
            hg_lim_tend ⟨Sum.inl i, hmemI i hi⟩⟩
        have hsub_memJ : ∀ {φ_sub : ℕ → ℕ} {g_lim : K → H}, StrictMono φ_sub →
            (∀ r : K, Tendsto (fun k ↦ gs (φ_sub k) r.val) atTop (𝓝 (g_lim r))) →
            ∀ j (hj : j ∈ J), g_lim ⟨Sum.inr j, hmemJ j hj⟩ ∈
              innerDirInfLimitingSubdiff (fun x ↦ (h j x : EReal)) u ∪
                innerDirInfLimitingSubdiff (fun x ↦ (-h j x : EReal)) u := by
          intro φ_sub g_lim hφ_mono hg_lim_tend j hj
          let posSet : Set ℕ := {k | gs (φ_sub k) (Sum.inr j) ∈
            innerLimitingSubdiff (fun y ↦ (h j y : EReal)) (z (φ_sub k))}
          by_cases hpos_inf : posSet.Infinite
          · left
            have hex_ge : ∀ N : ℕ, ∃ k ≥ N, k ∈ posSet := fun N ↦ by
              by_contra hnone; push Not at hnone
              exact hpos_inf ((Finset.finite_toSet (Finset.range N)).subset fun k hk ↦
                Finset.mem_range.2 (lt_of_not_ge fun hge ↦ hnone k hge hk))
            choose step hstep_ge hstep_mem using hex_ge
            let χ : ℕ → ℕ := Nat.rec (step 0) fun _ pk ↦ step (pk + 1)
            have hχ_mono : StrictMono χ := strictMono_nat_of_lt_succ fun m ↦
              Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hstep_ge (χ m + 1))
            have hχ_mem : ∀ m : ℕ, χ m ∈ posSet := fun m ↦ by
              cases m with
              | zero => exact hstep_mem 0
              | succ m => exact hstep_mem (χ m + 1)
            have hχ_tend : Tendsto χ atTop atTop := hχ_mono.tendsto_atTop
            rw [innerDirInfLimitingSubdiff_eq_limsup_limiting]
            exact ⟨fun k ↦ z (φ_sub (χ k)), fun k ↦ gs (φ_sub (χ k)) (Sum.inr j),
              fun k ↦ hχ_mem k,
              dirTendstoAtInf_subseq hz_dir (hφ_mono.comp hχ_mono).tendsto_atTop,
              (hg_lim_tend ⟨Sum.inr j, hmemJ j hj⟩).comp hχ_tend⟩
          · right
            obtain ⟨K₀, hK₀⟩ := Set.not_infinite.1 hpos_inf |> Set.Finite.bddAbove
            have hneg_ev : ∀ k ≥ K₀ + 1, gs (φ_sub k) (Sum.inr j) ∈
                innerLimitingSubdiff (fun y ↦ (-h j y : EReal)) (z (φ_sub k)) := fun k hk ↦ by
              rcases hgs_union (φ_sub k) j hj with hpos | hneg
              · exfalso
                have hk_le := hK₀ (show k ∈ posSet from hpos)
                omega
              · exact hneg
            rw [innerDirInfLimitingSubdiff_eq_limsup_limiting]
            exact ⟨fun k ↦ z (φ_sub (k + (K₀ + 1))),
              fun k ↦ gs (φ_sub (k + (K₀ + 1))) (Sum.inr j),
              fun k ↦ hneg_ev (k + (K₀ + 1)) (Nat.le_add_left _ _),
              dirTendstoAtInf_subseq hz_dir (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat _)),
              (hg_lim_tend ⟨Sum.inr j, hmemJ j hj⟩).comp (tendsto_add_atTop_nat _)⟩
        by_cases hM_bdd : ∃ C : ℝ, ∀ k, M k ≤ C
        · obtain ⟨C, hC⟩ := hM_bdd
          obtain ⟨μ_lim, g_lim, ψ, hψ_mono, hμ_lim_b, _, hg_lim_tend, hsum_lim⟩ :=
            subseq_compact_pair K (fun k r hr ↦ ⟨hμ_nn k r hr,
              (Finset.single_le_sum (fun j hj ↦ hμ_nn k j hj) hr).trans
                ((hC k).trans (le_max_left C 0))⟩) hg_bnd
          refine ⟨fun i ↦ if hi : i ∈ I then μ_lim ⟨Sum.inl i, hmemI i hi⟩ else 0,
            fun j ↦ if hj : j ∈ J then μ_lim ⟨Sum.inr j, hmemJ j hj⟩ else 0,
            fun i ↦ if hi : i ∈ I then g_lim ⟨Sum.inl i, hmemI i hi⟩ else 0,
            fun j ↦ if hj : j ∈ J then g_lim ⟨Sum.inr j, hmemJ j hj⟩ else 0,
            fun i hi ↦ ⟨by simp only [hi, ↓reduceDIte]; exact (hμ_lim_b ⟨Sum.inl i, hmemI i hi⟩).1,
              by simp only [hi, ↓reduceDIte]; exact hsub_memI hψ_mono hg_lim_tend i hi⟩,
            fun j hj ↦ ⟨by simp only [hj, ↓reduceDIte]; exact (hμ_lim_b ⟨Sum.inr j, hmemJ j hj⟩).1,
              by simp only [hj, ↓reduceDIte]; exact hsub_memJ hψ_mono hg_lim_tend j hj⟩, ?_⟩
          rw [tendsto_nhds_unique (happrox_lim.comp hψ_mono.tendsto_atTop) hsum_lim]
          have h1 : (∑ r : K, μ_lim r • g_lim r) =
              ∑ r ∈ K, (if hr : r ∈ K then μ_lim ⟨r, hr⟩ else 0) •
                (if hr : r ∈ K then g_lim ⟨r, hr⟩ else 0) :=
            (Finset.sum_congr rfl fun r _ ↦ by simp).trans (Finset.sum_coe_sort K _)
          rw [h1, hsplit]
          congr 1
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, hmemI i hi]
          · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj, hmemJ j hj]
        · exfalso
          obtain ⟨θ, hθ_mono, hθ_ge1, hθ_inv_lim⟩ := unbounded_subseq_ge_one hM_nn hM_bdd
          let μ' : ℕ → ι ⊕ κ → ℝ := fun k r ↦ (M (θ k))⁻¹ * μ (θ k) r
          have hM_pos : ∀ k, 0 < M (θ k) := fun k ↦ lt_of_lt_of_le zero_lt_one (hθ_ge1 k)
          have hμ'_nn : ∀ k, ∀ r ∈ K, 0 ≤ μ' k r := fun k r hr ↦
            mul_nonneg (inv_nonneg.2 (hM_pos k).le) (hμ_nn (θ k) r hr)
          have hμ'_sum1 : ∀ k, ∑ r ∈ K, μ' k r = 1 := fun k ↦ by
            dsimp [μ']; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ (hM_pos k).ne'
          obtain ⟨μ_lim, g_lim, ψ, hψ_mono, hμ_lim_b, hμ_lim_tend, hg_lim_tend, hsum_lim⟩ :=
            subseq_compact_pair K (fun k r hr ↦ ⟨hμ'_nn k r hr,
              (Finset.single_le_sum (fun j hj ↦ hμ'_nn k j hj) hr).trans_eq (hμ'_sum1 k)⟩)
              (fun k r ↦ hg_bnd (θ k) r)
          have hscaled_zero :
              Tendsto (fun k ↦ ∑ r ∈ K, μ' (ψ k) r • gs (θ (ψ k)) r) atTop (𝓝 0) := by
            have heq : (fun k ↦ ∑ r ∈ K, μ' (ψ k) r • gs (θ (ψ k)) r) =
                fun k ↦ (M (θ (ψ k)))⁻¹ • (∑ r ∈ K, μ (θ (ψ k)) r • gs (θ (ψ k)) r) :=
              funext fun k ↦ by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun r _ ↦ by dsimp [μ']; rw [mul_smul]
            rw [heq]; simpa [zero_smul] using (hθ_inv_lim.comp hψ_mono.tendsto_atTop).smul
              ((happrox_lim.comp hθ_mono.tendsto_atTop).comp hψ_mono.tendsto_atTop)
          have hqual_inst := hqual
            (fun i ↦ if hi : i ∈ I then μ_lim ⟨Sum.inl i, hmemI i hi⟩ else 0)
            (fun j ↦ if hj : j ∈ J then μ_lim ⟨Sum.inr j, hmemJ j hj⟩ else 0)
            (fun i ↦ if hi : i ∈ I then g_lim ⟨Sum.inl i, hmemI i hi⟩ else 0)
            (fun j ↦ if hj : j ∈ J then g_lim ⟨Sum.inr j, hmemJ j hj⟩ else 0)
            0
            (fun i hi ↦ ⟨by simp only [hi, ↓reduceDIte]; exact (hμ_lim_b ⟨Sum.inl i, hmemI i hi⟩).1,
              by simp only [hi, ↓reduceDIte]
                 exact hsub_memI (hθ_mono.comp hψ_mono) hg_lim_tend i hi⟩)
            (fun j hj ↦ ⟨by simp only [hj, ↓reduceDIte]; exact (hμ_lim_b ⟨Sum.inr j, hmemJ j hj⟩).1,
              by simp only [hj, ↓reduceDIte]
                 exact hsub_memJ (hθ_mono.comp hψ_mono) hg_lim_tend j hj⟩)
            hzeroΩ
            (by
              have h1 : (∑ i ∈ I, (if hi : i ∈ I then μ_lim ⟨Sum.inl i, hmemI i hi⟩ else 0) •
                    (if hi : i ∈ I then g_lim ⟨Sum.inl i, hmemI i hi⟩ else 0)) +
                  (∑ j ∈ J, (if hj : j ∈ J then μ_lim ⟨Sum.inr j, hmemJ j hj⟩ else 0) •
                    (if hj : j ∈ J then g_lim ⟨Sum.inr j, hmemJ j hj⟩ else 0)) =
                  ∑ r : K, μ_lim r • g_lim r := by
                have h2 : (∑ r : K, μ_lim r • g_lim r) =
                    ∑ r ∈ K, (if hr : r ∈ K then μ_lim ⟨r, hr⟩ else 0) •
                      (if hr : r ∈ K then g_lim ⟨r, hr⟩ else 0) :=
                  (Finset.sum_congr rfl fun r _ ↦ by simp).trans (Finset.sum_coe_sort K _)
                rw [h2, hsplit]; congr 1
                · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, hmemI i hi]
                · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj, hmemJ j hj]
              rw [add_zero, h1, tendsto_nhds_unique hsum_lim hscaled_zero])
          have hsum_μ_one : ∑ r : K, μ_lim r = 1 := by
            have h1 : Tendsto (fun k ↦ ∑ r : K, μ' (ψ k) r.val) atTop (𝓝 (∑ r : K, μ_lim r)) :=
              tendsto_finset_sum_nhds Finset.univ fun r _ ↦ hμ_lim_tend r
            have h2 : (fun k ↦ ∑ r : K, μ' (ψ k) r.val) = fun _ ↦ (1 : ℝ) :=
              funext fun k ↦ (Finset.sum_coe_sort K (fun r ↦ μ' (ψ k) r)).trans (hμ'_sum1 (ψ k))
            rw [h2] at h1; exact tendsto_nhds_unique h1 tendsto_const_nhds
          have hsum_μ_zero : ∑ r : K, μ_lim r = 0 := by
            have h1 : (∑ r : K, μ_lim r) =
                (∑ i ∈ I, if hi : i ∈ I then μ_lim ⟨Sum.inl i, hmemI i hi⟩ else 0) +
                  (∑ j ∈ J, if hj : j ∈ J then μ_lim ⟨Sum.inr j, hmemJ j hj⟩ else 0) := by
              have hL : (∑ r : K, μ_lim r) =
                  ∑ r : K, (if hr : r.val ∈ K then μ_lim ⟨r.val, hr⟩ else 0) :=
                Finset.sum_congr rfl fun r _ ↦ by simp [r.property]
              have hR : (∑ r : K, (if hr : r.val ∈ K then μ_lim ⟨r.val, hr⟩ else 0)) =
                  ∑ r ∈ K, (if hr : r ∈ K then μ_lim ⟨r, hr⟩ else 0) :=
                Finset.sum_coe_sort K (fun r ↦ if hr : r ∈ K then μ_lim ⟨r, hr⟩ else 0)
              rw [hL, hR]
              dsimp [K]
              rw [Finset.sum_disjSum]
              congr 1
              · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, Finset.mem_disjSum]
              · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj, Finset.mem_disjSum]
            rw [h1, Finset.sum_eq_zero hqual_inst.1, Finset.sum_eq_zero hqual_inst.2, add_zero]
          linarith
      have hinter_qual : innerDirInfNormalCone C u ∩ (-innerDirInfNormalCone Ω u) ⊆ {0} := by
        rintro z ⟨hzC, hzΩ⟩; rw [Set.mem_neg] at hzΩ
        obtain ⟨lam, mu, v, w, hlam, hmu, rfl⟩ := hC_sub hzC
        have hq := hqual lam mu v w (-((∑ i ∈ I, lam i • v i) + (∑ j ∈ J, mu j • w j)))
          hlam hmu hzΩ (add_neg_cancel _)
        rw [mem_singleton_iff,
          Finset.sum_eq_zero fun i hi ↦ by rw [hq.1 i hi, zero_smul],
          Finset.sum_eq_zero fun j hj ↦ by rw [hq.2 j hj, zero_smul], add_zero]
      have hΩ_loc : ∀ x ∈ C ∩ Ω, ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall x r) := by
        rintro x ⟨_, hxΩ⟩
        have hloc := hΩ.isLocallyClosedAt hxΩ
        rw [isLocallyClosedAt_iff_exists_eq_inter_closure_of_hasBasis
          Metric.nhds_basis_closedBall] at hloc
        obtain ⟨r, hr, h_eq⟩ := hloc
        refine ⟨r, hr, ?_⟩
        rw [Set.inter_comm, h_eq]
        exact Metric.isClosed_closedBall.inter isClosed_closure
      intro ξ hξ; change ξ ∈ innerDirInfNormalCone S u at hξ; rw [hS_eq] at hξ
      obtain ⟨η, hηC, d, hdΩ, rfl⟩ := Set.mem_add.1
        (innerDirInfNormalCone_inter_subset_of_isLocallyClosed
          (fun _ _ ↦ ⟨1, zero_lt_one, hC_cl.inter Metric.isClosed_closedBall⟩)
          hΩ_loc hu hinter_qual hξ)
      obtain ⟨lam, mu, v, w, hlam, hmu, rfl⟩ := hC_sub hηC
      exact ⟨lam, mu, v, w, d, hlam, hmu, hdΩ, rfl⟩
  · have hnotS : u ∉ asymptoticCone ℝ S := fun huS ↦ by
      have hS_eq' : S = Ω ∩ {x | (∀ i ∈ I, g i x ≤ 0) ∧ (∀ j ∈ J, h j x = 0)} := by
        ext x; simp only [S, Set.mem_ofPred_eq, mem_inter_iff]
      rw [hS_eq'] at huS; exact huΩ (asymptoticCone_inter_subset Ω _ huS).1
    rw [innerDirInfNormalCone_eq_empty_of_notMem_asymptoticCone hu hnotS]; exact empty_subset _

end ConstraintSystem

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`: for the constraint set
`S = {x ∈ ℝ³ | x 0 ≤ x 1 ∧ x 2 = 0}` (`Ω = Set.univ`, `g 0 x = x 0 - x 1`, `h 0 x = x 2`)
in direction `u = (√2)⁻¹ • (1, 1, 0)`, both `I` and `J` are nonempty, all hypotheses of
`innerDirInfNormalCone_constraintSet_subset` (including single-multiplier `LCQ_u^∞`) hold
jointly, and `innerDirInfNormalCone S u` contains the nonzero normal vector `(1, -1, 0)`. -/
theorem exists_nontrivial_innerDirInfNormalCone_constraintSet :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3)))
      (I : Finset (Fin 1)) (J : Finset (Fin 1))
      (g : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ)
      (h : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ)
      (u : EuclideanSpace ℝ (Fin 3))
      (ξ : EuclideanSpace ℝ (Fin 3)),
      I.Nonempty ∧ J.Nonempty ∧ IsLocallyClosed Ω ∧ ‖u‖ = 1 ∧
      (∀ i ∈ I, LowerSemicontinuous (fun x ↦ (g i x : EReal))) ∧
      (∀ i ∈ I, IsDirLipschitzAtInf (g i) u) ∧
      (∀ j ∈ J, LowerSemicontinuous (fun x ↦ (h j x : EReal))) ∧
      (∀ j ∈ J, IsDirLipschitzAtInf (h j) u) ∧
      (∀ j ∈ J, LowerSemicontinuous (fun x ↦ (-h j x : EReal))) ∧
      (∀ (lam : Fin 1 → ℝ) (mu : Fin 1 → ℝ)
        (v : Fin 1 → EuclideanSpace ℝ (Fin 3))
        (w : Fin 1 → EuclideanSpace ℝ (Fin 3))
        (d : EuclideanSpace ℝ (Fin 3)),
        (∀ i ∈ I, 0 ≤ lam i ∧ v i ∈ innerDirInfLimitingSubdiff (fun x ↦ (g i x : EReal)) u) →
        (∀ j ∈ J, 0 ≤ mu j ∧
          w j ∈ innerDirInfLimitingSubdiff (fun x ↦ (h j x : EReal)) u ∪
            innerDirInfLimitingSubdiff (fun x ↦ (-h j x : EReal)) u) →
        d ∈ innerDirInfNormalCone Ω u →
        (∑ i ∈ I, lam i • v i) + (∑ j ∈ J, mu j • w j) + d = 0 →
        (∀ i ∈ I, lam i = 0) ∧ (∀ j ∈ J, mu j = 0)) ∧
      ξ ∈ innerDirInfNormalCone {x ∈ Ω | (∀ i ∈ I, g i x ≤ 0) ∧ (∀ j ∈ J, h j x = 0)} u ∧
      ξ ≠ 0 := by
  let u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  have hu₀_norm : ‖u₀‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), PiLp.norm_sq_eq_of_L2,
      Real.sq_sqrt zero_le_two]
    simp [u₀, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  let u : EuclideanSpace ℝ (Fin 3) := (Real.sqrt 2)⁻¹ • u₀
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), hu₀_norm,
      inv_mul_cancel₀ (Real.sqrt_pos.2 zero_lt_two).ne']
  let w₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
  let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    have hc : w₀ 0 = (0 : EuclideanSpace ℝ (Fin 3)) 0 := by rw [h0]
    simp [w₀] at hc
  let g : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ x ↦ x 0 - x 1
  let h : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ x ↦ x 2
  have hg_inner : ∀ x : EuclideanSpace ℝ (Fin 3), g 0 x = -⟪-w₀, x - 0⟫_ℝ := fun x ↦ by
    rw [sub_zero, inner_neg_left, neg_neg, PiLp.inner_apply, Fin.sum_univ_three]
    simp [g, w₀, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hh_inner : ∀ x : EuclideanSpace ℝ (Fin 3), h 0 x = -⟪-e₂, x - 0⟫_ℝ := fun x ↦ by
    rw [sub_zero, inner_neg_left, neg_neg, PiLp.inner_apply, Fin.sum_univ_three]
    simp [h, e₂]
  have hh_neg_inner : ∀ x : EuclideanSpace ℝ (Fin 3), -h 0 x = -⟪e₂, x - 0⟫_ℝ := fun x ↦ by
    rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_three]; simp [h, e₂]
  have hg_lip : IsDirLipschitzAtInf (g 0) u := by
    refine ⟨2, zero_lt_two, 1, zero_lt_one, 1, zero_lt_one, fun a _ b _ ↦ ?_⟩
    have h0 := PiLp.norm_apply_le (a - b) 0; have h1 := PiLp.norm_apply_le (a - b) 1
    simp only [Real.norm_eq_abs, PiLp.sub_apply] at h0 h1
    calc |g 0 a - g 0 b| = |(a 0 - b 0) - (a 1 - b 1)| := by dsimp [g]; ring_nf
      _ ≤ |a 0 - b 0| + |a 1 - b 1| := abs_sub _ _
      _ ≤ 2 * ‖a - b‖ := by linarith
  have hh_lip : IsDirLipschitzAtInf (h 0) u := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun a _ b _ ↦ ?_⟩
    have h2 := PiLp.norm_apply_le (a - b) 2
    simpa [h, Real.norm_eq_abs, PiLp.sub_apply] using h2
  have hsub_single : ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)),
      (∀ x, f x = -⟪-q, x - 0⟫_ℝ) →
      innerDirInfLimitingSubdiff (fun x ↦ (f x : EReal)) u ⊆ {q} := by
    intro f q hfq v hv
    rw [innerDirInfLimitingSubdiff_eq_limsup_limiting] at hv; rw [mem_singleton_iff]
    obtain ⟨x, vs, hvs, _, hv_lim⟩ := hv
    have hconst : vs = fun _ ↦ q := funext fun k ↦ by
      have hk := hvs k
      have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (f y : EReal)) =
          fun y ↦ (-⟪-q, y - 0⟫_ℝ : EReal) := funext fun y ↦ by rw [hfq y, EReal.coe_neg]
      rw [heq] at hk
      simpa [neg_neg] using innerLimitingSubdiff_neg_inner_sub_subset (-q) 0 (x k) hk
    rw [hconst] at hv_lim; exact tendsto_nhds_unique hv_lim tendsto_const_nhds
  have hg_subdiff := hsub_single (g 0) w₀ hg_inner
  have hh_subdiff := hsub_single (h 0) e₂ hh_inner
  have hh_neg_subdiff := hsub_single (fun x ↦ -h 0 x) (-e₂) (fun x ↦ by simpa using hh_neg_inner x)
  refine ⟨Set.univ, {0}, {0}, g, h, u, w₀, ⟨0, Finset.mem_singleton_self 0⟩,
    ⟨0, Finset.mem_singleton_self 0⟩, isClosed_univ.isLocallyClosed, hu,
    fun i hi ↦ by
      rw [Finset.mem_singleton.1 hi]
      exact (continuous_coe_real_ereal.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).sub
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1))).lowerSemicontinuous,
    fun i hi ↦ by rw [Finset.mem_singleton.1 hi]; exact hg_lip,
    fun j hj ↦ by
      rw [Finset.mem_singleton.1 hj]
      exact (continuous_coe_real_ereal.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)).lowerSemicontinuous,
    fun j hj ↦ by rw [Finset.mem_singleton.1 hj]; exact hh_lip,
    fun j hj ↦ by
      rw [Finset.mem_singleton.1 hj]
      exact (continuous_coe_real_ereal.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).neg).lowerSemicontinuous,
    fun lam mu v w d hv hw hd hsum ↦ ?_, ?_, hw₀_ne⟩
  · simp only [Finset.sum_singleton] at hsum
    rw [innerDirInfNormalCone_univ hu, mem_singleton_iff] at hd
    have hv0 := mem_singleton_iff.1 (hg_subdiff (hv 0 (Finset.mem_singleton_self 0)).2)
    have hw0_cases : w 0 = e₂ ∨ w 0 = -e₂ := by
      rcases (hw 0 (Finset.mem_singleton_self 0)).2 with h1 | h1
      · exact Or.inl (mem_singleton_iff.1 (hh_subdiff h1))
      · exact Or.inr (mem_singleton_iff.1 (hh_neg_subdiff h1))
    rw [hv0, hd, add_zero] at hsum
    have hc0 : (lam 0 • w₀ + mu 0 • w 0) 0 = 0 := by rw [hsum]; simp
    have hc2 : (lam 0 • w₀ + mu 0 • w 0) 2 = 0 := by rw [hsum]; simp
    rcases hw0_cases with hwe | hwe <;> rw [hwe] at hc0 hc2
    · have hlam0 : lam 0 = 0 := by
        simpa [w₀, e₂, PiLp.add_apply, PiLp.smul_apply] using hc0
      have hmu0 : mu 0 = 0 := by
        simpa [w₀, e₂, PiLp.add_apply, PiLp.smul_apply] using hc2
      exact ⟨fun i hi ↦ by rw [Finset.mem_singleton.1 hi]; exact hlam0,
        fun j hj ↦ by rw [Finset.mem_singleton.1 hj]; exact hmu0⟩
    · have hlam0 : lam 0 = 0 := by
        simpa [w₀, e₂, PiLp.add_apply, PiLp.smul_apply] using hc0
      have hmu0 : mu 0 = 0 := by
        have : -mu 0 = 0 := by simpa [w₀, e₂, PiLp.add_apply, PiLp.smul_apply] using hc2
        linarith
      exact ⟨fun i hi ↦ by rw [Finset.mem_singleton.1 hi]; exact hlam0,
        fun j hj ↦ by rw [Finset.mem_singleton.1 hj]; exact hmu0⟩
  · rw [innerDirInfNormalCone_def]
    refine ⟨fun k : ℕ ↦ ((k : ℝ) + 1) • u, fun _ ↦ w₀, fun k ↦ ?_, ⟨?_, ?_⟩, tendsto_const_nhds⟩
    · rw [mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨?_, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
      · simp [g, h, u, u₀, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · simp only [Set.mem_ofPred_eq, mem_univ, true_and, Finset.mem_singleton, forall_eq] at hy
        have hinner : ⟪w₀, y - ((k : ℝ) + 1) • u⟫_ℝ = y 0 - y 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp [w₀, u, u₀, PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]
        dsimp only at hinner ⊢; rw [hinner]
        have hy_le : y 0 - y 1 ≤ 0 := by dsimp [g] at hy; linarith [hy.1]
        linarith [mul_nonneg hε.le (norm_nonneg (y - ((k : ℝ) + 1) • u))]
    · refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]; linarith
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one, smul_smul,
        inv_mul_cancel₀ (by positivity), one_smul]

end Witnesses

end VariationalAnalysis
