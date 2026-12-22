module

public import PaperLib.Analysis.NormedSpace.Opial

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Opial and Uniform Opial Properties on `ℓ^p` Sequence Spaces

This module establishes Opial's property (`NormedSpace.HasOpial`), the uniform Opial property
(`NormedSpace.HasUniformOpial`), and the liminf uniform Opial property
(`NormedSpace.HasUniformOpialLiminf`) on sequence spaces `lp E p` for exponents `1 ≤ p < ∞` over
`𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), together with coordinate-convergence and finite-tail truncation
lemmas, concrete examples, and sharpness counterexamples.

## Main declarations

* `lp.tendsto_toWeakSpace_coord_of_tendsto_toWeakSpace`,
  `lp.tendsto_coord_of_tendsto_toWeakSpace`: weak convergence in `lp E p` (`1 ≤ p`) implies weak
  coordinate convergence in each fiber `E i` (and norm coordinate convergence in the scalar case
  `E := fun _ : ι ↦ 𝕜`).
* `lp.exists_finset_norm_sub_sum_single_lt`: finite-support norm approximation of elements of
  `lp E p` when `p ≠ ∞`.
* `lp.hasUniformOpialLiminf`, `lp.hasUniformOpial`, `lp.hasOpial`: for `1 ≤ p < ∞`, every scalar
  sequence space `lp (fun _ : ι ↦ 𝕜) p` satisfies the liminf uniform Opial property, hence the
  uniform Opial property and Opial's property.
* `lp.hasOpial_of_forall`: for `1 ≤ p < ∞`, any `ℓ^p`-direct sum `lp E p` of normed spaces `E i`
  each satisfying `NormedSpace.HasOpial 𝕜 (E i)` also satisfies `NormedSpace.HasOpial 𝕜 (lp E p)`.
* `lp.hasUniformOpialLiminf_lp_two_real`, `lp.hasOpial_lp_two_real`, `lp.hasOpial_lp_three_real`,
  `lp.hasOpial_lp_fin_two_lp_three_real`: concrete instantiations on scalar `ℓ²`, `ℓ³`, and the
  non-Hilbert `ℓ²`-direct sum `lp (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 3) 2`.
* `lp.not_hasOpial_lp_top`, `lp.not_hasUniformOpial_lp_top`,
  `lp.not_hasUniformOpialLiminf_lp_top`: failure of Opial's property and both uniform Opial
  properties on `lp (fun _ : ℕ ↦ 𝕜) ∞`, demonstrating sharpness of `p ≠ ∞`.

## References

* Tim Dalby, *$X^*$ with weak* uniform Kadec-Klee property has Property($K^*$)*,
  arXiv:2005.08493 (2020) (source licensed under CC0 1.0).
-/

public section

open Bornology Filter Metric Set
open scoped ENNReal Topology

namespace lp

/-! ### Weak-to-Coordinate Convergence and Finite Tail Truncation -/

section Helpers

/-- Weak convergence in `lp E p` (`1 ≤ p`) implies weak convergence in every coordinate fiber
`E i`. -/
theorem tendsto_toWeakSpace_coord_of_tendsto_toWeakSpace {𝕜 ι : Type*} {E : ι → Type*}
    [NormedField 𝕜] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : Type*} {l : Filter α} {u : α → lp E p} {x : lp E p}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 (lp E p) (u n)) l (𝓝 (toWeakSpace 𝕜 (lp E p) x)))
    (i : ι) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 (E i) (u n i)) l (𝓝 (toWeakSpace 𝕜 (E i) (x i))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro g
  simpa only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply] using
    hu (g.comp (lp.evalCLM 𝕜 E p i))

/-- Weak convergence in scalar `lp (fun _ : ι ↦ 𝕜) p` (`1 ≤ p`) implies coordinatewise
convergence in `𝕜`. -/
theorem tendsto_coord_of_tendsto_toWeakSpace {𝕜 ι : Type*} [NormedField 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {α : Type*} {l : Filter α}
    {u : α → lp (fun _ : ι ↦ 𝕜) p} {x : lp (fun _ : ι ↦ 𝕜) p}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) p) (u n)) l
      (𝓝 (toWeakSpace 𝕜 (lp (fun _ : ι ↦ 𝕜) p) x)))
    (i : ι) :
    Tendsto (fun n ↦ u n i) l (𝓝 (x i)) := by
  simpa only [lp.evalCLM_apply] using
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu)
      (lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p i)

/-- Every element `y : lp E p` with `1 ≤ p` and `p ≠ ∞` is approximated within any `η > 0` by a
finite sum of its single-coordinate vectors. -/
theorem exists_finset_norm_sub_sum_single_lt {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (y : lp E p) {η : ℝ} (hη : 0 < η) :
    ∃ s : Finset ι, ‖y - ∑ i ∈ s, lp.single p i (y i)‖ < η := by
  have hsum := Metric.tendsto_nhds.1 (lp.hasSum_single hp y) η hη
  obtain ⟨s, hs⟩ := eventually_atTop.1 hsum
  refine ⟨s, ?_⟩
  simpa only [dist_comm, dist_eq_norm] using hs s le_rfl

end Helpers

/-! ### Uniform Opial Property on Scalar `ℓ^p` Spaces (`1 ≤ p < ∞`) -/

section ScalarUniformOpial

/-- Every scalar sequence space `lp (fun _ : ι ↦ 𝕜) p` with `1 ≤ p < ∞` over `𝕜 ∈ {ℝ, ℂ}` has
the liminf uniform Opial property. -/
theorem hasUniformOpialLiminf {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    NormedSpace.HasUniformOpialLiminf 𝕜 (lp (fun _ : ι ↦ 𝕜) p) := by
  classical
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  have hp_inv_pos : 0 < 1 / p.toReal := one_div_pos.2 hp_pos
  refine ⟨fun c hc ↦ ?_⟩
  let ψ : ℝ → ℝ := fun t ↦ (max 0 (1 - 2 * t)) ^ p.toReal + (max 0 (c - 2 * t)) ^ p.toReal
  have hψ_cont : Continuous ψ :=
    ((continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))).rpow_const
      fun _ ↦ Or.inr hp_pos.le).add
      ((continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))).rpow_const
        fun _ ↦ Or.inr hp_pos.le)
  have hψ0 : ψ 0 = 1 + c ^ p.toReal := by
    simp [ψ, max_eq_right hc.le]
  have h1_lt : (1 : ℝ) < ψ 0 := by
    rw [hψ0]
    linarith [Real.rpow_pos_of_pos hc p.toReal]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.1
    (hψ_cont.continuousAt.tendsto (Metric.ball_mem_nhds (ψ 0) (sub_pos.2 h1_lt)))
  set η : ℝ := min (δ₀ / 2) (min (1 / 4) (c / 4))
  have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos) (lt_min (by norm_num) (by linarith))
  have hη_le1 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_lec : η ≤ c / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have h1_2η : 0 < 1 - 2 * η := by linarith
  have hc_2η : 0 < c - 2 * η := by linarith
  have hψ_η_gt : 1 < ψ η := by
    have hdist : η ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
    have hlt : dist (ψ η) (ψ 0) < ψ 0 - 1 := hδ₀ hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hψ_η_eq : ψ η = (1 - 2 * η) ^ p.toReal + (c - 2 * η) ^ p.toReal := by
    simp [ψ, max_eq_right h1_2η.le, max_eq_right hc_2η.le]
  set R : ℝ := ((1 - 2 * η) ^ p.toReal + (c - 2 * η) ^ p.toReal) ^ (1 / p.toReal)
  have hR_gt : 1 < R := Real.one_lt_rpow (hψ_η_eq ▸ hψ_η_gt) hp_inv_pos
  have hR_nonneg : 0 ≤ R := zero_le_one.trans hR_gt.le
  have hR_pow : R ^ p.toReal = (1 - 2 * η) ^ p.toReal + (c - 2 * η) ^ p.toReal := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  refine ⟨R - 1, sub_pos.2 hR_gt, fun u y hu_liminf hu_weak hy_norm ↦ ?_⟩
  have h1r : 1 + (R - 1) = R := by ring
  rw [h1r]
  obtain ⟨F, hF⟩ := exists_finset_norm_sub_sum_single_lt hp y (half_pos hη_pos)
  let yF : lp (fun _ : ι ↦ 𝕜) p := ∑ i ∈ F, lp.single p i (y i)
  let yTail : lp (fun _ : ι ↦ 𝕜) p := y - yF
  have hyTail : ‖yTail‖ < η / 2 := hF
  have hyF : c - η / 2 < ‖yF‖ := by
    have htri : ‖y‖ ≤ ‖yF‖ + ‖yTail‖ := by
      simpa [yTail, add_sub_cancel] using norm_add_le yF yTail
    linarith
  let uF : ℕ → lp (fun _ : ι ↦ 𝕜) p := fun n ↦ ∑ i ∈ F, lp.single p i (u n i)
  have huF_rpow : Tendsto (fun n ↦ ‖uF n‖ ^ p.toReal) atTop (𝓝 0) := by
    have hcoord (i : ι) : Tendsto (fun n ↦ ‖u n i‖ ^ p.toReal) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ u n i) atTop (𝓝 (0 : 𝕜)) := by
        simpa only [FunLike.coe_zero, Pi.zero_apply] using
          tendsto_coord_of_tendsto_toWeakSpace hu_weak i
      simpa [Real.zero_rpow hp_pos.ne'] using
        (h0.norm).rpow_const (Or.inr hp_pos.le)
    have hsum : ∀ S : Finset ι, Tendsto (fun n ↦ ∑ i ∈ S, ‖u n i‖ ^ p.toReal) atTop (𝓝 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        simpa only [Finset.sum_insert has, add_zero] using (hcoord a).add ih
    refine (hsum F).congr fun n ↦ ?_
    exact (lp.norm_sum_single hp_pos (fun i ↦ u n i) F).symm
  have huF_ev : ∀ᶠ n in atTop, ‖uF n‖ < η / 2 := by
    have hev := huF_rpow.eventually (gt_mem_nhds (Real.rpow_pos_of_pos (half_pos hη_pos) p.toReal))
    refine hev.mono fun n hn ↦ ?_
    rwa [← Real.rpow_lt_rpow_iff (norm_nonneg _) (half_pos hη_pos).le hp_pos]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu_weak.isBounded_range_of_toWeakSpace
  have hu_le (n : ℕ) : ‖u n‖ ≤ C := hC (u n) (mem_range_self n)
  have hu_bdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
    isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
  have hu_low : ∀ᶠ n in atTop, 1 - η / 2 < ‖u n‖ :=
    eventually_lt_of_lt_liminf (by linarith) hu_bdd
  have huy_low : ∀ᶠ n in atTop, R ≤ ‖u n + y‖ := by
    refine (huF_ev.and hu_low).mono fun n ⟨hnF, hn_low⟩ ↦ ?_
    let vF : lp (fun _ : ι ↦ 𝕜) p := ∑ i ∈ F, lp.single p i ((u n + y) i)
    have hvF_eq : vF = uF n + yF := by
      simp only [vF, uF, yF, ← Finset.sum_add_distrib, FunLike.coe_add, Pi.add_apply, lp.single_add]
    have hvF_norm : c - 2 * η ≤ ‖vF‖ := by
      have htri : ‖yF‖ ≤ ‖vF‖ + ‖uF n‖ := by
        have hsub : yF = vF - uF n := by rw [hvF_eq, add_sub_cancel_left]
        calc
          ‖yF‖ = ‖vF - uF n‖ := congrArg norm hsub
          _ ≤ ‖vF‖ + ‖uF n‖ := norm_sub_le vF (uF n)
      linarith
    let uTail : lp (fun _ : ι ↦ 𝕜) p := u n - uF n
    have huTail_norm : 1 - η < ‖uTail‖ := by
      have htri : ‖u n‖ ≤ ‖uTail‖ + ‖uF n‖ := by
        simpa [uTail, add_sub_cancel] using norm_add_le uTail (uF n)
      linarith
    have hvTail_eq : (u n + y) - vF = uTail + yTail := by
      dsimp only [uTail, yTail]
      rw [hvF_eq]
      abel
    have hvTail_norm : 1 - 2 * η ≤ ‖(u n + y) - vF‖ := by
      have htri : ‖uTail‖ ≤ ‖uTail + yTail‖ + ‖yTail‖ := by
        calc
          ‖uTail‖ = ‖(uTail + yTail) - yTail‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖uTail + yTail‖ + ‖yTail‖ := norm_sub_le _ _
      rw [hvTail_eq]
      linarith
    have hsplit : ‖u n + y‖ ^ p.toReal = ‖vF‖ ^ p.toReal + ‖(u n + y) - vF‖ ^ p.toReal := by
      have hcpl := lp.norm_compl_sum_single hp_pos (u n + y) F
      have hvf : ‖vF‖ ^ p.toReal = ∑ i ∈ F, ‖(u n + y) i‖ ^ p.toReal :=
        lp.norm_sum_single hp_pos (fun i ↦ (u n + y) i) F
      change ‖u n + y‖ ^ p.toReal = ‖vF‖ ^ p.toReal + ‖(u n + y) - vF‖ ^ p.toReal
      linarith
    have hrpow_le : R ^ p.toReal ≤ ‖u n + y‖ ^ p.toReal := by
      rw [hR_pow, hsplit, add_comm ((1 - 2 * η) ^ p.toReal)]
      exact add_le_add
        (Real.rpow_le_rpow hc_2η.le hvF_norm hp_pos.le)
        (Real.rpow_le_rpow h1_2η.le hvTail_norm hp_pos.le)
    rwa [← Real.rpow_le_rpow_iff hR_nonneg (norm_nonneg _) hp_pos]
  have huy_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n + y‖) :=
    isCoboundedUnder_ge_of_le atTop (x := C + ‖y‖) fun n ↦
      (norm_add_le (u n) y).trans (add_le_add (hu_le n) le_rfl)
  exact le_liminf_of_le huy_cobdd huy_low

/-- Every scalar sequence space `lp (fun _ : ι ↦ 𝕜) p` with `1 ≤ p < ∞` over `𝕜 ∈ {ℝ, ℂ}` has
the uniform Opial property. -/
theorem hasUniformOpial {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    NormedSpace.HasUniformOpial 𝕜 (lp (fun _ : ι ↦ 𝕜) p) :=
  have := hasUniformOpialLiminf (𝕜 := 𝕜) (ι := ι) hp
  NormedSpace.HasUniformOpialLiminf.toHasUniformOpial

/-- Every scalar sequence space `lp (fun _ : ι ↦ 𝕜) p` with `1 ≤ p < ∞` over `𝕜 ∈ {ℝ, ℂ}` has
Opial's property. -/
theorem hasOpial {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    NormedSpace.HasOpial 𝕜 (lp (fun _ : ι ↦ 𝕜) p) :=
  have := hasUniformOpial (𝕜 := 𝕜) (ι := ι) hp
  NormedSpace.HasUniformOpial.toHasOpial

end ScalarUniformOpial

/-! ### Opial's Property for `ℓ^p`-Direct Sums -/

section VectorDirectSumOpial

private lemma exists_subseq_tendsto_finset {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} (F : Finset ι) (x : ℕ → lp E p) (y : lp E p)
    {C : ℝ} (hx : ∀ n i, ‖x n i‖ ≤ C) (hxy : ∀ n i, ‖x n i + y i‖ ≤ C) :
    ∃ (τ : ℕ → ℕ) (c d : ι → ℝ), StrictMono τ ∧
      ∀ i ∈ F, (0 ≤ c i ∧ Tendsto (fun k ↦ ‖x (τ k) i‖) atTop (𝓝 (c i))) ∧
        (0 ≤ d i ∧ Tendsto (fun k ↦ ‖x (τ k) i + y i‖) atTop (𝓝 (d i))) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨id, fun _ ↦ 0, fun _ ↦ 0, strictMono_id, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a s has ih =>
    obtain ⟨τ₀, c₀, d₀, hτ₀, hlim₀⟩ := ih
    obtain ⟨a₁, ha₁_mem, σ₁, hσ₁_mono, hσ₁_lim⟩ := isCompact_Icc.tendsto_subseq
      (x := fun k ↦ ‖x (τ₀ k) a‖) fun k ↦ ⟨norm_nonneg _, hx (τ₀ k) a⟩
    obtain ⟨b₁, hb₁_mem, σ₂, hσ₂_mono, hσ₂_lim⟩ := isCompact_Icc.tendsto_subseq
      (x := fun k ↦ ‖x (τ₀ (σ₁ k)) a + y a‖) fun k ↦ ⟨norm_nonneg _, hxy (τ₀ (σ₁ k)) a⟩
    refine ⟨τ₀ ∘ σ₁ ∘ σ₂, Function.update c₀ a a₁, Function.update d₀ a b₁,
      hτ₀.comp (hσ₁_mono.comp hσ₂_mono), fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | his
    · simp only [Function.update_self]
      exact ⟨⟨ha₁_mem.1, hσ₁_lim.comp hσ₂_mono.tendsto_atTop⟩, ⟨hb₁_mem.1, hσ₂_lim⟩⟩
    · have hia : i ≠ a := fun h ↦ has (h ▸ his)
      simp only [Function.update_of_ne hia]
      obtain ⟨⟨hc₀, hlim_c⟩, ⟨hd₀, hlim_d⟩⟩ := hlim₀ i his
      exact ⟨⟨hc₀, hlim_c.comp (hσ₁_mono.comp hσ₂_mono).tendsto_atTop⟩,
        ⟨hd₀, hlim_d.comp (hσ₁_mono.comp hσ₂_mono).tendsto_atTop⟩⟩

/-- Every `ℓ^p`-direct sum `lp E p` (`1 ≤ p < ∞`) of normed spaces `E i` over `𝕜 ∈ {ℝ, ℂ}`, each
satisfying Opial's property, satisfies Opial's property. -/
theorem hasOpial_of_forall {𝕜 ι : Type*} {E : ι → Type*} [RCLike 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) [∀ i, NormedSpace.HasOpial 𝕜 (E i)] :
    NormedSpace.HasOpial 𝕜 (lp E p) := by
  classical
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine ⟨fun u y hu hy ↦ ?_⟩
  have hy_coord : ∃ i₀ : ι, y i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy (lp.ext (funext hall))
  obtain ⟨i₀, hi₀⟩ := hy_coord
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range_of_toWeakSpace
  set C : ℝ := max C₀ 0 + ‖y‖ + 1
  have hC_pos : 0 < C := by positivity
  have hu_le (n : ℕ) : ‖u n‖ ≤ C := by
    have h0 : ‖u n‖ ≤ C₀ := hC₀ (u n) (mem_range_self n)
    linarith [le_max_left C₀ 0, norm_nonneg y]
  have huy_le (n : ℕ) : ‖u n + y‖ ≤ C :=
    (norm_add_le (u n) y).trans
      (by linarith [hu_le n, le_max_left C₀ 0, hC₀ (u n) (mem_range_self n)])
  have hu_coord_le (n : ℕ) (i : ι) : ‖u n i‖ ≤ C :=
    (lp.norm_apply_le_norm hp_ne0 (u n) i).trans (hu_le n)
  have huy_coord_le (n : ℕ) (i : ι) : ‖u n i + y i‖ ≤ C :=
    (lp.norm_apply_le_norm hp_ne0 (u n + y) i).trans (huy_le n)
  set L : ℝ := liminf (fun n ↦ ‖u n‖) atTop
  set M : ℝ := liminf (fun n ↦ ‖u n + y‖) atTop
  have hL_nonneg : 0 ≤ L :=
    le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hu_le)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hM_nonneg : 0 ≤ M :=
    le_liminf_of_le (isCoboundedUnder_ge_of_le atTop huy_le)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
  obtain ⟨φ, hφ_lim, hφ_top⟩ := exists_seq_tendsto_liminf (f := (atTop : Filter ℕ))
    (u := fun n ↦ ‖u n + y‖) (isCoboundedUnder_ge_of_le atTop huy_le)
    (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
  obtain ⟨a₀, ha₀_mem, φ₁, hφ₁_mono, hφ₁_lim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun k ↦ ‖u (φ k) i₀‖) fun k ↦ ⟨norm_nonneg _, hu_coord_le (φ k) i₀⟩
  obtain ⟨b₀, hb₀_mem, φ₂, hφ₂_mono, hφ₂_lim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun k ↦ ‖u (φ (φ₁ k)) i₀ + y i₀‖) fun k ↦ ⟨norm_nonneg _, huy_coord_le (φ (φ₁ k)) i₀⟩
  let ψ : ℕ → ℕ := fun k ↦ φ (φ₁ (φ₂ k))
  have hψ_top : Tendsto ψ atTop atTop :=
    hφ_top.comp (hφ₁_mono.tendsto_atTop.comp hφ₂_mono.tendsto_atTop)
  have hψ_a₀ : Tendsto (fun k ↦ ‖u (ψ k) i₀‖) atTop (𝓝 a₀) :=
    hφ₁_lim.comp hφ₂_mono.tendsto_atTop
  have hψ_b₀ : Tendsto (fun k ↦ ‖u (ψ k) i₀ + y i₀‖) atTop (𝓝 b₀) := hφ₂_lim
  have hψ_weak_i₀ :
      Tendsto (fun k ↦ toWeakSpace 𝕜 (E i₀) (u (ψ k) i₀)) atTop (𝓝 (toWeakSpace 𝕜 (E i₀) 0)) :=
    tendsto_toWeakSpace_coord_of_tendsto_toWeakSpace (hu.comp hψ_top) i₀
  have ha₀_lt_b₀ : a₀ < b₀ := by
    have hlt := NormedSpace.HasOpial.liminf_lt_liminf_add hψ_weak_i₀ hi₀
    rwa [hψ_a₀.liminf_eq, hψ_b₀.liminf_eq] at hlt
  set δ : ℝ := b₀ ^ p.toReal - a₀ ^ p.toReal
  have hδ_pos : 0 < δ :=
    sub_pos.2 (Real.rpow_lt_rpow ha₀_mem.1 ha₀_lt_b₀ hp_pos)
  let g : ℝ → ℝ := fun t ↦ (max 0 t) ^ p.toReal
  have hg_cont : Continuous g :=
    (continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr hp_pos.le
  have hg_ucont : UniformContinuousOn g (Icc 0 C) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  obtain ⟨η, hη_pos, hη_ucont⟩ :=
    Metric.uniformContinuousOn_iff.1 hg_ucont (δ / 2) (half_pos hδ_pos)
  obtain ⟨F₀, hF₀⟩ := exists_finset_norm_sub_sum_single_lt hp y hη_pos
  let F : Finset ι := insert i₀ F₀
  have hi₀F : i₀ ∈ F := Finset.mem_insert_self i₀ F₀
  have hyTail_lt : ‖y - ∑ i ∈ F, lp.single p i (y i)‖ < η := by
    have hle_rpow : ‖y - ∑ i ∈ F, lp.single p i (y i)‖ ^ p.toReal ≤
        ‖y - ∑ i ∈ F₀, lp.single p i (y i)‖ ^ p.toReal := by
      rw [lp.norm_compl_sum_single hp_pos y F, lp.norm_compl_sum_single hp_pos y F₀]
      have hsum_le : ∑ i ∈ F₀, ‖y i‖ ^ p.toReal ≤ ∑ i ∈ F, ‖y i‖ ^ p.toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert i₀ F₀)
          fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      linarith
    have hle : ‖y - ∑ i ∈ F, lp.single p i (y i)‖ ≤ ‖y - ∑ i ∈ F₀, lp.single p i (y i)‖ :=
      (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp_pos).1 hle_rpow
    exact hle.trans_lt hF₀
  obtain ⟨σ, c, d, hσ_mono, hσ_lim⟩ := exists_subseq_tendsto_finset F (fun k ↦ u (ψ k)) y
    (fun k i ↦ hu_coord_le (ψ k) i) (fun k i ↦ huy_coord_le (ψ k) i)
  let τ : ℕ → ℕ := fun k ↦ ψ (σ k)
  have hτ_top : Tendsto τ atTop atTop := hψ_top.comp hσ_mono.tendsto_atTop
  have hci_le_di (i : ι) (hi : i ∈ F) : c i ≤ d i := by
    rcases eq_or_ne (y i) 0 with hyi | hyi
    · have h1 := (hσ_lim i hi).1.2
      have h2 := (hσ_lim i hi).2.2
      simp only [hyi, add_zero] at h2
      exact (tendsto_nhds_unique h1 h2).le
    · have hwi := tendsto_toWeakSpace_coord_of_tendsto_toWeakSpace (hu.comp hτ_top) i
      have hlt := NormedSpace.HasOpial.liminf_lt_liminf_add hwi hyi
      rw [(hσ_lim i hi).1.2.liminf_eq, (hσ_lim i hi).2.2.liminf_eq] at hlt
      exact hlt.le
  have hci₀ : c i₀ = a₀ := tendsto_nhds_unique (hσ_lim i₀ hi₀F).1.2
    (hψ_a₀.comp hσ_mono.tendsto_atTop)
  have hdi₀ : d i₀ = b₀ := tendsto_nhds_unique (hσ_lim i₀ hi₀F).2.2
    (hψ_b₀.comp hσ_mono.tendsto_atTop)
  have hδ_le_diff : δ ≤ ∑ i ∈ F, d i ^ p.toReal - ∑ i ∈ F, c i ^ p.toReal := by
    have hdiff_nonneg (i : ι) (hi : i ∈ F) : 0 ≤ d i ^ p.toReal - c i ^ p.toReal :=
      sub_nonneg.2 (Real.rpow_le_rpow (hσ_lim i hi).1.1 (hci_le_di i hi) hp_pos.le)
    have hsingle := Finset.single_le_sum hdiff_nonneg hi₀F
    rw [Finset.sum_sub_distrib, hci₀, hdi₀] at hsingle
    exact hsingle
  have h_ineq (k : ℕ) :
      ‖u (τ k)‖ ^ p.toReal ≤ ‖u (τ k) + y‖ ^ p.toReal -
        (∑ i ∈ F, ‖u (τ k) i + y i‖ ^ p.toReal - ∑ i ∈ F, ‖u (τ k) i‖ ^ p.toReal) + δ / 2 := by
    let Rk : ℝ := ‖u (τ k) - ∑ i ∈ F, lp.single p i (u (τ k) i)‖
    let Sk : ℝ := ‖(u (τ k) + y) - ∑ i ∈ F, lp.single p i ((u (τ k) + y) i)‖
    have hRk_mem : Rk ∈ Icc 0 C := by
      refine ⟨norm_nonneg _, ?_⟩
      have hrp : Rk ^ p.toReal ≤ C ^ p.toReal := by
        rw [lp.norm_compl_sum_single hp_pos (u (τ k)) F]
        have hsum_nn : 0 ≤ ∑ i ∈ F, ‖u (τ k) i‖ ^ p.toReal :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
        exact (sub_le_self _ hsum_nn).trans (Real.rpow_le_rpow (norm_nonneg _) (hu_le _) hp_pos.le)
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) hC_pos.le hp_pos).1 hrp
    have hSk_mem : Sk ∈ Icc 0 C := by
      refine ⟨norm_nonneg _, ?_⟩
      have hrp : Sk ^ p.toReal ≤ C ^ p.toReal := by
        rw [lp.norm_compl_sum_single hp_pos (u (τ k) + y) F]
        have hsum_nn : 0 ≤ ∑ i ∈ F, ‖u (τ k) i + y i‖ ^ p.toReal :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
        exact (sub_le_self _ hsum_nn).trans (Real.rpow_le_rpow (norm_nonneg _) (huy_le _) hp_pos.le)
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) hC_pos.le hp_pos).1 hrp
    have htail_diff : Rk ^ p.toReal - δ / 2 ≤ Sk ^ p.toReal := by
      rcases le_or_gt Rk Sk with hRS | hSR
      · have hle : Rk ^ p.toReal ≤ Sk ^ p.toReal :=
          Real.rpow_le_rpow hRk_mem.1 hRS hp_pos.le
        linarith
      · have hsub_eq : (u (τ k) - ∑ i ∈ F, lp.single p i (u (τ k) i)) -
            ((u (τ k) + y) - ∑ i ∈ F, lp.single p i ((u (τ k) + y) i)) =
            -(y - ∑ i ∈ F, lp.single p i (y i)) := by
          simp only [FunLike.coe_add, Pi.add_apply, lp.single_add, Finset.sum_add_distrib]
          abel
        have hdist_lt : dist Rk Sk < η := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hSR)]
          have htri : Rk - Sk ≤ ‖y - ∑ i ∈ F, lp.single p i (y i)‖ := by
            calc
              Rk - Sk ≤ ‖(u (τ k) - ∑ i ∈ F, lp.single p i (u (τ k) i)) -
                  ((u (τ k) + y) - ∑ i ∈ F, lp.single p i ((u (τ k) + y) i))‖ :=
                norm_sub_norm_le _ _
              _ = ‖-(y - ∑ i ∈ F, lp.single p i (y i))‖ := congrArg norm hsub_eq
              _ = ‖y - ∑ i ∈ F, lp.single p i (y i)‖ := norm_neg (f := _)
          exact htri.trans_lt hyTail_lt
        have hg_lt := hη_ucont Rk hRk_mem Sk hSk_mem hdist_lt
        rw [Real.dist_eq, abs_lt] at hg_lt
        simp only [g, max_eq_right hRk_mem.1, max_eq_right hSk_mem.1] at hg_lt
        linarith
    have h1 : Rk ^ p.toReal = ‖u (τ k)‖ ^ p.toReal - ∑ i ∈ F, ‖u (τ k) i‖ ^ p.toReal :=
      lp.norm_compl_sum_single hp_pos (u (τ k)) F
    have h2 : Sk ^ p.toReal = ‖u (τ k) + y‖ ^ p.toReal - ∑ i ∈ F, ‖u (τ k) i + y i‖ ^ p.toReal :=
      lp.norm_compl_sum_single hp_pos (u (τ k) + y) F
    linarith
  let rhs : ℕ → ℝ := fun k ↦ ‖u (τ k) + y‖ ^ p.toReal -
    (∑ i ∈ F, ‖u (τ k) i + y i‖ ^ p.toReal - ∑ i ∈ F, ‖u (τ k) i‖ ^ p.toReal) + δ / 2
  have hτ_norm_add : Tendsto (fun k ↦ ‖u (τ k) + y‖) atTop (𝓝 M) :=
    hφ_lim.comp (hφ₁_mono.tendsto_atTop.comp (hφ₂_mono.tendsto_atTop.comp hσ_mono.tendsto_atTop))
  have hfin_lim : ∀ (S : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ),
      (∀ i ∈ S, Tendsto (f i) atTop (𝓝 (a i))) →
      Tendsto (fun k ↦ ∑ i ∈ S, f i k) atTop (𝓝 (∑ i ∈ S, a i)) := by
    intro S f a hfa
    induction S using Finset.induction_on with
    | empty => simp
    | @insert b s hbs ih =>
      simp only [Finset.sum_insert hbs]
      exact (hfa b (Finset.mem_insert_self b s)).add
        (ih fun i hi ↦ hfa i (Finset.mem_insert_of_mem hi))
  have hrhs_lim : Tendsto rhs atTop
      (𝓝 (M ^ p.toReal - (∑ i ∈ F, d i ^ p.toReal - ∑ i ∈ F, c i ^ p.toReal) + δ / 2)) := by
    have hM_lim : Tendsto (fun k ↦ ‖u (τ k) + y‖ ^ p.toReal) atTop (𝓝 (M ^ p.toReal)) :=
      hτ_norm_add.rpow_const (Or.inr hp_pos.le)
    have hsum_d :
        Tendsto (fun k ↦ ∑ i ∈ F, ‖u (τ k) i + y i‖ ^ p.toReal) atTop
          (𝓝 (∑ i ∈ F, d i ^ p.toReal)) :=
      hfin_lim F _ _ fun i hi ↦ (hσ_lim i hi).2.2.rpow_const (Or.inr hp_pos.le)
    have hsum_c :
        Tendsto (fun k ↦ ∑ i ∈ F, ‖u (τ k) i‖ ^ p.toReal) atTop
          (𝓝 (∑ i ∈ F, c i ^ p.toReal)) :=
      hfin_lim F _ _ fun i hi ↦ (hσ_lim i hi).1.2.rpow_const (Or.inr hp_pos.le)
    exact (hM_lim.sub (hsum_d.sub hsum_c)).add tendsto_const_nhds
  have hg_mono : Monotone g := fun a b hab ↦
    Real.rpow_le_rpow (le_max_left _ _) (max_le_max_left 0 hab) hp_pos.le
  have hL_rpow_eq : L ^ p.toReal = liminf (fun n ↦ ‖u n‖ ^ p.toReal) atTop := by
    have hmap := hg_mono.map_liminf_of_continuousAt (fun n ↦ ‖u n‖) hg_cont.continuousAt
      (isCoboundedUnder_ge_of_le atTop hu_le) (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
    change max 0 L ^ p.toReal = liminf (fun n ↦ max 0 ‖u n‖ ^ p.toReal) atTop at hmap
    simpa only [g, Function.comp_def, max_eq_right (norm_nonneg _), max_eq_right hL_nonneg]
      using hmap
  have hu_rpow_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖u (τ k)‖ ^ p.toReal) :=
    isCoboundedUnder_ge_of_le atTop (x := C ^ p.toReal) fun k ↦
      Real.rpow_le_rpow (norm_nonneg _) (hu_le (τ k)) hp_pos.le
  have hu_rpow_bdd : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖u (τ k)‖ ^ p.toReal) :=
    isBoundedUnder_of ⟨0, fun k ↦ Real.rpow_nonneg (norm_nonneg _) _⟩
  have hL_le_rhs :
      L ^ p.toReal ≤ M ^ p.toReal - (∑ i ∈ F, d i ^ p.toReal - ∑ i ∈ F, c i ^ p.toReal) +
        δ / 2 := by
    calc
      L ^ p.toReal = liminf (fun n ↦ ‖u n‖ ^ p.toReal) atTop := hL_rpow_eq
      _ ≤ liminf (fun k ↦ ‖u (τ k)‖ ^ p.toReal) atTop :=
        hτ_top.liminf_le_liminf_comp hu_rpow_cobdd
          (isBoundedUnder_of ⟨0, fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _⟩)
      _ ≤ liminf rhs atTop :=
        liminf_le_liminf (Eventually.of_forall h_ineq) hu_rpow_bdd hrhs_lim.isCoboundedUnder_ge
      _ = M ^ p.toReal - (∑ i ∈ F, d i ^ p.toReal - ∑ i ∈ F, c i ^ p.toReal) + δ / 2 :=
        hrhs_lim.liminf_eq
  have hL_lt_M_rpow : L ^ p.toReal < M ^ p.toReal := by linarith
  exact lt_of_not_ge fun hML ↦
    hL_lt_M_rpow.not_ge (Real.rpow_le_rpow hM_nonneg hML hp_pos.le)

end VectorDirectSumOpial

/-! ### Examples and Sharpness Counterexamples -/

section Witnesses

local instance instFactOneLeThree : Fact (1 ≤ ((3 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The Hilbert sequence space `ℓ²(ℕ; ℝ)` satisfies the liminf uniform Opial property. -/
theorem hasUniformOpialLiminf_lp_two_real :
    NormedSpace.HasUniformOpialLiminf ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  hasUniformOpialLiminf ENNReal.ofNat_ne_top

/-- The Hilbert sequence space `ℓ²(ℕ; ℝ)` satisfies Opial's property. -/
theorem hasOpial_lp_two_real :
    NormedSpace.HasOpial ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  hasOpial ENNReal.ofNat_ne_top

/-- The non-Hilbert sequence space `ℓ³(ℕ; ℝ)` satisfies Opial's property. -/
theorem hasOpial_lp_three_real :
    NormedSpace.HasOpial ℝ (lp (fun _ : ℕ ↦ ℝ) ((3 : ℕ) : ℝ≥0∞)) :=
  hasOpial ENNReal.ofNat_ne_top

local instance instHasOpialLpThree :
    NormedSpace.HasOpial ℝ (lp (fun _ : ℕ ↦ ℝ) ((3 : ℕ) : ℝ≥0∞)) :=
  hasOpial_lp_three_real

/-- The `ℓ²`-direct sum of two copies of `ℓ³(ℕ; ℝ)` satisfies Opial's property. -/
theorem hasOpial_lp_fin_two_lp_three_real :
    NormedSpace.HasOpial ℝ (lp (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) ((3 : ℕ) : ℝ≥0∞)) 2) :=
  hasOpial_of_forall ENNReal.ofNat_ne_top

/-- **Failure of Opial's property on `ℓ^∞(ℕ; 𝕜)`**: the standard coordinate sequence
`u n = lp.single ∞ n 1` is weakly null and satisfies `‖u n‖ = 1` for every `n`, while shifting by
`y = lp.single ∞ 0 1 ≠ 0` gives `‖u n + y‖ = 1` for every `n ≥ 1`, so `liminf ‖u n‖ = 1 =
liminf ‖u n + y‖`. -/
theorem not_hasOpial_lp_top (𝕜 : Type*) [RCLike 𝕜] :
    ¬ NormedSpace.HasOpial 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  intro hop
  let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun n ↦ lp.single ∞ n (1 : 𝕜)
  let y : lp (fun _ : ℕ ↦ 𝕜) ∞ := lp.single ∞ 0 (1 : 𝕜)
  have hu_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) (u n)) atTop
      (𝓝 (toWeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro F
    let c : ℕ → 𝕜 := fun n ↦
      if F (u n) = 0 then 0 else ((‖F (u n)‖⁻¹ : ℝ) : 𝕜) * star (F (u n))
    have hc_norm (n : ℕ) : ‖c n‖ ≤ 1 := by
      by_cases h0 : F (u n) = 0
      · simp [c, h0]
      · simp only [c, h0, ↓reduceIte, norm_mul, RCLike.norm_ofReal, norm_star]
        rw [abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    have hc_mul (n : ℕ) : c n * F (u n) = ((‖F (u n)‖ : ℝ) : 𝕜) := by
      by_cases h0 : F (u n) = 0
      · simp [c, h0]
      · have hpos : 0 < ‖F (u n)‖ := norm_pos_iff.2 h0
        simp only [c, h0, ↓reduceIte, mul_assoc, RCLike.star_def, RCLike.conj_mul]
        rw [sq, ← mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ hpos.ne', RCLike.ofReal_one,
          one_mul]
    have hsumm : Summable (fun n : ℕ ↦ ‖F (u n)‖) := by
      refine summable_of_sum_le (c := ‖F‖) (fun _ ↦ norm_nonneg _) fun s ↦ ?_
      let v : lp (fun _ : ℕ ↦ 𝕜) ∞ := ∑ n ∈ s, c n • u n
      have hv_norm : ‖v‖ ≤ 1 := by
        refine lp.norm_le_of_forall_le zero_le_one fun m ↦ ?_
        have hvm : v m = if m ∈ s then c m else 0 := by
          simp only [v, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, u, lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq]
        rw [hvm]
        split_ifs
        · exact hc_norm m
        · simp
      have hFv : F v = ((∑ n ∈ s, ‖F (u n)‖ : ℝ) : 𝕜) := by
        simp [v, map_sum, map_smul, hc_mul]
      calc
        ∑ n ∈ s, ‖F (u n)‖ = RCLike.re (F v) := by rw [hFv, RCLike.ofReal_re]
        _ ≤ ‖F v‖ := RCLike.re_le_norm _
        _ ≤ ‖F‖ * ‖v‖ := F.le_opNorm v
        _ ≤ ‖F‖ := mul_le_of_le_one_right (norm_nonneg F) hv_norm
    have hnorm0 : Tendsto (fun n ↦ ‖F (u n)‖) atTop (𝓝 0) := hsumm.tendsto_atTop_zero
    simpa only [map_zero] using tendsto_zero_iff_norm_tendsto_zero.2 hnorm0
  have hy_ne : y ≠ 0 := by
    intro h0
    have h1 : (y 0 : 𝕜) = 0 := congrArg (fun z : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ z 0) h0
    simp [y] at h1
  have hu_norm (n : ℕ) : ‖u n‖ = 1 := by
    simp [u]
  have huy_norm (n : ℕ) (hn : 1 ≤ n) : ‖u n + y‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le zero_le_one fun m ↦ ?_
      have hn0 : n ≠ 0 := by omega
      by_cases hm0 : m = 0
      · subst hm0; simp [u, y, hn0.symm]
      · by_cases hmn : m = n
        · subst hmn; simp [u, y, hn0]
        · simp [u, y, hm0, hmn]
    · have h0 : (u n + y) 0 = 1 := by
        have hn0 : 0 ≠ n := by omega
        simp [u, y, hn0]
      simpa only [h0, norm_one] using lp.norm_apply_le_norm ENNReal.top_ne_zero (u n + y) 0
  have hlim_add : liminf (fun n ↦ ‖u n + y‖) atTop = 1 :=
    (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ (huy_norm n hn).symm⟩)).liminf_eq
  have hlt := hop.liminf_lt_liminf_add hu_weak hy_ne
  simp only [hu_norm, liminf_const] at hlt
  rw [hlim_add] at hlt
  exact lt_irrefl (1 : ℝ) hlt

/-- **Failure of the uniform Opial property on `ℓ^∞(ℕ; 𝕜)`**. -/
theorem not_hasUniformOpial_lp_top (𝕜 : Type*) [RCLike 𝕜] :
    ¬ NormedSpace.HasUniformOpial 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  fun h ↦ not_hasOpial_lp_top 𝕜 h.toHasOpial

/-- **Failure of the liminf uniform Opial property on `ℓ^∞(ℕ; 𝕜)`**. -/
theorem not_hasUniformOpialLiminf_lp_top (𝕜 : Type*) [RCLike 𝕜] :
    ¬ NormedSpace.HasUniformOpialLiminf 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  fun h ↦ not_hasUniformOpial_lp_top 𝕜 h.toHasUniformOpial

end Witnesses

end lp
