module

public import PaperLib.Probability.Concentration.FurediKomlosWalks
public import PaperLib.Probability.Concentration.TalagrandCorollaries
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Probability.RandomMatrix.EvenWalkNorm
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Füredi–Komlós Trace Moment and Expected Operator-Norm Bounds

This module builds on the deterministic closed-walk trace expansion in
`PaperLib.Probability.Concentration.FurediKomlos` and the sharpened walk-counting bound in
`PaperLib.Probability.Concentration.FurediKomlosWalks` to prove Füredi–Komlós even
trace-moment and expected Euclidean operator-norm bounds for symmetric random matrices built via
`Matrix.symmOfUpperTri` from independent centered bounded entries (`|X p| ≤ K`, `E[X p ^ 2] ≤ σ²`).

## Main declarations

* `ProbabilityTheory.integral_trace_pow_symmOfUpperTri_le`: even trace-moment upper bound
  `E[tr (W ^ (2 * k))] ≤ N * 4 ^ (2 * k) * (k + 1) * (4 * σ² * N + 128 * K² * k⁴) ^ k`.
* `ProbabilityTheory.integral_l2_opNorm_symmOfUpperTri_le`: expected operator-norm bound
  `E[‖W‖] ≤ 16 * σ * √N + 96 * K * (⌊log₂ N⌋ + 1)²`.

## References

* Pierfrancesco Dionigi, Dániel Keliger, *The effects of initial conditions on the accuracy of
  mean-field approximations of Markov processes on large random graphs*, arXiv:2506.12872 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator

/-! ### Expected Trace Moments and Expected Operator Norm for Symmetric Random Matrices -/

namespace ProbabilityTheory

section TraceMoments

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  have hboth :
      Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hint_a := hf a (Finset.mem_insert_self a s)
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert ha]; exact hint_a.add hint_s
      · simp_rw [Finset.sum_insert ha]; rw [integral_add hint_a hint_s, heq_s]
  exact hboth.2

private lemma iIndepFun.integral_prod_eq_prod_integral_fin {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*} [DecidableEq ι]
    {X : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hbd : ∀ i, ∃ C : ℝ, ∀ ω, |X i ω| ≤ C) :
    ∀ {m : ℕ} (f : Fin m → ι) (a : Fin m → ℕ),
      (∫ ω, (∏ t : Fin m, X (f t) ω ^ a t) ∂μ) =
        ∏ p ∈ Finset.univ.image f,
          ∫ ω, X p ω ^ (∑ t ∈ Finset.univ.filter (fun t ↦ f t = p), a t) ∂μ := by
  intro m f a
  let S := Finset.univ.image f
  have hS_prod : ∀ ω, (∏ t : Fin m, X (f t) ω ^ a t) =
      ∏ p ∈ S, X p ω ^ (∑ t ∈ Finset.univ.filter (fun t ↦ f t = p), a t) := fun ω ↦ by
    have hpart : (∏ t : Fin m, X (f t) ω ^ a t) =
        ∏ p ∈ S, ∏ t ∈ Finset.univ.filter (fun t ↦ f t = p), X (f t) ω ^ a t := by
      rw [← Finset.prod_biUnion (fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun t h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
      congr 1; ext t; simp [S]
    rw [hpart]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    calc ∏ t ∈ Finset.univ.filter (fun t ↦ f t = p), X (f t) ω ^ a t
        = ∏ t ∈ Finset.univ.filter (fun t ↦ f t = p), X p ω ^ a t :=
          Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
      _ = X p ω ^ (∑ t ∈ Finset.univ.filter (fun t ↦ f t = p), a t) := by
          simpa only [Finset.prod_const] using
            (Finset.prod_pow_eq_pow_sum
              (Finset.univ.filter fun t ↦ f t = p) a (X p ω))
  simp_rw [hS_prod]
  change (∫ ω, ∏ p ∈ S, X p ω ^ (∑ t ∈ Finset.univ.filter (fun t ↦ f t = p), a t) ∂μ) =
    ∏ p ∈ S, ∫ ω, X p ω ^ (∑ t ∈ Finset.univ.filter (fun t ↦ f t = p), a t) ∂μ
  let Y : S → Ω → ℝ := fun p ω ↦ X p.val ω ^ (∑ t ∈ Finset.univ.filter (fun t ↦ f t = p.val), a t)
  have hY_indep : iIndepFun Y μ := by
    have hcomp : iIndepFun (fun p : S ↦ X p.val) μ :=
      iIndepFun.precomp (ι' := S) (g := Subtype.val) Subtype.coe_injective hindep
    exact hcomp.comp (fun p x ↦ x ^ (∑ t ∈ Finset.univ.filter (fun t ↦ f t = p.val), a t))
      (fun _ ↦ measurable_id.pow_const _)
  have hY_int : ∀ p : S, Integrable (Y p) μ := fun p ↦ by
    obtain ⟨C, hC⟩ := hbd p.val
    refine (integrable_const (C ^ (∑ t ∈ Finset.univ.filter (fun t ↦ f t = p.val), a t))).mono'
      ((hmeas p.val).pow_const _).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) _
  have hprod := iIndepFun.integral_prod_eq_prod_integral hY_indep
    (fun p ↦ (hY_int p).aestronglyMeasurable)
  have hlhs : (∫ ω, ∏ p ∈ S, X p ω ^ (∑ t ∈ Finset.univ.filter (fun t ↦ f t = p), a t) ∂μ) =
      ∫ ω, (∏ p : S, Y p) ω ∂μ :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      rw [Finset.prod_apply]
      exact (Finset.prod_coe_sort S
        (fun p ↦ X p ω ^ (∑ t ∈ Finset.univ.filter (fun t ↦ f t = p), a t))).symm)
  have hrhs : (∏ p : S, ∫ ω, Y p ω ∂μ) =
      ∏ p ∈ S, ∫ ω, X p ω ^ (∑ t ∈ Finset.univ.filter (fun t ↦ f t = p), a t) ∂μ :=
    Finset.prod_coe_sort S
      (fun p ↦ ∫ ω, X p ω ^ (∑ t ∈ Finset.univ.filter (fun t ↦ f t = p), a t) ∂μ)
  exact hlhs.trans (hprod.trans hrhs)

private lemma sum_walkEdgeMult_eq {k N : ℕ} (hk : 1 ≤ k) (w : Fin (2 * k) → Fin N) :
    ∑ a ∈ walkEdges (toClosedWalk hk w), walkEdgeMult (toClosedWalk hk w) a = 2 * k := by
  classical
  simp_rw [walkEdgeMult_def, Finset.card_filter]; rw [Finset.sum_comm]
  trans ∑ _ : Fin (2 * k), 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hmem_t : s(toClosedWalk hk w t.castSucc, toClosedWalk hk w t.succ) ∈
        walkEdges (toClosedWalk hk w) :=
      (mem_walkEdges_iff (toClosedWalk hk w)).mpr ⟨t, rfl⟩
    rw [Finset.sum_ite_eq (walkEdges (toClosedWalk hk w))
      s(toClosedWalk hk w t.castSucc, toClosedWalk hk w t.succ) (fun _ ↦ (1 : ℕ))]
    simp only [hmem_t, ↓reduceIte]
  · simp

private lemma card_vertices_sub_one_le_card_walkEdges {k N : ℕ} (hk : 1 ≤ k)
    (w : Fin (2 * k) → Fin N) :
    (Finset.univ.image (toClosedWalk hk w)).card - 1 ≤
      (walkEdges (toClosedWalk hk w)).card := by
  classical
  let vis := Finset.univ.image (toClosedWalk hk w)
  let ft (x : Fin N) : Fin (2 * k + 1) :=
    if h : (Finset.univ.filter fun s : Fin (2 * k + 1) ↦ toClosedWalk hk w s = x).Nonempty then
      (Finset.univ.filter fun s : Fin (2 * k + 1) ↦ toClosedWalk hk w s = x).min' h
    else 0
  have hft_sp : ∀ x ∈ vis, toClosedWalk hk w (ft x) = x := fun x hx ↦ by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    have hne : (Finset.univ.filter fun s' : Fin (2 * k + 1) ↦
        toClosedWalk hk w s' = toClosedWalk hk w s).Nonempty :=
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    simpa [ft, hne] using (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hft_min : ∀ (x : Fin N) (s : Fin (2 * k + 1)), toClosedWalk hk w s = x → ft x ≤ s :=
    fun x s hs ↦ by
      let S := Finset.univ.filter fun s' : Fin (2 * k + 1) ↦ toClosedWalk hk w s' = x
      have hne : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      exact (by simpa [ft, S, hne] using
        Finset.min'_le S s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))
  have hft_pos : ∀ x ∈ vis.erase (toClosedWalk hk w 0), 0 < (ft x).val := fun x hx ↦ by
    obtain ⟨hne0, hxv⟩ := Finset.mem_erase.mp hx
    by_contra h0
    have hz : ft x = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
    exact hne0 ((hft_sp x hxv).symm.trans (hz ▸ rfl))
  let firstEdge (x : Fin N) : Sym2 (Fin N) :=
    if hx : x ∈ vis.erase (toClosedWalk hk w 0) then
      let s₀ : Fin (2 * k) := ⟨(ft x).val - 1, by
        have := (ft x).isLt; have := hft_pos x hx; omega⟩
      s(toClosedWalk hk w s₀.castSucc, toClosedWalk hk w s₀.succ)
    else s(toClosedWalk hk w 0, toClosedWalk hk w 0)
  have hmaps_fe : Set.MapsTo firstEdge
      ((vis.erase (toClosedWalk hk w 0) : Finset (Fin N)) : Set (Fin N))
      (walkEdges (toClosedWalk hk w) : Set (Sym2 (Fin N))) := by
    intro x hx
    have hx' : x ∈ vis.erase (toClosedWalk hk w 0) := hx
    simp only [firstEdge, hx', ↓reduceDIte, Finset.mem_coe, mem_walkEdges_iff]
    exact ⟨_, rfl⟩
  have hinj_fe : Set.InjOn firstEdge
      ((vis.erase (toClosedWalk hk w 0) : Finset (Fin N)) : Set (Fin N)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ vis.erase (toClosedWalk hk w 0) := hx₁
    have hx₂' : x₂ ∈ vis.erase (toClosedWalk hk w 0) := hx₂
    have hp₁ := hft_pos x₁ hx₁'
    have hp₂ := hft_pos x₂ hx₂'
    let s₁ : Fin (2 * k) := ⟨(ft x₁).val - 1, by have := (ft x₁).isLt; omega⟩
    let s₂ : Fin (2 * k) := ⟨(ft x₂).val - 1, by have := (ft x₂).isLt; omega⟩
    have hs₁_succ : toClosedWalk hk w s₁.succ = x₁ := by
      have : s₁.succ = ft x₁ := Fin.ext (by simp [s₁]; omega)
      rw [this]; exact hft_sp x₁ (Finset.mem_of_mem_erase hx₁')
    have hs₂_succ : toClosedWalk hk w s₂.succ = x₂ := by
      have : s₂.succ = ft x₂ := Fin.ext (by simp [s₂]; omega)
      rw [this]; exact hft_sp x₂ (Finset.mem_of_mem_erase hx₂')
    have hfe_eq : s(toClosedWalk hk w s₁.castSucc, x₁) =
        s(toClosedWalk hk w s₂.castSucc, x₂) := by
      have h1 : firstEdge x₁ = s(toClosedWalk hk w s₁.castSucc, x₁) := by
        dsimp only [firstEdge]
        simp only [hx₁', ↓reduceDIte]
        exact congrArg (s(toClosedWalk hk w s₁.castSucc, ·)) hs₁_succ
      have h2 : firstEdge x₂ = s(toClosedWalk hk w s₂.castSucc, x₂) := by
        dsimp only [firstEdge]
        simp only [hx₂', ↓reduceDIte]
        exact congrArg (s(toClosedWalk hk w s₂.castSucc, ·)) hs₂_succ
      rw [← h1, ← h2, heq]
    by_contra hne
    have hmem1 : x₁ ∈ s(toClosedWalk hk w s₂.castSucc, x₂) := by
      rw [← hfe_eq]; exact Sym2.mem_mk_right _ _
    have hmem2 : x₂ ∈ s(toClosedWalk hk w s₁.castSucc, x₁) := by
      rw [hfe_eq]; exact Sym2.mem_mk_right _ _
    rw [Sym2.mem_iff] at hmem1 hmem2
    have hpre1 : toClosedWalk hk w s₂.castSucc = x₁ := (hmem1.resolve_right hne).symm
    have hpre2 : toClosedWalk hk w s₁.castSucc = x₂ := (hmem2.resolve_right (Ne.symm hne)).symm
    have hlt1 : (ft x₁).val < (ft x₂).val := by
      have := hft_min x₁ s₂.castSucc hpre1
      change (ft x₁).val ≤ s₂.val at this; simp only [s₂] at this; omega
    have hlt2 : (ft x₂).val < (ft x₁).val := by
      have := hft_min x₂ s₁.castSucc hpre2
      change (ft x₂).val ≤ s₁.val at this; simp only [s₁] at this; omega
    omega
  have hcard_er : (vis.erase (toClosedWalk hk w 0)).card =
      (Finset.univ.image (toClosedWalk hk w)).card - 1 :=
    Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  rw [← hcard_er]
  exact Finset.card_le_card_of_injOn firstEdge hmaps_fe hinj_fe

private lemma card_closedWalks_of_mult_ge_two_le {k N v e : ℕ} (hk : 1 ≤ k) (hv1 : 1 ≤ v)
    (hvk : v ≤ k + 1) (hek : e ≤ k) :
    #(Finset.univ.filter fun w : Fin (2 * k) → Fin N ↦
      (∀ a ∈ walkEdges (toClosedWalk hk w), 2 ≤ walkEdgeMult (toClosedWalk hk w) a) ∧
      (Finset.univ.image (toClosedWalk hk w)).card = v ∧
      (walkEdges (toClosedWalk hk w)).card = e) ≤
    N ^ v * (4 ^ (2 * k) * (k + 1) ^ (4 * (e + 1 - v) + (2 * k - 2 * e))) := by
  classical
  let W_ve := Finset.univ.filter fun w : Fin (2 * k) → Fin N ↦
    (∀ a ∈ walkEdges (toClosedWalk hk w), 2 ≤ walkEdgeMult (toClosedWalk hk w) a) ∧
    (Finset.univ.image (toClosedWalk hk w)).card = v ∧
    (walkEdges (toClosedWalk hk w)).card = e
  by_cases hW_empty : W_ve = ∅
  · change W_ve.card ≤ _; rw [hW_empty]; simp
  obtain ⟨w₀, hw₀⟩ := Finset.ne_empty_iff_nonempty.mp hW_empty
  let ft (w : Fin (2 * k) → Fin N) (x : Fin N) : Fin (2 * k + 1) :=
    if h : (Finset.univ.filter fun s : Fin (2 * k + 1) ↦ toClosedWalk hk w s = x).Nonempty then
      (Finset.univ.filter fun s : Fin (2 * k + 1) ↦ toClosedWalk hk w s = x).min' h
    else 0
  have hft_spec : ∀ (w : Fin (2 * k) → Fin N) (x : Fin N),
      x ∈ Finset.univ.image (toClosedWalk hk w) → toClosedWalk hk w (ft w x) = x := by
    intro w x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    have hne : (Finset.univ.filter fun s' : Fin (2 * k + 1) ↦
        toClosedWalk hk w s' = toClosedWalk hk w s).Nonempty :=
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    simpa [ft, hne] using (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hft_le : ∀ (w : Fin (2 * k) → Fin N) (s : Fin (2 * k + 1)),
      ft w (toClosedWalk hk w s) ≤ s := by
    intro w s
    let S := Finset.univ.filter fun s' : Fin (2 * k + 1) ↦
      toClosedWalk hk w s' = toClosedWalk hk w s
    have hne : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact (by simpa [ft, S, hne] using
      Finset.min'_le S s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  let rank (w : Fin (2 * k) → Fin N) (x : Fin N) : ℕ :=
    #((Finset.univ.image (toClosedWalk hk w)).filter fun y ↦ ft w y < ft w x)
  have hrank_lt : ∀ (w : Fin (2 * k) → Fin N) (x : Fin N),
      x ∈ Finset.univ.image (toClosedWalk hk w) →
      rank w x < (Finset.univ.image (toClosedWalk hk w)).card := by
    intro w x hx
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
    have hmem : x ∈ (Finset.univ.image (toClosedWalk hk w)).filter fun y ↦ ft w y < ft w x := by
      rw [heq]; exact hx
    exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
  have hrank_inj : ∀ (w : Fin (2 * k) → Fin N),
      Set.InjOn (rank w) (Finset.univ.image (toClosedWalk hk w) : Set (Fin N)) := by
    intro w x₁ hx₁ x₂ hx₂ heq
    have hft_ne : ft w x₁ = ft w x₂ → x₁ = x₂ := fun hft ↦
      (hft_spec w x₁ hx₁).symm.trans (hft ▸ hft_spec w x₂ hx₂)
    by_contra hne
    rcases lt_or_gt_of_ne fun h ↦ hne (hft_ne h) with hlt | hgt
    · have hsub : (Finset.univ.image (toClosedWalk hk w)).filter (fun y ↦ ft w y < ft w x₁) ⊂
          (Finset.univ.image (toClosedWalk hk w)).filter (fun y ↦ ft w y < ft w x₂) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨fun y hy ↦ by simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.trans hlt⟩,
          fun heq_f ↦ by
            have hx₁_in : x₁ ∈ (Finset.univ.image (toClosedWalk hk w)).filter
                (fun y ↦ ft w y < ft w x₁) := by rw [heq_f]; exact Finset.mem_filter.mpr ⟨hx₁, hlt⟩
            exact lt_irrefl _ (Finset.mem_filter.mp hx₁_in).2⟩
      exact (Finset.card_lt_card hsub).ne heq
    · have hsub : (Finset.univ.image (toClosedWalk hk w)).filter (fun y ↦ ft w y < ft w x₂) ⊂
          (Finset.univ.image (toClosedWalk hk w)).filter (fun y ↦ ft w y < ft w x₁) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨fun y hy ↦ by simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.trans hgt⟩,
          fun heq_f ↦ by
            have hx₂_in : x₂ ∈ (Finset.univ.image (toClosedWalk hk w)).filter
                (fun y ↦ ft w y < ft w x₂) := by rw [heq_f]; exact Finset.mem_filter.mpr ⟨hx₂, hgt⟩
            exact lt_irrefl _ (Finset.mem_filter.mp hx₂_in).2⟩
      exact (Finset.card_lt_card hsub).ne heq.symm
  have hrank_surj : ∀ (w : Fin (2 * k) → Fin N)
      (_hv_eq : (Finset.univ.image (toClosedWalk hk w)).card = v) (i : Fin v),
      ∃ x ∈ Finset.univ.image (toClosedWalk hk w), rank w x = i.val := by
    intro w hv_eq i
    have himg : (Finset.univ.image (toClosedWalk hk w)).image (rank w) = Finset.range v := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro r hr
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
        rw [Finset.mem_range, ← hv_eq]
        exact hrank_lt w x hx
      · rw [Finset.card_image_of_injOn (hrank_inj w), hv_eq, Finset.card_range]
    have hi_mem : i.val ∈ (Finset.univ.image (toClosedWalk hk w)).image (rank w) := by
      rw [himg, Finset.mem_range]; exact i.isLt
    exact Finset.mem_image.mp hi_mem
  have hcanon : ∀ w ∈ W_ve, ∃ (φ : Fin v → Fin N)
      (w_can : {w' : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalkAllowLoops k v e w'}),
      ∀ s : Fin (2 * k + 1), toClosedWalk hk w s = φ (w_can.val s) := by
    intro w hw_mem
    obtain ⟨hmult, hv_eq, he_eq⟩ := (Finset.mem_filter.mp hw_mem).2
    let φ : Fin v → Fin N := fun i ↦
      if h : ∃ x ∈ Finset.univ.image (toClosedWalk hk w), rank w x = i.val then
        Classical.choose h
      else w ⟨0, by omega⟩
    have hφ_spec : ∀ i : Fin v,
        φ i ∈ Finset.univ.image (toClosedWalk hk w) ∧ rank w (φ i) = i.val := by
      intro i
      have hex := hrank_surj w hv_eq i
      dsimp only [φ]
      simp only [hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hφ_inj : Function.Injective φ := fun i₁ i₂ heq ↦ by
      have h1 := (hφ_spec i₁).2
      have h2 := (hφ_spec i₂).2
      rw [heq] at h1
      exact Fin.ext (h1.symm.trans h2)
    let w_can : Fin (2 * k + 1) → Fin v := fun s ↦
      ⟨rank w (toClosedWalk hk w s), by
        rw [← hv_eq]
        exact hrank_lt w (toClosedWalk hk w s)
          (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)⟩
    have hlift : ∀ s : Fin (2 * k + 1), toClosedWalk hk w s = φ (w_can s) := fun s ↦ by
      have hs_mem : toClosedWalk hk w s ∈ Finset.univ.image (toClosedWalk hk w) :=
        Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
      exact hrank_inj w hs_mem (hφ_spec (w_can s)).1 (hφ_spec (w_can s)).2.symm
    have h0 : (w_can 0).val = 0 := by
      change rank w (toClosedWalk hk w 0) = 0
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hlt := (Finset.mem_filter.mp hy).2
      have hle : ft w (toClosedWalk hk w 0) ≤ 0 := hft_le w 0
      change (ft w y).val < (ft w (toClosedWalk hk w 0)).val at hlt
      change (ft w (toClosedWalk hk w 0)).val ≤ 0 at hle; omega
    have hlast : (w_can (Fin.last (2 * k))).val = 0 := by
      have h0lt : (0 : Fin (2 * k + 1)).val < 2 * k := by simp; omega
      have heq_0 : toClosedWalk hk w (Fin.last (2 * k)) = toClosedWalk hk w 0 := by
        rw [toClosedWalk_last, toClosedWalk_def]
        simp only [h0lt, ↓reduceDIte]
        rfl
      change rank w (toClosedWalk hk w (Fin.last (2 * k))) = 0
      rw [heq_0]; exact h0
    have hsurj : Function.Surjective w_can := fun i ↦ by
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hφ_spec i).1
      exact ⟨s, hφ_inj ((hlift s).symm.trans hs)⟩
    have hinc : ∀ (t : Fin (2 * k + 1)) (i : Fin v), i < w_can t →
        ∃ s : Fin (2 * k + 1), s < t ∧ w_can s = i := by
      intro t i hi
      have hft_lt : ft w (φ i) < ft w (toClosedWalk hk w t) := by
        by_contra hge
        push Not at hge
        have hsub : (Finset.univ.image (toClosedWalk hk w)).filter
            (fun y ↦ ft w y < ft w (toClosedWalk hk w t)) ⊆
            (Finset.univ.image (toClosedWalk hk w)).filter (fun y ↦ ft w y < ft w (φ i)) :=
          fun y hy ↦ by simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_of_lt_of_le hy.2 hge⟩
        have hle_rank := Finset.card_le_card hsub
        change (w_can t).val ≤ rank w (φ i) at hle_rank
        rw [(hφ_spec i).2] at hle_rank
        have : i.val < (w_can t).val := hi; omega
      exact ⟨ft w (φ i), lt_of_lt_of_le hft_lt (hft_le w t),
        hφ_inj ((hlift _).symm.trans (hft_spec w (φ i) (hφ_spec i).1))⟩
    have hedge_bij : (walkEdges (toClosedWalk hk w)).card = (walkEdges w_can).card := by
      have himg : walkEdges (toClosedWalk hk w) = (walkEdges w_can).image (Sym2.map φ) := by
        ext a
        simp only [mem_walkEdges_iff, Finset.mem_image]
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨s(w_can t.castSucc, w_can t.succ), ⟨t, rfl⟩, by
            rw [hlift t.castSucc, hlift t.succ]; rfl⟩
        · rintro ⟨b, ⟨t, rfl⟩, rfl⟩
          exact ⟨t, by rw [hlift t.castSucc, hlift t.succ]; rfl⟩
      rw [himg, Finset.card_image_of_injective _ (Sym2.map.injective hφ_inj)]
    have hmult_can : ∀ b ∈ walkEdges w_can, 2 ≤ walkEdgeMult w_can b := by
      intro b hb
      obtain ⟨t, rfl⟩ := (mem_walkEdges_iff w_can).mp hb
      have ha_mem : s(toClosedWalk hk w t.castSucc, toClosedWalk hk w t.succ) ∈
          walkEdges (toClosedWalk hk w) :=
        (mem_walkEdges_iff (toClosedWalk hk w)).mpr ⟨t, rfl⟩
      have heq_mult : walkEdgeMult w_can s(w_can t.castSucc, w_can t.succ) =
          walkEdgeMult (toClosedWalk hk w)
            s(toClosedWalk hk w t.castSucc, toClosedWalk hk w t.succ) := by
        simp only [walkEdgeMult_def]
        congr 1; ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hlift s.castSucc, hlift s.succ, hlift t.castSucc, hlift t.succ]
        exact ⟨fun h ↦ congrArg (Sym2.map φ) h, fun h ↦ Sym2.map.injective hφ_inj h⟩
      rw [heq_mult]
      exact hmult _ ha_mem
    exact ⟨φ, ⟨w_can, h0, hlast, hsurj, hinc, hedge_bij.symm.trans he_eq, hmult_can⟩, hlift⟩
  let f : (Fin (2 * k) → Fin N) → (Fin v → Fin N) ×
      {w' : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalkAllowLoops k v e w'} :=
    fun w ↦
      if h : w ∈ W_ve then
        (Classical.choose (hcanon w h), Classical.choose (Classical.choose_spec (hcanon w h)))
      else
        (Classical.choose (hcanon w₀ hw₀), Classical.choose (Classical.choose_spec (hcanon w₀ hw₀)))
  have hinj : Set.InjOn f (W_ve : Set (Fin (2 * k) → Fin N)) := by
    intro w₁ hw₁ w₂ hw₂ hfeq
    have hw₁' : w₁ ∈ W_ve := hw₁
    have hw₂' : w₂ ∈ W_ve := hw₂
    have hf_spec : ∀ w (hw : w ∈ W_ve) (t : Fin (2 * k)),
        w t = (f w).1 ((f w).2.val t.castSucc) := by
      intro w hw t
      have hsp := Classical.choose_spec (Classical.choose_spec (hcanon w hw)) t.castSucc
      rw [toClosedWalk_castSucc] at hsp
      have hfw : f w = (Classical.choose (hcanon w hw),
          Classical.choose (Classical.choose_spec (hcanon w hw))) := by
        dsimp only [f]; simp only [hw, ↓reduceDIte]
      rw [hfw]
      exact hsp
    funext t
    rw [hf_spec w₁ hw₁' t, hf_spec w₂ hw₂' t, hfeq]
  have hmaps : Set.MapsTo f (W_ve : Set (Fin (2 * k) → Fin N))
      ((Finset.univ : Finset ((Fin v → Fin N) ×
        {w' : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalkAllowLoops k v e w'})) : Set _) :=
    fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)
  calc W_ve.card
      ≤ #(Finset.univ : Finset ((Fin v → Fin N) ×
          {w' : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalkAllowLoops k v e w'})) :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = N ^ v *
          Nat.card {w' : Fin (2 * k + 1) → Fin v // IsCanonicalClosedWalkAllowLoops k v e w'} := by
        simp [Fintype.card_prod, Nat.card_eq_fintype_card]
    _ ≤ N ^ v * (4 ^ (2 * k) * (k + 1) ^ (4 * (e + 1 - v) + (2 * k - 2 * e))) :=
        Nat.mul_le_mul_left _ (card_canonicalClosedWalkAllowLoops_sharp_le hk hv1 hvk hek)

/-- **Füredi–Komlós even trace-moment bound** for symmetric random matrices built from
independent centered bounded upper-triangular entries (`|X p ω| ≤ K`, `E[X p ^ 2] ≤ σ²`). -/
theorem integral_trace_pow_symmOfUpperTri_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N k : ℕ} (hk : 1 ≤ k)
    {X : {p : Fin N × Fin N // p.1 ≤ p.2} → Ω → ℝ}
    (hmeas : ∀ p, Measurable (X p))
    (hindep : iIndepFun X μ)
    (hmean : ∀ p, ∫ ω, X p ω ∂μ = 0)
    {K σ : ℝ} (hK : 0 ≤ K) (_hσ : 0 ≤ σ)
    (hbd : ∀ p ω, |X p ω| ≤ K)
    (hvar : ∀ p, ∫ ω, X p ω ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, (Matrix.symmOfUpperTri (fun p ↦ X p ω) ^ (2 * k)).trace ∂μ ≤
      (N : ℝ) * (4 : ℝ) ^ (2 * k) * (k + 1 : ℝ) *
        ((4 * σ ^ 2 * (N : ℝ) + 128 * K ^ 2 * (k : ℝ) ^ 4) ^ k) := by
  classical
  have hm_pos : 1 ≤ 2 * k := by omega
  have htrace_eq : ∀ ω, (Matrix.symmOfUpperTri (fun p ↦ X p ω) ^ (2 * k)).trace =
      ∑ w : Fin (2 * k) → Fin N,
        ∏ t : Fin (2 * k),
          Matrix.symmOfUpperTri (fun p ↦ X p ω) (w t)
            (w ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ hm_pos⟩) := fun ω ↦
    Matrix.trace_pow_eq_sum_closedWalks _ hm_pos
  simp_rw [htrace_eq]
  let pairToUpper (u v : Fin N) : {p : Fin N × Fin N // p.1 ≤ p.2} :=
    if h : u ≤ v then ⟨(u, v), h⟩ else ⟨(v, u), (not_le.mp h).le⟩
  have hsymm_eq : ∀ (u v : Fin N) (ω : Ω),
      Matrix.symmOfUpperTri (fun p ↦ X p ω) u v = X (pairToUpper u v) ω := fun u v ω ↦ by
    dsimp only [pairToUpper]
    split_ifs with h
    · exact Matrix.symmOfUpperTri_apply_of_le _ h
    · exact Matrix.symmOfUpperTri_apply_of_gt _ (not_le.mp h)
  have hint_term : ∀ w : Fin (2 * k) → Fin N, Integrable (fun ω ↦
      ∏ t : Fin (2 * k), Matrix.symmOfUpperTri (fun p ↦ X p ω) (w t)
        (w ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ hm_pos⟩)) μ := fun w ↦ by
    have hmeas_w : Measurable (fun ω ↦ ∏ t : Fin (2 * k),
        Matrix.symmOfUpperTri (fun p ↦ X p ω) (w t)
          (w ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ hm_pos⟩)) := by
      refine Finset.measurable_prod _ fun t _ ↦ ?_
      simp_rw [hsymm_eq]
      exact hmeas _
    refine (integrable_const (K ^ (2 * k))).mono' hmeas_w.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ t : Fin (2 * k), |Matrix.symmOfUpperTri (fun p ↦ X p ω) (w t)
            (w ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ hm_pos⟩)|
        ≤ ∏ _ : Fin (2 * k), K := Finset.prod_le_prod₀
          (fun _ _ ↦ abs_nonneg _) (fun t _ ↦ by rw [hsymm_eq]; exact hbd _ _)
      _ = K ^ (2 * k) := by simp
  rw [integral_finset_sum_real _ fun w _ ↦ hint_term w]
  have hprod_eq : ∀ (w : Fin (2 * k) → Fin N) (ω : Ω),
      (∏ t : Fin (2 * k), Matrix.symmOfUpperTri (fun p ↦ X p ω) (w t)
        (w ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ hm_pos⟩)) =
      ∏ t : Fin (2 * k),
        X (pairToUpper (toClosedWalk hk w t.castSucc) (toClosedWalk hk w t.succ)) ω := fun w ω ↦ by
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [hsymm_eq, toClosedWalk_castSucc, toClosedWalk_succ hk w hm_pos]
  let toUpperSym2 : Sym2 (Fin N) → {p : Fin N × Fin N // p.1 ≤ p.2} :=
    Quot.lift (fun p : Fin N × Fin N ↦ pairToUpper p.1 p.2) fun a b h ↦ by
      cases h with
      | refl => rfl
      | @swap x y =>
        dsimp only [pairToUpper]
        by_cases h1 : x ≤ y
        · by_cases h2 : y ≤ x
          · have heq := le_antisymm h1 h2; simp [heq]
          · simp [h1, h2]
        · have h2 : y ≤ x := (not_le.mp h1).le
          simp [h1, h2]
  have htoUpper_eq : ∀ u v : Fin N, pairToUpper u v = toUpperSym2 s(u, v) := fun _ _ ↦ rfl
  have htoUpper_inj : Function.Injective toUpperSym2 := fun a₁ a₂ h ↦ by
    induction a₁ using Sym2.ind with | _ x₁ y₁ =>
    induction a₂ using Sym2.ind with | _ x₂ y₂ =>
    change pairToUpper x₁ y₁ = pairToUpper x₂ y₂ at h
    dsimp only [pairToUpper] at h
    split_ifs at h with h1 h2 <;>
    · have hp := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩
      simp [Sym2.eq_swap]
  have hwalk_int_eq : ∀ w : Fin (2 * k) → Fin N,
      (∫ ω, (∏ t : Fin (2 * k), Matrix.symmOfUpperTri (fun p ↦ X p ω) (w t)
        (w ⟨(t.val + 1) % (2 * k), Nat.mod_lt _ hm_pos⟩)) ∂μ) =
      ∏ a ∈ walkEdges (toClosedWalk hk w),
        ∫ ω, X (toUpperSym2 a) ω ^ walkEdgeMult (toClosedWalk hk w) a ∂μ := fun w ↦ by
    simp_rw [hprod_eq w, htoUpper_eq]
    have hpow := hindep.integral_prod_eq_prod_integral_fin hmeas
      (fun p ↦ ⟨K, fun ω ↦ hbd p ω⟩)
      (fun t : Fin (2 * k) ↦ toUpperSym2 s(toClosedWalk hk w t.castSucc, toClosedWalk hk w t.succ))
      (fun _ ↦ 1)
    simp only [pow_one] at hpow
    rw [hpow]
    have himg : Finset.univ.image
        (fun t : Fin (2 * k) ↦
          toUpperSym2 s(toClosedWalk hk w t.castSucc, toClosedWalk hk w t.succ)) =
        (walkEdges (toClosedWalk hk w)).image toUpperSym2 := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨s(toClosedWalk hk w t.castSucc, toClosedWalk hk w t.succ),
          (mem_walkEdges_iff _).mpr ⟨t, rfl⟩, ht⟩
      · rintro ⟨a, ha, ha_eq⟩
        obtain ⟨t, rfl⟩ := (mem_walkEdges_iff _).mp ha
        exact ⟨t, ha_eq⟩
    rw [himg, Finset.prod_image (fun a₁ _ a₂ _ h ↦ htoUpper_inj h)]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    congr 1; ext ω; congr 1
    rw [walkEdgeMult_def, Finset.card_eq_sum_ones]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ htoUpper_inj h, fun h ↦ congrArg toUpperSym2 h⟩
  simp_rw [hwalk_int_eq]
  have hzero_of_single : ∀ w : Fin (2 * k) → Fin N,
      (∃ a ∈ walkEdges (toClosedWalk hk w), walkEdgeMult (toClosedWalk hk w) a < 2) →
      (∏ a ∈ walkEdges (toClosedWalk hk w),
        ∫ ω, X (toUpperSym2 a) ω ^ walkEdgeMult (toClosedWalk hk w) a ∂μ) = 0 := by
    intro w ⟨a, ha_mem, ha_lt⟩
    obtain ⟨t, rfl⟩ := (mem_walkEdges_iff (toClosedWalk hk w)).mp ha_mem
    have hge1 : 1 ≤ walkEdgeMult (toClosedWalk hk w)
        s(toClosedWalk hk w t.castSucc, toClosedWalk hk w t.succ) :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have heq1 : walkEdgeMult (toClosedWalk hk w)
        s(toClosedWalk hk w t.castSucc, toClosedWalk hk w t.succ) = 1 := by omega
    refine Finset.prod_eq_zero ha_mem ?_
    rw [heq1]
    simp [hmean]
  by_cases hN0 : N = 0
  · subst hN0
    have : IsEmpty (Fin (2 * k) → Fin 0) := ⟨fun w ↦ (w ⟨0, by omega⟩).elim0⟩
    simp
  let G : Finset (Fin (2 * k) → Fin N) := Finset.univ.filter fun w ↦
    ∀ a ∈ walkEdges (toClosedWalk hk w), 2 ≤ walkEdgeMult (toClosedWalk hk w) a
  have hG_sub : G ⊆ Finset.univ := Finset.filter_subset _ _
  have hsum_G :
      ∑ w : Fin (2 * k) → Fin N,
        (∏ a ∈ walkEdges (toClosedWalk hk w),
          ∫ ω, X (toUpperSym2 a) ω ^ walkEdgeMult (toClosedWalk hk w) a ∂μ) =
      ∑ w ∈ G,
        (∏ a ∈ walkEdges (toClosedWalk hk w),
          ∫ ω, X (toUpperSym2 a) ω ^ walkEdgeMult (toClosedWalk hk w) a ∂μ) := by
    rw [← Finset.sum_subset hG_sub]
    intro w _ hwG
    apply hzero_of_single
    simpa [G] using hwG
  rw [hsum_G]
  let M₂ : ℝ := min (σ ^ 2) (K ^ 2)
  have hM₂_nn : 0 ≤ M₂ := le_min (sq_nonneg σ) (sq_nonneg K)
  have hsq_le_M₂ : ∀ p, ∫ ω, X p ω ^ 2 ∂μ ≤ M₂ := fun p ↦ by
    refine le_min (hvar p) ?_
    have hint2 : Integrable (fun ω ↦ X p ω ^ 2) μ :=
      (integrable_const (K ^ 2)).mono' ((hmeas p).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbd p ω) 2)
    have hleK2 : ∫ ω, X p ω ^ 2 ∂μ ≤ ∫ _, K ^ 2 ∂μ :=
      integral_mono hint2 (integrable_const (K ^ 2)) fun ω ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd p ω) 2
    simpa using hleK2
  have hgood_bound : ∀ w ∈ G,
      (∏ a ∈ walkEdges (toClosedWalk hk w),
        ∫ ω, X (toUpperSym2 a) ω ^ walkEdgeMult (toClosedWalk hk w) a ∂μ) ≤
      (σ ^ 2) ^ ((Finset.univ.image (toClosedWalk hk w)).card - 1) *
        (K ^ 2) ^ ((walkEdges (toClosedWalk hk w)).card + 1 -
          (Finset.univ.image (toClosedWalk hk w)).card) *
        K ^ (2 * k - 2 * (walkEdges (toClosedWalk hk w)).card) := by
    intro w hwG
    have hmult : ∀ a ∈ walkEdges (toClosedWalk hk w), 2 ≤ walkEdgeMult (toClosedWalk hk w) a :=
      (Finset.mem_filter.mp hwG).2
    let v := (Finset.univ.image (toClosedWalk hk w)).card
    let e := (walkEdges (toClosedWalk hk w)).card
    have hsum_sub : ∑ a ∈ walkEdges (toClosedWalk hk w),
        (walkEdgeMult (toClosedWalk hk w) a - 2) = 2 * k - 2 * e := by
      have h1 : ∑ a ∈ walkEdges (toClosedWalk hk w),
          (walkEdgeMult (toClosedWalk hk w) a - 2) + 2 * e =
          ∑ a ∈ walkEdges (toClosedWalk hk w), walkEdgeMult (toClosedWalk hk w) a := by
        have he2 : 2 * e = ∑ _ ∈ walkEdges (toClosedWalk hk w), 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [he2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a ha ↦ by have := hmult a ha; omega
      have hsm := sum_walkEdgeMult_eq hk w
      omega
    have hv1_w : 1 ≤ v := Finset.card_pos.mpr
      ⟨toClosedWalk hk w 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    have hv_sub_e : v - 1 ≤ e := card_vertices_sub_one_le_card_walkEdges hk w
    have hprod_le :
        (∏ a ∈ walkEdges (toClosedWalk hk w),
          ∫ ω, X (toUpperSym2 a) ω ^ walkEdgeMult (toClosedWalk hk w) a ∂μ) ≤
        M₂ ^ e * K ^ (2 * k - 2 * e) := by
      calc (∏ a ∈ walkEdges (toClosedWalk hk w),
            ∫ ω, X (toUpperSym2 a) ω ^ walkEdgeMult (toClosedWalk hk w) a ∂μ)
          ≤ |∏ a ∈ walkEdges (toClosedWalk hk w),
              ∫ ω, X (toUpperSym2 a) ω ^ walkEdgeMult (toClosedWalk hk w) a ∂μ| := le_abs_self _
        _ = ∏ a ∈ walkEdges (toClosedWalk hk w),
              |∫ ω, X (toUpperSym2 a) ω ^ walkEdgeMult (toClosedWalk hk w) a ∂μ| :=
            Finset.abs_prod _ _
        _ ≤ ∏ a ∈ walkEdges (toClosedWalk hk w),
              (M₂ * K ^ (walkEdgeMult (toClosedWalk hk w) a - 2)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a ha ↦ ?_
            let m := walkEdgeMult (toClosedWalk hk w) a
            have hm2 : 2 ≤ m := hmult a ha
            have hint_m : Integrable (fun ω ↦ X (toUpperSym2 a) ω ^ m) μ :=
              (integrable_const (K ^ m)).mono' ((hmeas _).pow_const m).aestronglyMeasurable
                (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_eq_abs, abs_pow]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hbd _ ω) m)
            have hint_rhs : Integrable (fun ω ↦ X (toUpperSym2 a) ω ^ 2 * K ^ (m - 2)) μ :=
              ((integrable_const (K ^ 2)).mono' ((hmeas _).pow_const 2).aestronglyMeasurable
                (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_eq_abs, abs_pow]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hbd _ ω) 2)).mul_const _
            calc |∫ ω, X (toUpperSym2 a) ω ^ m ∂μ|
                ≤ ∫ ω, |X (toUpperSym2 a) ω ^ m| ∂μ := abs_integral_le_integral_abs
              _ ≤ ∫ ω, X (toUpperSym2 a) ω ^ 2 * K ^ (m - 2) ∂μ := by
                  refine integral_mono hint_m.abs hint_rhs fun ω ↦ ?_
                  conv_lhs => rw [abs_pow, show m = 2 + (m - 2) by omega, pow_add, sq_abs]
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (abs_nonneg _) (hbd _ ω) (m - 2)) (sq_nonneg _)
              _ = (∫ ω, X (toUpperSym2 a) ω ^ 2 ∂μ) * K ^ (m - 2) := integral_mul_const _ _
              _ ≤ M₂ * K ^ (m - 2) :=
                  mul_le_mul_of_nonneg_right (hsq_le_M₂ _) (pow_nonneg hK _)
        _ = (∏ _ ∈ walkEdges (toClosedWalk hk w), M₂) *
              ∏ a ∈ walkEdges (toClosedWalk hk w), K ^ (walkEdgeMult (toClosedWalk hk w) a - 2) :=
            Finset.prod_mul_distrib
        _ = M₂ ^ e * K ^ (2 * k - 2 * e) := by
            rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum, hsum_sub]
    have he_split : e = (v - 1) + (e + 1 - v) := by omega
    calc (∏ a ∈ walkEdges (toClosedWalk hk w),
          ∫ ω, X (toUpperSym2 a) ω ^ walkEdgeMult (toClosedWalk hk w) a ∂μ)
        ≤ M₂ ^ e * K ^ (2 * k - 2 * e) := hprod_le
      _ = M₂ ^ (v - 1) * M₂ ^ (e + 1 - v) * K ^ (2 * k - 2 * e) := by
          rw [show M₂ ^ e = M₂ ^ (v - 1) * M₂ ^ (e + 1 - v) by rw [← pow_add, ← he_split]]
      _ ≤ (σ ^ 2) ^ (v - 1) * (K ^ 2) ^ (e + 1 - v) * K ^ (2 * k - 2 * e) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hK _)
          exact mul_le_mul (pow_le_pow_left₀ hM₂_nn (min_le_left _ _) _)
            (pow_le_pow_left₀ hM₂_nn (min_le_right _ _) _)
            (pow_nonneg hM₂_nn _) (pow_nonneg (sq_nonneg σ) _)
  refine (Finset.sum_le_sum hgood_bound).trans ?_
  let G_ve (v e : ℕ) : Finset (Fin (2 * k) → Fin N) := G.filter fun w ↦
    (Finset.univ.image (toClosedWalk hk w)).card = v ∧ (walkEdges (toClosedWalk hk w)).card = e
  have hpart_G : ∑ w ∈ G,
      ((σ ^ 2) ^ ((Finset.univ.image (toClosedWalk hk w)).card - 1) *
        (K ^ 2) ^ ((walkEdges (toClosedWalk hk w)).card + 1 -
          (Finset.univ.image (toClosedWalk hk w)).card) *
        K ^ (2 * k - 2 * (walkEdges (toClosedWalk hk w)).card)) =
      ∑ v ∈ Finset.Icc 1 (k + 1), ∑ e ∈ Finset.Icc (v - 1) k,
        ((G_ve v e).card : ℝ) *
          ((σ ^ 2) ^ (v - 1) * (K ^ 2) ^ (e + 1 - v) * K ^ (2 * k - 2 * e)) := by
    have hG_sub : G ⊆ (Finset.Icc 1 (k + 1)).biUnion fun v ↦
        (Finset.Icc (v - 1) k).biUnion fun e ↦ G_ve v e := by
      intro w hwG
      have hmult := (Finset.mem_filter.mp hwG).2
      let v := (Finset.univ.image (toClosedWalk hk w)).card
      let e := (walkEdges (toClosedWalk hk w)).card
      have hv1 : 1 ≤ v := Finset.card_pos.mpr
        ⟨toClosedWalk hk w 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      have hek : e ≤ k := by
        have h2e : 2 * e ≤ 2 * k := by
          calc 2 * e = ∑ _ ∈ walkEdges (toClosedWalk hk w), 2 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ a ∈ walkEdges (toClosedWalk hk w), walkEdgeMult (toClosedWalk hk w) a :=
                Finset.sum_le_sum fun a ha ↦ hmult a ha
            _ = 2 * k := sum_walkEdgeMult_eq hk w
        omega
      have hv_sub_e : v - 1 ≤ e := card_vertices_sub_one_le_card_walkEdges hk w
      refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_Icc.mpr ⟨hv1, by omega⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_Icc.mpr ⟨hv_sub_e, hek⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hwG, rfl, rfl⟩
    have hG_eq : G = (Finset.Icc 1 (k + 1)).biUnion fun v ↦
        (Finset.Icc (v - 1) k).biUnion fun e ↦ G_ve v e :=
      Finset.Subset.antisymm hG_sub fun w hw ↦ by
        obtain ⟨v, _, hw1⟩ := Finset.mem_biUnion.mp hw
        obtain ⟨e, _, hw2⟩ := Finset.mem_biUnion.mp hw1
        exact (Finset.mem_filter.mp hw2).1
    rw [hG_eq, Finset.sum_biUnion (fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      obtain ⟨e₁, _, hw1⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨e₂, _, hw2⟩ := Finset.mem_biUnion.mp h2
      exact hne ((Finset.mem_filter.mp hw1).2.1.symm.trans (Finset.mem_filter.mp hw2).2.1))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_biUnion (fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hcongr : ∑ w ∈ G_ve v e,
        ((σ ^ 2) ^ ((Finset.univ.image (toClosedWalk hk w)).card - 1) *
          (K ^ 2) ^ ((walkEdges (toClosedWalk hk w)).card + 1 -
            (Finset.univ.image (toClosedWalk hk w)).card) *
          K ^ (2 * k - 2 * (walkEdges (toClosedWalk hk w)).card)) =
        ∑ _ ∈ G_ve v e,
          ((σ ^ 2) ^ (v - 1) * (K ^ 2) ^ (e + 1 - v) * K ^ (2 * k - 2 * e)) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      obtain ⟨_, h1', h2'⟩ := Finset.mem_filter.mp hw
      rw [h1', h2']
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hpart_G]
  have hinner_le : ∀ v ∈ Finset.Icc 1 (k + 1),
      ∑ e ∈ Finset.Icc (v - 1) k,
        ((G_ve v e).card : ℝ) *
          ((σ ^ 2) ^ (v - 1) * (K ^ 2) ^ (e + 1 - v) * K ^ (2 * k - 2 * e)) ≤
      (N : ℝ) * (4 : ℝ) ^ (2 * k) *
        ((4 * σ ^ 2 * (N : ℝ) + 128 * K ^ 2 * (k : ℝ) ^ 4) ^ k) := by
    intro v hv
    obtain ⟨hv1, hvk⟩ := Finset.mem_Icc.mp hv
    let a := v - 1
    have ha_le : a ≤ k := by omega
    have hk1_le : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hk2_le_k4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hsq1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (k : ℝ)]
    have hterm_e : ∀ e ∈ Finset.Icc (v - 1) k,
        ((G_ve v e).card : ℝ) *
          ((σ ^ 2) ^ (v - 1) * (K ^ 2) ^ (e + 1 - v) * K ^ (2 * k - 2 * e)) ≤
        (N : ℝ) * (4 : ℝ) ^ (2 * k) *
          ((σ ^ 2 * (N : ℝ)) ^ a * (64 * K ^ 2 * (k : ℝ) ^ 4) ^ (k - a)) := by
      intro e he
      obtain ⟨hve, hek⟩ := Finset.mem_Icc.mp he
      let b := e + 1 - v
      let c := k - e
      have habc : a + b + c = k := by omega
      have hcard_nat : (G_ve v e).card ≤
          N ^ v * (4 ^ (2 * k) * (k + 1) ^ (4 * b + 2 * c)) := by
        have hsub : G_ve v e ⊆ Finset.univ.filter fun w : Fin (2 * k) → Fin N ↦
            (∀ a' ∈ walkEdges (toClosedWalk hk w), 2 ≤ walkEdgeMult (toClosedWalk hk w) a') ∧
            (Finset.univ.image (toClosedWalk hk w)).card = v ∧
            (walkEdges (toClosedWalk hk w)).card = e := fun w hw ↦ by
          obtain ⟨hwG, h1', h2'⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwG).2, h1', h2'⟩
        exact (Finset.card_le_card hsub).trans
          (by simpa [b, c, show 2 * k - 2 * e = 2 * c by omega] using
            card_closedWalks_of_mult_ge_two_le hk hv1 hvk hek)
      have hcard_real : ((G_ve v e).card : ℝ) ≤
          (N : ℝ) ^ v * ((4 : ℝ) ^ (2 * k) * (k + 1 : ℝ) ^ (4 * b + 2 * c)) := by
        exact_mod_cast hcard_nat
      have hv_split : (N : ℝ) ^ v = (N : ℝ) * (N : ℝ) ^ a := by
        conv_lhs => rw [show v = 1 + a by omega, pow_add, pow_one]
      have hK_split : K ^ (2 * k - 2 * e) = (K ^ 2) ^ c := by
        rw [show 2 * k - 2 * e = 2 * c by omega, pow_mul]
      have hk4_bd : K ^ 2 * (k + 1 : ℝ) ^ 4 ≤ 64 * K ^ 2 * (k : ℝ) ^ 4 := by
        have h1 : (k + 1 : ℝ) ^ 4 ≤ (2 * (k : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hk1_le 4
        have h2 : (2 * (k : ℝ)) ^ 4 = 16 * (k : ℝ) ^ 4 := by ring
        nlinarith [sq_nonneg K, pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4]
      have hk2_bd : K ^ 2 * (k + 1 : ℝ) ^ 2 ≤ 64 * K ^ 2 * (k : ℝ) ^ 4 := by
        have h1 : (k + 1 : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hk1_le 2
        have h2 : (2 * (k : ℝ)) ^ 2 = 4 * (k : ℝ) ^ 2 := by ring
        nlinarith [sq_nonneg K, pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 2]
      calc ((G_ve v e).card : ℝ) *
            ((σ ^ 2) ^ (v - 1) * (K ^ 2) ^ (e + 1 - v) * K ^ (2 * k - 2 * e))
          ≤ ((N : ℝ) ^ v * ((4 : ℝ) ^ (2 * k) * (k + 1 : ℝ) ^ (4 * b + 2 * c))) *
              ((σ ^ 2) ^ a * (K ^ 2) ^ b * K ^ (2 * k - 2 * e)) :=
            mul_le_mul_of_nonneg_right hcard_real (by positivity)
        _ = (N : ℝ) * (4 : ℝ) ^ (2 * k) *
              ((σ ^ 2 * (N : ℝ)) ^ a *
                ((K ^ 2 * (k + 1 : ℝ) ^ 4) ^ b * (K ^ 2 * (k + 1 : ℝ) ^ 2) ^ c)) := by
            rw [hv_split, hK_split, pow_add (k + 1 : ℝ) (4 * b) (2 * c),
              pow_mul (k + 1 : ℝ) 4 b, pow_mul (k + 1 : ℝ) 2 c,
              mul_pow (σ ^ 2) (N : ℝ) a,
              mul_pow (K ^ 2) ((k + 1 : ℝ) ^ 4) b,
              mul_pow (K ^ 2) ((k + 1 : ℝ) ^ 2) c]
            ring
        _ ≤ (N : ℝ) * (4 : ℝ) ^ (2 * k) *
              ((σ ^ 2 * (N : ℝ)) ^ a * (64 * K ^ 2 * (k : ℝ) ^ 4) ^ (k - a)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (by positivity)
            calc (K ^ 2 * (k + 1 : ℝ) ^ 4) ^ b * (K ^ 2 * (k + 1 : ℝ) ^ 2) ^ c
                ≤ (64 * K ^ 2 * (k : ℝ) ^ 4) ^ b * (64 * K ^ 2 * (k : ℝ) ^ 4) ^ c :=
                  mul_le_mul (pow_le_pow_left₀ (by positivity) hk4_bd b)
                    (pow_le_pow_left₀ (by positivity) hk2_bd c) (by positivity) (by positivity)
              _ = (64 * K ^ 2 * (k : ℝ) ^ 4) ^ (b + c) := (pow_add _ b c).symm
              _ = (64 * K ^ 2 * (k : ℝ) ^ 4) ^ (k - a) := by
                  congr 1; omega
    have h4N_nn : (0 : ℝ) ≤ 4 * σ ^ 2 * (N : ℝ) := by positivity
    calc ∑ e ∈ Finset.Icc (v - 1) k,
          ((G_ve v e).card : ℝ) *
            ((σ ^ 2) ^ (v - 1) * (K ^ 2) ^ (e + 1 - v) * K ^ (2 * k - 2 * e))
        ≤ ∑ _ ∈ Finset.Icc (v - 1) k,
            ((N : ℝ) * (4 : ℝ) ^ (2 * k) *
              ((σ ^ 2 * (N : ℝ)) ^ a * (64 * K ^ 2 * (k : ℝ) ^ 4) ^ (k - a))) :=
          Finset.sum_le_sum hterm_e
      _ = ((Finset.Icc (v - 1) k).card : ℝ) *
            ((N : ℝ) * (4 : ℝ) ^ (2 * k) *
              ((σ ^ 2 * (N : ℝ)) ^ a * (64 * K ^ 2 * (k : ℝ) ^ 4) ^ (k - a))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (k - a) *
            ((N : ℝ) * (4 : ℝ) ^ (2 * k) *
              ((σ ^ 2 * (N : ℝ)) ^ a * (64 * K ^ 2 * (k : ℝ) ^ 4) ^ (k - a))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard_icc : (Finset.Icc (v - 1) k).card ≤ 2 ^ (k - a) := by
            rw [Nat.card_Icc]
            have hlt : k + 1 - (v - 1) ≤ 2 ^ (k - a) := by
              have h2 := Nat.lt_two_pow_self (n := k - a)
              omega
            exact hlt
          exact_mod_cast hcard_icc
      _ = (N : ℝ) * (4 : ℝ) ^ (2 * k) *
            ((σ ^ 2 * (N : ℝ)) ^ a * (128 * K ^ 2 * (k : ℝ) ^ 4) ^ (k - a)) := by
          rw [show (128 * K ^ 2 * (k : ℝ) ^ 4) = 2 * (64 * K ^ 2 * (k : ℝ) ^ 4) by ring,
            mul_pow (2 : ℝ) (64 * K ^ 2 * (k : ℝ) ^ 4) (k - a)]
          ring
      _ ≤ (N : ℝ) * (4 : ℝ) ^ (2 * k) *
            ((4 * σ ^ 2 * (N : ℝ) + 128 * K ^ 2 * (k : ℝ) ^ 4) ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (σ ^ 2 * (N : ℝ)) ^ a * (128 * K ^ 2 * (k : ℝ) ^ 4) ^ (k - a)
              ≤ (4 * σ ^ 2 * (N : ℝ) + 128 * K ^ 2 * (k : ℝ) ^ 4) ^ a *
                  (4 * σ ^ 2 * (N : ℝ) + 128 * K ^ 2 * (k : ℝ) ^ 4) ^ (k - a) :=
                mul_le_mul
                  (pow_le_pow_left₀ (by positivity)
                    (by nlinarith [sq_nonneg σ, (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
                      sq_nonneg K, pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4]) a)
                  (pow_le_pow_left₀ (by positivity) (by linarith) (k - a))
                  (by positivity) (by positivity)
            _ = (4 * σ ^ 2 * (N : ℝ) + 128 * K ^ 2 * (k : ℝ) ^ 4) ^ (a + (k - a)) :=
                (pow_add _ a (k - a)).symm
            _ = (4 * σ ^ 2 * (N : ℝ) + 128 * K ^ 2 * (k : ℝ) ^ 4) ^ k := by
                congr 1; omega
  calc ∑ v ∈ Finset.Icc 1 (k + 1), ∑ e ∈ Finset.Icc (v - 1) k,
        ((G_ve v e).card : ℝ) *
          ((σ ^ 2) ^ (v - 1) * (K ^ 2) ^ (e + 1 - v) * K ^ (2 * k - 2 * e))
      ≤ ∑ _ ∈ Finset.Icc 1 (k + 1),
          ((N : ℝ) * (4 : ℝ) ^ (2 * k) *
            ((4 * σ ^ 2 * (N : ℝ) + 128 * K ^ 2 * (k : ℝ) ^ 4) ^ k)) :=
        Finset.sum_le_sum hinner_le
    _ = (N : ℝ) * (4 : ℝ) ^ (2 * k) * (k + 1 : ℝ) *
          ((4 * σ ^ 2 * (N : ℝ) + 128 * K ^ 2 * (k : ℝ) ^ 4) ^ k) := by
        rw [Finset.sum_const, Nat.card_Icc, show k + 1 + 1 - 1 = k + 1 by omega, nsmul_eq_mul]
        push_cast; ring

/-- **Füredi–Komlós expected operator-norm bound**: for a symmetric random matrix
`Matrix.symmOfUpperTri (fun p ↦ X p ω)` with independent centered bounded upper-triangular entries
(`|X p ω| ≤ K`, `E[X p ^ 2] ≤ σ²`),
`E[‖W‖] ≤ 16 * σ * √N + 96 * K * (⌊log₂ N⌋ + 1)²`. -/
theorem integral_l2_opNorm_symmOfUpperTri_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {X : {p : Fin N × Fin N // p.1 ≤ p.2} → Ω → ℝ}
    (hmeas : ∀ p, Measurable (X p))
    (hindep : iIndepFun X μ)
    (hmean : ∀ p, ∫ ω, X p ω ∂μ = 0)
    {K σ : ℝ} (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    (hbd : ∀ p ω, |X p ω| ≤ K)
    (hvar : ∀ p, ∫ ω, X p ω ^ 2 ∂μ ≤ σ ^ 2) :
    ∫ ω, ‖Matrix.symmOfUpperTri (fun p ↦ X p ω)‖ ∂μ ≤
      16 * σ * Real.sqrt (N : ℝ) + 96 * K * ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 := by
  let W (ω : Ω) : Matrix (Fin N) (Fin N) ℝ := Matrix.symmOfUpperTri (fun p ↦ X p ω)
  let k : ℕ := Nat.log 2 N + 1
  have hk : 1 ≤ k := by simp [k]
  have hW_entry_meas : ∀ i j : Fin N, Measurable (fun ω ↦ W ω i j) := fun i j ↦ by
    by_cases hij : i ≤ j
    · simp_rw [W, Matrix.symmOfUpperTri_apply_of_le _ hij]; exact hmeas _
    · simp_rw [W, Matrix.symmOfUpperTri_apply_of_gt _ (not_le.mp hij)]; exact hmeas _
  have hW_fn_meas : Measurable (fun ω (i j : Fin N) ↦ W ω i j) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hW_entry_meas i j
  have htoMat_cont : Continuous (Matrix.of : (Fin N → Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) :=
    continuous_id
  have hW_meas : Measurable (fun ω ↦ ‖W ω‖) :=
    (continuous_norm.comp htoMat_cont).measurable.comp hW_fn_meas
  have hW_bd : ∀ ω, ‖W ω‖ ≤
      Real.sqrt 2 * Real.sqrt (Fintype.card {p : Fin N × Fin N // p.1 ≤ p.2} * K ^ 2) := by
    intro ω
    have h0 : Matrix.symmOfUpperTri (0 : {p : Fin N × Fin N // p.1 ≤ p.2} → ℝ) = 0 := by
      ext i j
      by_cases hij : i ≤ j
      · simp [Matrix.symmOfUpperTri_apply_of_le _ hij]
      · simp [Matrix.symmOfUpperTri_apply_of_gt _ (not_le.mp hij)]
    have hlip := abs_l2_opNorm_symmOfUpperTri_sub_le (fun p ↦ X p ω) 0
    rw [h0, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlip
    refine hlip.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg 2))
    calc ∑ p : {p : Fin N × Fin N // p.1 ≤ p.2}, (X p ω - 0) ^ 2
        ≤ ∑ _ : {p : Fin N × Fin N // p.1 ≤ p.2}, K ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ by
            rw [sub_zero, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbd p ω) 2
      _ = Fintype.card {p : Fin N × Fin N // p.1 ≤ p.2} * K ^ 2 := by simp
  set C_bd := Real.sqrt 2 * Real.sqrt (Fintype.card {p : Fin N × Fin N // p.1 ≤ p.2} * K ^ 2)
  have hint_norm : Integrable (fun ω ↦ ‖W ω‖) μ :=
    (integrable_const C_bd).mono' hW_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hW_bd ω)
  have hint_pow : Integrable (fun ω ↦ ‖W ω‖ ^ (2 * k)) μ :=
    (integrable_const (C_bd ^ (2 * k))).mono' (hW_meas.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (norm_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hW_bd ω) _)
  have hjensen : (∫ ω, ‖W ω‖ ∂μ) ^ (2 * k) ≤ ∫ ω, ‖W ω‖ ^ (2 * k) ∂μ :=
    (convexOn_pow (2 * k)).map_integral_le (continuous_pow (2 * k)).continuousOn isClosed_Ici
      (ae_of_all _ fun _ ↦ norm_nonneg _) hint_norm hint_pow
  have htrace_int : ∫ ω, ‖W ω‖ ^ (2 * k) ∂μ ≤ ∫ ω, (W ω ^ (2 * k)).trace ∂μ := by
    have hint_tr : Integrable (fun ω ↦ (W ω ^ (2 * k)).trace) μ := by
      have hmeas_tr : Measurable (fun ω ↦ (W ω ^ (2 * k)).trace) := by
        dsimp only [Matrix.trace]
        refine Finset.measurable_sum _ fun i _ ↦ ?_
        have hcont_i : Continuous (fun M : Fin N → Fin N → ℝ ↦ ((Matrix.of M) ^ (2 * k)) i i) :=
          (continuous_apply i).comp
            ((continuous_apply i).comp ((continuous_pow (2 * k)).comp htoMat_cont))
        exact hcont_i.measurable.comp hW_fn_meas
      exact (integrable_const (C_bd ^ (2 * k) * Fintype.card (Fin N))).mono'
        hmeas_tr.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          have hsymm := Matrix.isSymm_symmOfUpperTri (fun p ↦ X p ω)
          have hpos : 0 ≤ (W ω ^ (2 * k)).trace :=
            (pow_nonneg (norm_nonneg _) (2 * k)).trans
              (hsymm.l2_opNorm_pow_two_mul_le_trace hk)
          rw [abs_of_nonneg hpos, hsymm.trace_pow_eq_sum_eigenvalues (2 * k)]
          calc ∑ i : Fin N, ((Matrix.isHermitian_iff_isSymm.mpr hsymm).eigenvalues i) ^ (2 * k)
              ≤ ∑ _ : Fin N, ‖W ω‖ ^ (2 * k) := Finset.sum_le_sum fun i _ ↦ by
                have heig : |(Matrix.isHermitian_iff_isSymm.mpr hsymm).eigenvalues i| ≤ ‖W ω‖ := by
                  rw [(Matrix.isHermitian_iff_isSymm.mpr hsymm).l2_opNorm_eq_norm_eigenvalues,
                    ← Real.norm_eq_abs]
                  exact norm_le_pi_norm (Matrix.isHermitian_iff_isSymm.mpr hsymm).eigenvalues i
                calc ((Matrix.isHermitian_iff_isSymm.mpr hsymm).eigenvalues i) ^ (2 * k)
                    = |((Matrix.isHermitian_iff_isSymm.mpr hsymm).eigenvalues i)| ^ (2 * k) := by
                      rw [pow_mul, pow_mul, sq_abs]
                  _ ≤ ‖W ω‖ ^ (2 * k) := pow_le_pow_left₀ (abs_nonneg _) heig _
            _ ≤ ∑ _ : Fin N, C_bd ^ (2 * k) := Finset.sum_le_sum fun _ _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (hW_bd ω) _
            _ = C_bd ^ (2 * k) * Fintype.card (Fin N) := by simp [mul_comm])
    exact integral_mono hint_pow hint_tr fun ω ↦
      (Matrix.isSymm_symmOfUpperTri (fun p ↦ X p ω)).l2_opNorm_pow_two_mul_le_trace hk
  have htr_bd := integral_trace_pow_symmOfUpperTri_le hk hmeas hindep hmean hK hσ hbd hvar
  set V := 4 * σ ^ 2 * (N : ℝ) + 128 * K ^ 2 * (k : ℝ) ^ 4
  have hV_nn : 0 ≤ V := by positivity
  have hNk_le : (N : ℝ) * (k + 1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
    have hN2 : (N : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le
    have hk2 : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k))
    calc (N : ℝ) * (k + 1 : ℝ)
        ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := mul_le_mul hN2 hk2 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_add, two_mul]
  have hpow_le : (∫ ω, ‖W ω‖ ∂μ) ^ (2 * k) ≤ (8 * Real.sqrt V) ^ (2 * k) := by
    calc (∫ ω, ‖W ω‖ ∂μ) ^ (2 * k)
        ≤ (N : ℝ) * (4 : ℝ) ^ (2 * k) * (k + 1 : ℝ) * (V ^ k) :=
          hjensen.trans (htrace_int.trans htr_bd)
      _ = ((N : ℝ) * (k + 1 : ℝ)) * (4 : ℝ) ^ (2 * k) * (V ^ k) := by ring
      _ ≤ (2 : ℝ) ^ (2 * k) * (4 : ℝ) ^ (2 * k) * (V ^ k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNk_le (by positivity))
            (pow_nonneg hV_nn k)
      _ = (8 * Real.sqrt V) ^ (2 * k) := by
          rw [mul_pow, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow,
            show (Real.sqrt V) ^ (2 * k) = ((Real.sqrt V) ^ 2) ^ k by rw [← pow_mul, mul_comm 2 k],
            Real.sq_sqrt hV_nn]
  have hrt_le : ∫ ω, ‖W ω‖ ∂μ ≤ 8 * Real.sqrt V :=
    le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow_le
  have hsqrt_split : Real.sqrt V ≤ 2 * σ * Real.sqrt (N : ℝ) + 12 * K * (k : ℝ) ^ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq1 : (2 * σ * Real.sqrt (N : ℝ)) ^ 2 = 4 * σ ^ 2 * (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
    have hsq2 : (12 * K * (k : ℝ) ^ 2) ^ 2 = 144 * K ^ 2 * (k : ℝ) ^ 4 := by ring
    nlinarith [sq_nonneg K, pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * σ) (Real.sqrt_nonneg (N : ℝ)))
        (by positivity : (0 : ℝ) ≤ 12 * K * (k : ℝ) ^ 2)]
  calc ∫ ω, ‖W ω‖ ∂μ
      ≤ 8 * Real.sqrt V := hrt_le
    _ ≤ 8 * (2 * σ * Real.sqrt (N : ℝ) + 12 * K * (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt_split (by norm_num)
    _ = 16 * σ * Real.sqrt (N : ℝ) + 96 * K * ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 := by
        dsimp only [k]; ring

end TraceMoments

end ProbabilityTheory
