/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.EntropicPotentialBounds

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Probability.Exchangeability.ConditionallyIID.Const
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence

/-!
# Compact Uniform Convergence of Empirical Subgaussian Schrödinger Potentials

Weak-convergence stability and almost sure locally uniform convergence of all partial derivatives
of one-sample and two-sample empirical normalized quadratic Schrödinger potentials under
quadratic-exponential subgaussian marginals. All results are proved unconditionally under
standard Lean axioms.

## Main results

- `MeasureTheory.tendsto_isNormalizedSchroedingerPair_of_weak_subgaussian`:
  deterministic locally uniform convergence of all partial derivatives `D^α` of normalized
  Schrödinger potentials along weakly convergent uniformly subgaussian sequences.
- `MeasureTheory.tendsto_empirical_isNormalizedSchroedingerPair_compact`:
  almost sure locally uniform convergence of all partial derivatives of one-sample and two-sample
  empirical normalized Schrödinger potentials.

## References

- G. Mena and J. Weed, *Statistical bounds for entropic optimal transport: sample complexity
  and the central limit theorem*, Adv. Neural Inf. Process. Syst. 32 (NeurIPS 2019),
  Proposition 4, `arXiv:1905.11882`.
- E. del Barrio, A. González-Sanz, J.-M. Loubes, and J. Niles-Weed, *An Improved Central Limit
  Theorem and Fast Convergence Rates for Entropic Transportation Costs*, SIAM J. Math. Data Sci.
  **5** (2023), no. 3, 639–669, Lemma 2.4, `doi:10.1137/22m149260x`.
- G. Peyré and M. Cuturi, *Computational Optimal Transport*, Foundations and Trends in Machine
  Learning, now Publishers, 2019, `doi:10.1561/9781680835519`.
- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin, 2009, `doi:10.1007/978-3-540-71050-9`.
* Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan Niles-Weed, *An
  improved central limit theorem and fast convergence rates for entropic transportation costs*,
  arXiv:2204.09105 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

private lemma euclidPartialDeriv_sub {d : ℕ} (α : Fin d → ℕ)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (h₁ : ContDiff ℝ (⊤ : ℕ∞) f₁)
    (h₂ : ContDiff ℝ (⊤ : ℕ∞) f₂) (x : EuclideanSpace ℝ (Fin d)) :
    Analysis.euclideanPartialDeriv α (fun z ↦ f₁ z - f₂ z) x =
      Analysis.euclideanPartialDeriv α f₁ x - Analysis.euclideanPartialDeriv α f₂ x := by
  rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
    Analysis.euclideanPartialDeriv_def]
  change iteratedFDeriv ℝ (∑ i, α i) (f₁ - f₂) x _ = _
  rw [iteratedFDeriv_sub_apply
      (h₁.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (h₂.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
    sub_apply]

private lemma le_of_tendsto_closedBall {d : ℕ} {gseq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {g₀ : EuclideanSpace ℝ (Fin d) → ℝ} {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hunif : ∀ R : ℝ, 0 < R → ∀ ε > 0, ∀ᶠ k in atTop,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |gseq k x - g₀ x| < ε)
    (hdom : ∀ k x, |gseq k x| ≤ bound x) (x : EuclideanSpace ℝ (Fin d)) :
    |g₀ x| ≤ bound x := by
  by_contra hlt
  push Not at hlt
  let γ := (|g₀ x| - bound x) / 2
  obtain ⟨k, hk⟩ := (hunif (‖x‖ + 1) (by positivity) γ (by dsimp only [γ]; linarith)).exists
  have hkx := hk x (by simp [Metric.mem_closedBall, dist_zero_right])
  dsimp only [γ] at hkx
  have htri : |g₀ x| - |gseq k x| ≤ |gseq k x - g₀ x| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  linarith [hdom k x]

private lemma exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (h_hered : ∀ R {φ ψ : ℕ → ℕ}, StrictMono ψ → P R φ → P R (φ ∘ ψ))
    (h_tail : ∀ R {φ₁ φ₂ : ℕ → ℕ}, (∀ k ≥ R, φ₁ k = φ₂ k) → P R φ₁ → P R φ₂)
    (h_step : ∀ R (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P R (φ ∘ ψ))
    (φ₀ : ℕ → ℕ) (hφ₀ : StrictMono φ₀) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ R, P R (φ₀ ∘ ψ) := by
  choose sub hsub_mono hsub_P using h_step
  let seq : ℕ → {η : ℕ → ℕ // StrictMono η} :=
    Nat.rec ⟨id, strictMono_id⟩ fun R ih ↦
      ⟨ih.val ∘ sub R (φ₀ ∘ ih.val) (hφ₀.comp ih.property),
        ih.property.comp (hsub_mono R _ _)⟩
  let ψ : ℕ → ℕ := fun n ↦ (seq (n + 1)).val n
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦ by
    change (seq (n + 1)).val n < (seq (n + 1)).val
      (sub (n + 1) (φ₀ ∘ (seq (n + 1)).val) (hφ₀.comp (seq (n + 1)).property) (n + 1))
    exact (seq (n + 1)).property (Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
      ((hsub_mono _ _ _).id_le (n + 1)))
  have hlink : ∀ a d : ℕ, ∃ η : ℕ → ℕ, StrictMono η ∧ (seq (a + d)).val = (seq a).val ∘ η := by
    intro a d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨η, hη, heq⟩ := ih
      refine ⟨η ∘ sub (a + d) (φ₀ ∘ (seq (a + d)).val) (hφ₀.comp (seq (a + d)).property),
        hη.comp (hsub_mono _ _ _), ?_⟩
      exact congr_arg
        (· ∘ sub (a + d) (φ₀ ∘ (seq (a + d)).val) (hφ₀.comp (seq (a + d)).property)) heq
  refine ⟨ψ, hψ_mono, fun R ↦ ?_⟩
  choose link _ hlink_eq using fun d : ℕ ↦ hlink (R + 1) d
  let θ : ℕ → ℕ := fun k ↦ if k ≤ R then k else link (k - R) k
  have hθ_val : ∀ k ≥ R, (seq (R + 1)).val (θ k) = ψ k := fun k hk ↦ by
    by_cases hkR : k = R
    · subst hkR; simp [θ, ψ]
    · have hgt : R < k := lt_of_le_of_ne hk (Ne.symm hkR)
      have hnot : ¬ k ≤ R := not_le.2 hgt
      simp only [θ, hnot, ↓reduceIte]
      have h1 := congr_fun (hlink_eq (k - R)) k
      rw [show R + 1 + (k - R) = k + 1 by omega] at h1
      exact h1.symm
  have hθ_mono : StrictMono θ := strictMono_nat_of_lt_succ fun k ↦ by
    by_cases hk : k + 1 ≤ R
    · have hk' : k ≤ R := by omega
      simp [θ, hk, hk']
    · have hk_ge : R ≤ k := by omega
      exact (seq (R + 1)).property.lt_iff_lt.1 (by
        rw [hθ_val k hk_ge, hθ_val (k + 1) (by omega)]
        exact hψ_mono (Nat.lt_succ_self k))
  have hPR : P R (φ₀ ∘ (seq (R + 1)).val) :=
    hsub_P R (φ₀ ∘ (seq R).val) (hφ₀.comp (seq R).property)
  exact h_tail R (φ₁ := (φ₀ ∘ (seq (R + 1)).val) ∘ θ) (fun k hk ↦ congr_arg φ₀ (hθ_val k hk))
    (h_hered R hθ_mono hPR)

private lemma arzela_ascoli_closedBall_subseq {d : ℕ} (R : ℝ)
    {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {B₀ B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hu_c : ∀ j, ContDiff ℝ 1 (u j))
    (hub : ∀ j, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      |u j x| ≤ B₀ ∧ ‖fderiv ℝ (u j) x‖ ≤ B₁)
    (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R →ᵇ ℝ),
      StrictMono ψ ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        |u (φ (ψ k)) x.val - w x| < ε := by
  let E := EuclideanSpace ℝ (Fin d)
  let B := Metric.closedBall (0 : E) R
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : E) R)
  let g : ℕ → (B →ᵇ ℝ) := fun j ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x : B ↦ u j x.val, (hu_c j).continuous.comp continuous_subtypeVal⟩
  have h_in_s : ∀ (f : B →ᵇ ℝ) (x : B), f ∈ range g → f x ∈ Icc (-B₀) B₀ := by
    rintro _ x ⟨j, rfl⟩; exact abs_le.1 ((hub j x.val x.property).1)
  have h_equi : Equicontinuous ((↑) : range g → B → ℝ) := fun x ↦
    Metric.equicontinuousAt_iff.2 fun ε hε ↦ by
    refine ⟨ε / (B₁ + 1), by positivity, fun y hxy ⟨_, j, rfl⟩ ↦ ?_⟩
    change dist (u j x.val) (u j y.val) < ε
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    have hmv : ‖u j x.val - u j y.val‖ ≤ B₁ * ‖x.val - y.val‖ :=
      (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ ↦ ((hu_c j).differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz ↦ (hub j z hz).2) y.property x.property
    have hdist : ‖x.val - y.val‖ < ε / (B₁ + 1) := by
      simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hxy
    calc ‖u j x.val - u j y.val‖
      _ ≤ B₁ * (ε / (B₁ + 1)) := hmv.trans (mul_le_mul_of_nonneg_left hdist.le hB₁)
      _ < (B₁ + 1) * (ε / (B₁ + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one B₁) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hcomp := BoundedContinuousFunction.arzela_ascoli (Icc (-B₀) B₀) isCompact_Icc
    (range g) h_in_s h_equi
  obtain ⟨w, _, ψ, hψ, htend⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure ⟨φ k, rfl⟩
  refine ⟨ψ, w, hψ, fun ε hε ↦ ?_⟩
  filter_upwards [htend.eventually (Metric.ball_mem_nhds _ hε)] with k hk x
  exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hk

private lemma continuous_and_unif_of_closedBall_limits {d : ℕ}
    {w : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (w_ball : ∀ N : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N + 1 : ℕ) : ℝ) →ᵇ ℝ)
    (hw_ball : ∀ N : ℕ, ∀ ε' > 0, ∀ᶠ k in atTop,
      ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N + 1 : ℕ) : ℝ),
        |w k x.val - w_ball N x| < ε') :
    ∃ w_lim : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous w_lim ∧
      ∀ R' : ℝ, 0 < R' → ∀ ε' > 0, ∀ᶠ k in atTop,
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R', |w k x - w_lim x| < ε' := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmem_ceil : ∀ x : E, x ∈ Metric.closedBall (0 : E) ((Nat.ceil ‖x‖ + 1 : ℕ) : ℝ) :=
    fun x ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      push_cast
      linarith [Nat.le_ceil ‖x‖]
  let w_lim : E → ℝ := fun x ↦ w_ball (Nat.ceil ‖x‖) ⟨x, hmem_ceil x⟩
  have hw_agree : ∀ (N : ℕ) (x : Metric.closedBall (0 : E) ((N + 1 : ℕ) : ℝ)),
      w_ball N x = w_lim x.val := fun N x ↦ by
    have ht1 : Tendsto (fun k ↦ w k x.val) atTop (𝓝 (w_ball N x)) :=
      Metric.tendsto_atTop.2 fun ε' hε' ↦
        let ⟨K₀, hK₀⟩ := eventually_atTop.1 (hw_ball N ε' hε')
        ⟨K₀, fun k hk ↦ by rw [Real.dist_eq]; exact hK₀ k hk x⟩
    have ht2 : Tendsto (fun k ↦ w k x.val) atTop (𝓝 (w_lim x.val)) :=
      Metric.tendsto_atTop.2 fun ε' hε' ↦
        let ⟨K₀, hK₀⟩ := eventually_atTop.1 (hw_ball (Nat.ceil ‖x.val‖) ε' hε')
        ⟨K₀, fun k hk ↦ by rw [Real.dist_eq]; exact hK₀ k hk ⟨x.val, hmem_ceil x.val⟩⟩
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨w_lim, continuous_iff_continuousAt.2 fun x₀ ↦ ?_, fun R' _ ε' hε' ↦ ?_⟩
  · let N := Nat.ceil ‖x₀‖
    have hx₀_ball : x₀ ∈ Metric.ball (0 : E) ((N + 1 : ℕ) : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right]
      push_cast
      linarith [Nat.le_ceil ‖x₀‖]
    have h_on : ContinuousOn w_lim (Metric.closedBall (0 : E) ((N + 1 : ℕ) : ℝ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (w_ball N).continuous.congr fun x ↦ hw_agree N x
    exact (h_on x₀ (Metric.ball_subset_closedBall hx₀_ball)).continuousAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx₀_ball) Metric.ball_subset_closedBall)
  · let N := Nat.ceil R'
    filter_upwards [hw_ball N ε' hε'] with k hk x hx
    have hx' : x ∈ Metric.closedBall (0 : E) ((N + 1 : ℕ) : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      push_cast
      linarith [Nat.le_ceil R']
    rw [← hw_agree N ⟨x, hx'⟩]
    exact hk ⟨x, hx'⟩

private lemma tendsto_integral_of_uniform_compact_and_subgaussian {d : ℕ} [NeZero d] {τ : ℝ}
    {μseq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hweak : Tendsto μseq atTop (𝓝 μ₀))
    (hsub_seq : ∀ k, IsEuclideanSubgaussian τ (μseq k : Measure (EuclideanSpace ℝ (Fin d))))
    (hsub_0 : IsEuclideanSubgaussian τ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))))
    {hseq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {h₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_seq : ∀ k, Continuous (hseq k)) (hc_0 : Continuous h₀)
    (hunif : ∀ R : ℝ, 0 < R → ∀ ε > 0, ∀ᶠ k in atTop,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |hseq k x - h₀ x| < ε)
    {A : ℝ} (hA : 0 ≤ A)
    (hdom : ∀ k x, |hseq k x| ≤ A * Real.exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2))) :
    Tendsto (fun k ↦ ∫ x, hseq k x ∂(μseq k : Measure (EuclideanSpace ℝ (Fin d)))) atTop
      (𝓝 (∫ x, h₀ x ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin d))))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hτ := hsub_0.sigma_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hdom_0 : ∀ x : E, |h₀ x| ≤ A * Real.exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2)) :=
    le_of_tendsto_closedBall hunif hdom
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: choose truncation radius R so the subgaussian tails are at most ε / 8
  let K_tail : ℝ := Real.sqrt (4 * (d : ℝ) * τ ^ 2 * ((A + 1) * (16 / ε)))
  let R : ℝ := K_tail + 2
  have hR_pos : 0 < R := by dsimp only [R, K_tail]; positivity
  have htail_pt : ∀ x : E, R - 1 ≤ ‖x‖ →
      A * Real.exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2)) ≤
        (ε / 16) * Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * τ ^ 2)) := fun x hxR ↦ by
    have hK_le : K_tail ≤ ‖x‖ := by dsimp only [R] at hxR; linarith
    have hsq : 4 * (d : ℝ) * τ ^ 2 * ((A + 1) * (16 / ε)) ≤ ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hK_le 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hexp_ge : (A + 1) * (16 / ε) ≤
        Real.exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2)) := by
      have hdiv : (A + 1) * (16 / ε) ≤ ‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2) :=
        (le_div_iff₀ (by positivity)).2 (by linarith)
      exact hdiv.trans (by linarith [Real.add_one_le_exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2))])
    have hA_le : A ≤ (ε / 16) * Real.exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hexp_ge (show 0 ≤ ε / 16 by positivity)
      have hlhs : (ε / 16) * ((A + 1) * (16 / ε)) = A + 1 := by field_simp [hε.ne']
      linarith
    calc A * Real.exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2))
      _ ≤ ((ε / 16) * Real.exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2))) *
            Real.exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2)) :=
          mul_le_mul_of_nonneg_right hA_le (Real.exp_nonneg _)
      _ = (ε / 16) * Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * τ ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  -- Step 2: define radial cutoff χ supported in B(0, R) and bounded continuous test φ_b = χ * h₀
  let χ : E → ℝ := fun x ↦ max 0 (min 1 (R - ‖x‖))
  have hχ_c : Continuous χ :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_one : ∀ x : E, ‖x‖ ≤ R - 1 → χ x = 1 := fun x hx ↦ by
    dsimp only [χ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ_zero : ∀ x : E, R ≤ ‖x‖ → χ x = 0 := fun x hx ↦ by
    dsimp only [χ]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  let φ_b : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ χ x * h₀ x)
    (hχ_c.mul hc_0) ((A + 1) * Real.exp (R ^ 2 / (4 * (d : ℝ) * τ ^ 2))) fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_01 x).1]
      by_cases hxR : R ≤ ‖x‖
      · rw [hχ_zero x hxR, zero_mul]; positivity
      · push Not at hxR
        calc χ x * |h₀ x| ≤ 1 * (A * Real.exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2))) :=
              mul_le_mul (hχ_01 x).2 (hdom_0 x) (abs_nonneg _) zero_le_one
          _ ≤ (A + 1) * Real.exp (R ^ 2 / (4 * (d : ℝ) * τ ^ 2)) := by
              rw [one_mul]
              exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg x) hxR.le 2) (by positivity)))
                (Real.exp_nonneg _) (by positivity)
  -- Step 3: combine uniform convergence on B_R, weak convergence on φ_b, and tail estimates
  have htend_φ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) φ_b
  have hev_unif := hunif R hR_pos (ε / 4) (by positivity)
  have hev_weak := htend_φ.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hev_unif.and hev_weak)
  refine ⟨N₁, fun k hk ↦ ?_⟩
  obtain ⟨hk_unif, hk_weak⟩ := hN₁ k hk
  have htail_int : ∀ (ν : Measure E) [IsProbabilityMeasure ν], IsEuclideanSubgaussian τ ν →
      ∀ (g : E → ℝ), Continuous g →
      (∀ x, |g x| ≤ A * Real.exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2))) →
      Integrable g ν ∧ Integrable (fun x ↦ χ x * g x) ν ∧
        |∫ x, (1 - χ x) * g x ∂ν| ≤ ε / 8 := fun ν _ hν g hg_c hg_d ↦ by
    have hg_int : Integrable g ν :=
      ((hν.integrable_exp_add_quarter_norm_sq 0).const_mul A).mono' hg_c.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, zero_mul, zero_add]; exact hg_d x)
    have hχg_int : Integrable (fun x ↦ χ x * g x) ν :=
      hg_int.mono (hχ_c.mul hg_c).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_01 x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχ_01 x).2)
    have h1_int : Integrable (fun x ↦ (1 - χ x) * g x) ν :=
      (hg_int.sub hχg_int).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    refine ⟨hg_int, hχg_int, ?_⟩
    calc |∫ x, (1 - χ x) * g x ∂ν|
      _ ≤ ∫ x, |(1 - χ x) * g x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ x, (ε / 16) * Real.exp (‖x‖ ^ 2 / (2 * (d : ℝ) * τ ^ 2)) ∂ν :=
          integral_mono h1_int.abs (hν.integrable_exp.const_mul _) fun x ↦ by
            rw [abs_mul, abs_of_nonneg (by linarith [(hχ_01 x).2])]
            by_cases hx1 : ‖x‖ ≤ R - 1
            · rw [hχ_one x hx1, sub_self, zero_mul]; positivity
            · push Not at hx1
              exact (mul_le_of_le_one_left (abs_nonneg _)
                (by linarith [(hχ_01 x).1])).trans ((hg_d x).trans (htail_pt x hx1.le))
      _ ≤ (ε / 16) * 2 := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hν.integral_exp_le (by positivity)
      _ = ε / 8 := by ring
  obtain ⟨hsk_int, hχsk_int, htail_k⟩ :=
    htail_int (μseq k) (hsub_seq k) (hseq k) (hc_seq k) (hdom k)
  obtain ⟨hs0_int, hχs0_int, htail_0⟩ := htail_int μ₀ hsub_0 h₀ hc_0 hdom_0
  have hχ_diff : |∫ x, χ x * (hseq k x - h₀ x) ∂(μseq k : Measure E)| ≤ ε / 4 := by
    have hint_d : Integrable (fun x ↦ χ x * (hseq k x - h₀ x)) (μseq k : Measure E) :=
      (hχsk_int.sub (BoundedContinuousFunction.integrable (μseq k : Measure E) φ_b)).congr
        (ae_of_all _ fun x ↦ by change χ x * hseq k x - χ x * h₀ x = _; ring)
    calc |∫ x, χ x * (hseq k x - h₀ x) ∂(μseq k : Measure E)|
      _ ≤ ∫ x, |χ x * (hseq k x - h₀ x)| ∂(μseq k : Measure E) := abs_integral_le_integral_abs
      _ ≤ ∫ _, (ε / 4) ∂(μseq k : Measure E) := integral_mono hint_d.abs (integrable_const _)
          fun x ↦ by
            rw [abs_mul, abs_of_nonneg (hχ_01 x).1]
            by_cases hxR : ‖x‖ ≤ R
            · exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_01 x).2).trans
                (hk_unif x (by simpa [Metric.mem_closedBall, dist_zero_right] using hxR)).le
            · push Not at hxR; rw [hχ_zero x hxR.le, zero_mul]; positivity
      _ = ε / 4 := by simp
  have hsplit_k : ∫ x, hseq k x ∂(μseq k : Measure E) =
      ∫ x, (1 - χ x) * hseq k x ∂(μseq k : Measure E) +
        ∫ x, χ x * (hseq k x - h₀ x) ∂(μseq k : Measure E) +
        ∫ x, φ_b x ∂(μseq k : Measure E) := by
    have hφ_int := BoundedContinuousFunction.integrable (μseq k : Measure E) φ_b
    have h1_int : Integrable (fun x ↦ (1 - χ x) * hseq k x) (μseq k : Measure E) :=
      (hsk_int.sub hχsk_int).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hd_int : Integrable (fun x ↦ χ x * (hseq k x - h₀ x)) (μseq k : Measure E) :=
      (hχsk_int.sub hφ_int).congr
        (ae_of_all _ fun x ↦ by change χ x * hseq k x - χ x * h₀ x = _; ring)
    have h12_int : Integrable (fun x ↦ (1 - χ x) * hseq k x + χ x * (hseq k x - h₀ x))
        (μseq k : Measure E) := h1_int.add hd_int
    rw [← integral_add h1_int hd_int, ← integral_add h12_int hφ_int]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      change hseq k x = ((1 - χ x) * hseq k x + χ x * (hseq k x - h₀ x)) + χ x * h₀ x; ring)
  have hsplit_0 : ∫ x, h₀ x ∂(μ₀ : Measure E) =
      ∫ x, (1 - χ x) * h₀ x ∂(μ₀ : Measure E) + ∫ x, φ_b x ∂(μ₀ : Measure E) := by
    have hφ_int := BoundedContinuousFunction.integrable (μ₀ : Measure E) φ_b
    have h1_int : Integrable (fun x ↦ (1 - χ x) * h₀ x) (μ₀ : Measure E) :=
      (hs0_int.sub hχs0_int).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    rw [← integral_add h1_int hφ_int]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      change h₀ x = (1 - χ x) * h₀ x + χ x * h₀ x; ring)
  rw [Real.dist_eq, hsplit_k, hsplit_0]
  rw [Real.dist_eq] at hk_weak
  have habs_4 : ∀ a b c d_1 e_1 : ℝ,
      |(a + b + c) - (d_1 + e_1)| ≤ |a| + |b| + |c - e_1| + |d_1| := fun a b c d_1 e_1 ↦ by
    rw [show (a + b + c) - (d_1 + e_1) = a + b + (c - e_1) + (-d_1) by ring]
    have h1 := abs_add_le (a + b + (c - e_1)) (-d_1)
    have h2 := abs_add_le (a + b) (c - e_1)
    have h3 := abs_add_le a b
    rw [abs_neg] at h1; linarith
  linarith [habs_4 (∫ x, (1 - χ x) * hseq k x ∂(μseq k : Measure E))
    (∫ x, χ x * (hseq k x - h₀ x) ∂(μseq k : Measure E))
    (∫ x, φ_b x ∂(μseq k : Measure E))
    (∫ x, (1 - χ x) * h₀ x ∂(μ₀ : Measure E))
    (∫ x, φ_b x ∂(μ₀ : Measure E))]

private lemma marginal_limit_of_weak_subgaussian {d : ℕ} [NeZero d] {τ : ℝ}
    {νseq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {Q₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hν_weak : Tendsto νseq atTop (𝓝 Q₀))
    (hν_sub : ∀ k, IsEuclideanSubgaussian τ (νseq k : Measure (EuclideanSpace ℝ (Fin d))))
    (hQ_sub : IsEuclideanSubgaussian τ (Q₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d))
    {a : ℕ → ℝ} {a_lim : ℝ} (ha_tend : Tendsto a atTop (𝓝 a_lim))
    {b : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {b_lim : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb_c : ∀ k, Continuous (b k)) (hb_lim_c : Continuous b_lim)
    (hb_unif : ∀ R' : ℝ, 0 < R' → ∀ ε' > 0, ∀ᶠ k in atTop,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R', |b k y - b_lim y| < ε')
    {B_0 : ℕ → ℝ}
    (hb_ball : ∀ (N k : ℕ), ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      ((N + 1 : ℕ) : ℝ), |b k y| ≤ B_0 N)
    (ha_ub : ∀ k, a k - ‖x‖ ^ 2 / 2 ≤ (d : ℝ) * τ ^ 2 + 2 * (d : ℝ) * τ * ‖x‖)
    (hb_ub : ∀ k y, b k y - ‖y‖ ^ 2 / 2 ≤ (d : ℝ) * τ ^ 2 + 2 * (d : ℝ) * τ * ‖y‖)
    (h_int_one : ∀ k, ∫ y, Real.exp (a k + b k y - ‖x - y‖ ^ 2 / 2)
      ∂(νseq k : Measure (EuclideanSpace ℝ (Fin d))) = 1) :
    Integrable (fun y ↦ Real.exp ((a_lim + b_lim y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0)))
      (Q₀ : Measure (EuclideanSpace ℝ (Fin d))) ∧
    ∫ y, Real.exp ((a_lim + b_lim y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0))
      ∂(Q₀ : Measure (EuclideanSpace ℝ (Fin d))) = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hτ := hQ_sub.sigma_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  simp only [NNReal.coe_one, div_one]
  -- Step 1: establish uniform subgaussian exponential domination in y
  let B_lin := 2 * (d : ℝ) * τ + ‖x‖
  let A_x := Real.exp (2 * (d : ℝ) * τ ^ 2 + 2 * (d : ℝ) * τ * ‖x‖ +
    2 * (d : ℝ) * τ ^ 2 * B_lin ^ 2)
  have hexp_dom : ∀ k y,
      Real.exp (a k + b k y - ‖x - y‖ ^ 2 / 2) ≤
        A_x * Real.exp (‖y‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2)) := fun k y ↦ by
    have hax := ha_ub k
    have hby := hb_ub k y
    have hsum : a k + b k y - ‖x - y‖ ^ 2 / 2 ≤
        2 * (d : ℝ) * τ ^ 2 + 2 * (d : ℝ) * τ * ‖x‖ + B_lin * ‖y‖ := by
      dsimp only [B_lin]
      linarith [norm_sub_sq_real x y, real_inner_le_norm x y]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 (hsum.trans ?_)
    have hsq : 0 ≤ (‖y‖ / (2 * Real.sqrt d * τ) - 2 * Real.sqrt d * τ * B_lin) ^ 2 :=
      sq_nonneg _
    have hexp_sq : (‖y‖ / (2 * Real.sqrt d * τ) - 2 * Real.sqrt d * τ * B_lin) ^ 2 =
        ‖y‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2) - 2 * B_lin * ‖y‖ +
          4 * (d : ℝ) * τ ^ 2 * B_lin ^ 2 := by
      have hsd : (Real.sqrt d) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      field_simp [hd_pos.ne', hτ.ne']
      rw [hsd]
      ring
    have hq_nn : 0 ≤ ‖y‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2) := by positivity
    linarith
  -- Step 2: deduce locally uniform convergence of the exponential kernel on closed balls
  have hexp_unif : ∀ R' : ℝ, 0 < R' → ∀ ε' > 0, ∀ᶠ k in atTop,
      ∀ y ∈ Metric.closedBall (0 : E) R',
        |Real.exp (a k + b k y - ‖x - y‖ ^ 2 / 2) -
          Real.exp (a_lim + b_lim y - ‖x - y‖ ^ 2 / 2)| < ε' := fun R' hR' ε' hε' ↦ by
    let M_e := A_x * Real.exp (R' ^ 2 / (4 * (d : ℝ) * τ ^ 2)) +
      Real.exp (|a_lim| + B_0 (Nat.ceil R') + 1)
    let δ' := min 1 (ε' / (2 * (M_e + 1)))
    have hδ' : 0 < δ' := lt_min zero_lt_one (by positivity)
    filter_upwards [ha_tend.eventually (Metric.ball_mem_nhds _ (half_pos hδ')),
      hb_unif R' hR' (δ' / 2) (half_pos hδ')] with k hka hkb y hy
    have hyR' : ‖y‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have harg_diff : |(a k + b k y - ‖x - y‖ ^ 2 / 2) -
        (a_lim + b_lim y - ‖x - y‖ ^ 2 / 2)| < δ' := by
      rw [Real.dist_eq] at hka
      have hby := hkb y hy
      have : (a k + b k y - ‖x - y‖ ^ 2 / 2) - (a_lim + b_lim y - ‖x - y‖ ^ 2 / 2) =
          (a k - a_lim) + (b k y - b_lim y) := by ring
      rw [this]
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hmax_exp : max (Real.exp (a k + b k y - ‖x - y‖ ^ 2 / 2))
        (Real.exp (a_lim + b_lim y - ‖x - y‖ ^ 2 / 2)) ≤ M_e := by
      have hb1 : Real.exp (a k + b k y - ‖x - y‖ ^ 2 / 2) ≤
          A_x * Real.exp (R' ^ 2 / (4 * (d : ℝ) * τ ^ 2)) :=
        (hexp_dom k y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg y) hyR' 2)
            (by positivity))) (by positivity))
      exact max_le (hb1.trans (le_add_of_nonneg_right (Real.exp_nonneg _))) (by
        have hb_lim_bd : |b_lim y| ≤ B_0 (Nat.ceil R') + 1 := by
          have hby := hkb y hy
          have hbk := hb_ball (Nat.ceil R') k y (by
            rw [Metric.mem_closedBall, dist_zero_right]
            push_cast
            linarith [Nat.le_ceil R'])
          have hd_le1 : δ' ≤ 1 := min_le_left _ _
          have htri : |b_lim y| - |b k y| ≤ |b k y - b_lim y| := by
            rw [abs_sub_comm]
            exact abs_sub_abs_le_abs_sub _ _
          linarith
        refine (Real.exp_le_exp.2 ?_).trans
          (le_add_of_nonneg_left (by dsimp only [A_x]; positivity))
        linarith [le_abs_self a_lim, le_abs_self (b_lim y), sq_nonneg ‖x - y‖])
    let t₁ := a k + b k y - ‖x - y‖ ^ 2 / 2
    let t₂ := a_lim + b_lim y - ‖x - y‖ ^ 2 / 2
    have hmvt : ‖Real.exp t₁ - Real.exp t₂‖ ≤ M_e * ‖t₁ - t₂‖ :=
      (convex_Icc (min t₁ t₂) (max t₁ t₂)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg t)]
          refine (Real.exp_le_exp.2 ht.2).trans ?_
          rcases max_choice t₁ t₂ with hm | hm
          · rw [hm]; exact le_trans (le_max_left _ _) hmax_exp
          · rw [hm]; exact le_trans (le_max_right _ _) hmax_exp)
        ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hMδ : M_e * δ' < ε' := by
      have hle : δ' ≤ ε' / (2 * (M_e + 1)) := min_le_right _ _
      have hMe_nn : 0 ≤ M_e := by dsimp only [M_e, A_x]; positivity
      calc M_e * δ' ≤ M_e * (ε' / (2 * (M_e + 1))) := mul_le_mul_of_nonneg_left hle hMe_nn
        _ < 2 * (M_e + 1) * (ε' / (2 * (M_e + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε' := mul_div_cancel₀ ε' (by positivity)
    exact (hmvt.trans (mul_le_mul_of_nonneg_left harg_diff.le
      (by dsimp only [M_e, A_x]; positivity))).trans_lt hMδ
  -- Step 3: pass the integral identity and subgaussian tail bound to the limit
  have htend_int := tendsto_integral_of_uniform_compact_and_subgaussian
    (hseq := fun k y ↦ Real.exp (a k + b k y - ‖x - y‖ ^ 2 / 2))
    (h₀ := fun y ↦ Real.exp (a_lim + b_lim y - ‖x - y‖ ^ 2 / 2)) (A := A_x)
    hν_weak hν_sub hQ_sub
    (fun k ↦ Real.continuous_exp.comp (((continuous_const.add (hb_c k)).sub
      (((continuous_const.sub continuous_id).norm.pow 2).div_const 2))))
    (Real.continuous_exp.comp (((continuous_const.add hb_lim_c).sub
      (((continuous_const.sub continuous_id).norm.pow 2).div_const 2))))
    hexp_unif (Real.exp_nonneg _)
    (fun k y ↦ by rw [abs_of_nonneg (Real.exp_nonneg _)]; exact hexp_dom k y)
  have heq1 := tendsto_nhds_unique htend_int
    (tendsto_const_nhds.congr fun k ↦ (h_int_one k).symm)
  have hdom0 : ∀ y, Real.exp (a_lim + b_lim y - ‖x - y‖ ^ 2 / 2) ≤
      A_x * Real.exp (‖y‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2)) := fun y ↦ by
    have h := le_of_tendsto_closedBall hexp_unif
      (fun k z ↦ by rw [abs_of_nonneg (Real.exp_nonneg _)]; exact hexp_dom k z) y
    rwa [abs_of_nonneg (Real.exp_nonneg _)] at h
  have hlim_y_c : Continuous (fun y ↦ Real.exp (a_lim + b_lim y - ‖x - y‖ ^ 2 / 2)) := by
    fun_prop
  exact ⟨((hQ_sub.integrable_exp_add_quarter_norm_sq 0).const_mul A_x).mono'
    hlim_y_c.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), zero_mul, zero_add]; exact hdom0 y), heq1⟩

private def evalBasis {d m : ℕ} (p : Fin m → Fin d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedFDeriv ℝ m φ z (fun k ↦ EuclideanSpace.single (p k) (1 : ℝ))

private lemma contDiff_evalBasis {d m : ℕ} (p : Fin m → Fin d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (evalBasis p φ) := by
  let L : (EuclideanSpace ℝ (Fin d) [×m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ ↦ EuclideanSpace ℝ (Fin d)) ℝ
      (fun k ↦ EuclideanSpace.single (p k) (1 : ℝ))
  exact L.contDiff.comp (contDiff_infty.2 fun s ↦
    (hφ.of_le (by simp : ((s + m : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).iteratedFDeriv_right'
      (m := s) (i := m))

private lemma fderiv_evalBasis_apply {d m : ℕ} (p : Fin m → Fin d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (z v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (evalBasis p φ) z v =
      iteratedFDeriv ℝ (m + 1) φ z (Fin.cons v fun k ↦ EuclideanSpace.single (p k) (1 : ℝ)) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m φ) z :=
    hφ.differentiable_iteratedFDeriv (m := m) (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top m)) z
  have h1 := hd.iteratedFDeriv_succ_apply_left'
    (m := Fin.cons v fun k ↦ EuclideanSpace.single (p k) (1 : ℝ))
  simp only [Fin.cons_zero, Fin.tail_cons] at h1
  exact h1.symm

private lemma tendsto_evalBasis_of_zero {d : ℕ}
    {w : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hw_c : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (w j))
    (h0 : ∀ R : ℝ, 0 < R → ∀ ε > 0, ∀ᶠ j in atTop,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |w j x| < ε)
    (hbd : ∀ (k : ℕ) (R : ℝ), 0 < R → ∃ M ≥ 0, ∀ j,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖iteratedFDeriv ℝ k (w j) x‖ ≤ M) :
    ∀ (m : ℕ) (p : Fin m → Fin d) (R : ℝ), 0 < R → ∀ ε > 0, ∀ᶠ j in atTop,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, |evalBasis p (w j) x| < ε := by
  intro m
  induction m with
  | zero =>
    intro p R hR ε hε
    simpa [evalBasis, iteratedFDeriv_zero_apply] using h0 R hR ε hε
  | succ m ih =>
    intro p R hR ε hε
    let e := EuclideanSpace.single (p 0) (1 : ℝ)
    have he_norm : ‖e‖ ≤ 1 :=
      (PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) (p 0) (1 : ℝ)).trans (by simp) |>.le
    let p' : Fin m → Fin d := Fin.tail p
    have hp_cons : (fun k : Fin (m + 1) ↦ EuclideanSpace.single (p k) (1 : ℝ)) =
        Fin.cons e (fun k ↦ EuclideanSpace.single (p' k) (1 : ℝ)) := by
      ext k i; refine Fin.cases rfl (fun _ ↦ rfl) k
    -- Step 1: choose step size h balancing the C⁰ error on B_{R+1} against the M₂ * h tail
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := hbd (m + 2) (R + 1) (by positivity)
    let h : ℝ := min 1 (ε / (2 * (M₂ + 1)))
    have hh_pos : 0 < h := lt_min zero_lt_one (by positivity)
    have hh_le1 : h ≤ 1 := min_le_left _ _
    have hh_M₂ : M₂ * h < ε / 2 := by
      have hle : h ≤ ε / (2 * (M₂ + 1)) := min_le_right _ _
      calc M₂ * h ≤ M₂ * (ε / (2 * (M₂ + 1))) := mul_le_mul_of_nonneg_left hle hM₂_nn
        _ < (M₂ + 1) * (ε / (2 * (M₂ + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one M₂) (by positivity)
        _ = ε / 2 := by field_simp [show (M₂ + 1) ≠ 0 by positivity]
    filter_upwards [ih p' (R + 1) (by positivity) (h * ε / 4) (by positivity)] with j hj x hx
    have hx_R : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hseg_in : ∀ t ∈ Icc (0 : ℝ) h,
        x + t • e ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) :=
      fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖x + t • e‖ ≤ ‖x‖ + ‖t • e‖ := norm_add_le _ _
          _ = ‖x‖ + t * ‖e‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
          _ ≤ R + 1 * 1 := add_le_add hx_R
              (mul_le_mul (ht.2.trans hh_le1) he_norm (norm_nonneg _) zero_le_one)
          _ = R + 1 := by ring
    -- Step 2: apply the mean value theorem to t ↦ evalBasis p' (w j) (x + t • e) - t * ∂_e
    let g_t : ℝ → ℝ := fun t ↦ evalBasis p' (w j) (x + t • e) - t * evalBasis p (w j) x
    have hg_der : ∀ t ∈ Icc (0 : ℝ) h,
        HasDerivAt g_t (evalBasis p (w j) (x + t • e) - evalBasis p (w j) x) t := fun t _ ↦ by
      have hd1 : HasFDerivAt (evalBasis p' (w j))
          (fderiv ℝ (evalBasis p' (w j)) (x + t • e)) (x + t • e) :=
        ((contDiff_evalBasis p' (hw_c j)).differentiable (by simp) (x + t • e)).hasFDerivAt
      have hd_comp := hd1.comp_hasDerivAt t (((hasDerivAt_id t).smul_const e).const_add x)
      simp only [one_smul] at hd_comp
      rw [fderiv_evalBasis_apply p' (hw_c j), ← hp_cons] at hd_comp
      exact hd_comp.sub
        ((hasDerivAt_id t).mul_const (evalBasis p (w j) x) |>.congr_deriv (one_mul _))
    have hg_lip : ∀ t ∈ Icc (0 : ℝ) h,
        ‖evalBasis p (w j) (x + t • e) - evalBasis p (w j) x‖ ≤ M₂ * h := fun t ht ↦ by
      have hmv : ‖evalBasis p (w j) (x + t • e) - evalBasis p (w j) x‖ ≤ M₂ * ‖(x + t • e) - x‖ :=
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))
          |>.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z _ ↦ ((contDiff_evalBasis p (hw_c j)).differentiable (by simp) z)
            |>.hasFDerivAt.hasFDerivWithinAt)
          (fun z hz ↦ by
            refine ContinuousLinearMap.opNorm_le_bound _ hM₂_nn fun v ↦ ?_
            rw [fderiv_evalBasis_apply p (hw_c j) z v]
            let uvec : Fin (m + 2) → EuclideanSpace ℝ (Fin d) :=
              Fin.cons v fun k ↦ EuclideanSpace.single (p k) (1 : ℝ)
            let bvec : Fin (m + 2) → ℝ :=
              Fin.cons (α := fun _ ↦ ℝ) ‖v‖ (fun _ : Fin (m + 1) ↦ (1 : ℝ))
            have hunits : ∀ r : Fin (m + 2), ‖uvec r‖ ≤ bvec r := fun r ↦ by
              refine Fin.cases (motive := fun r ↦ ‖uvec r‖ ≤ bvec r) le_rfl (fun k ↦ ?_) r
              change ‖EuclideanSpace.single (p k) (1 : ℝ)‖ ≤ 1
              exact ((PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) (p k) (1 : ℝ)).trans norm_one).le
            exact ((iteratedFDeriv ℝ (m + 2) (w j) z).le_opNorm_mul_prod_of_le hunits).trans
              (by dsimp only [bvec]; rw [Fin.prod_univ_succ];
                  simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const_one, mul_one];
                  exact mul_le_mul_of_nonneg_right (hM₂ j z hz) (norm_nonneg v)))
          (by simpa using hseg_in 0 ⟨le_rfl, hh_pos.le⟩)
          (hseg_in t ht)
      refine hmv.trans ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right ht.1 he_norm).trans ht.2) hM₂_nn
    have hmvt := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hg_der t ht).hasDerivWithinAt) hg_lip
      ⟨le_rfl, hh_pos.le⟩ ⟨hh_pos.le, le_rfl⟩
    dsimp only [g_t] at hmvt
    simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at hmvt
    have h_end1 : |evalBasis p' (w j) (x + h • e)| < h * ε / 4 :=
      hj (x + h • e) (hseg_in h ⟨hh_pos.le, le_rfl⟩)
    have h_end0 : |evalBasis p' (w j) x| < h * ε / 4 :=
      hj x (by simpa using hseg_in 0 ⟨le_rfl, hh_pos.le⟩)
    have hh_mul : h * |evalBasis p (w j) x| < h * ε := by
      have habs_h : |h * evalBasis p (w j) x| = h * |evalBasis p (w j) x| := by
        rw [abs_mul, abs_of_pos hh_pos]
      have htri : |h * evalBasis p (w j) x| ≤
          |(evalBasis p' (w j) (x + h • e) - h * evalBasis p (w j) x) -
            evalBasis p' (w j) x| +
          |evalBasis p' (w j) (x + h • e)| + |evalBasis p' (w j) x| := by
        rw [← abs_neg (h * evalBasis p (w j) x), show -(h * evalBasis p (w j) x) =
            ((evalBasis p' (w j) (x + h • e) - h * evalBasis p (w j) x) -
              evalBasis p' (w j) x) +
            (-evalBasis p' (w j) (x + h • e)) + evalBasis p' (w j) x by ring]
        have h1 := abs_add_le
          (((evalBasis p' (w j) (x + h • e) - h * evalBasis p (w j) x) -
            evalBasis p' (w j) x) + (-evalBasis p' (w j) (x + h • e)))
          (evalBasis p' (w j) x)
        have h2 := abs_add_le
          ((evalBasis p' (w j) (x + h • e) - h * evalBasis p (w j) x) - evalBasis p' (w j) x)
          (-evalBasis p' (w j) (x + h • e))
        rw [abs_neg] at h2
        linarith
      have hlt1 : M₂ * h * |h| < h * (ε / 2) := by
        rw [abs_of_pos hh_pos, mul_comm (M₂ * h) h]
        exact mul_lt_mul_of_pos_left hh_M₂ hh_pos
      linarith
    exact lt_of_mul_lt_mul_left hh_mul hh_pos.le

private lemma iteratedFDeriv_sub_bound_closedBall {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 ≤ τ)
    {fseq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq_c : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fseq j)) (hf₀_c : ContDiff ℝ (⊤ : ℕ∞) f₀)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (h0_seq : ∀ j x, |fseq j x| ≤ C₀ * (1 + τ ^ 4) * (1 + ‖x‖ ^ 2))
    (h0_lim : ∀ x, |f₀ x| ≤ C₀ * (1 + τ ^ 4) * (1 + ‖x‖ ^ 2))
    (hk_bd : ∀ k : ℕ, 0 < k → ∃ C_k : ℝ, 0 ≤ C_k ∧
      (∀ j, ∀ β : Fin d → ℕ, ∑ i, β i = k → ∀ x,
        |Analysis.euclideanPartialDeriv β (fseq j) x| ≤ C_k * (1 + τ ^ (3 * k)) * (1 + ‖x‖ ^ k)) ∧
      (∀ β : Fin d → ℕ, ∑ i, β i = k → ∀ x,
        |Analysis.euclideanPartialDeriv β f₀ x| ≤ C_k * (1 + τ ^ (3 * k)) * (1 + ‖x‖ ^ k))) :
    ∀ (k : ℕ) (R : ℝ), 0 < R → ∃ M ≥ 0, ∀ j,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖iteratedFDeriv ℝ k (fun z ↦ fseq j z - f₀ z) x‖ ≤ M := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  intro k R hR
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨2 * (C₀ * (1 + τ ^ 4) * (1 + R ^ 2)), by positivity, fun j x hx ↦ ?_⟩
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h1 := h0_seq j x
    have h2 := h0_lim x
    have hR2 : 1 + ‖x‖ ^ 2 ≤ 1 + R ^ 2 := by gcongr
    refine (abs_sub _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_left hR2 (show 0 ≤ C₀ * (1 + τ ^ 4) by positivity)]
  · obtain ⟨C_k, hCk_nn, hk_seq, hk_lim⟩ := hk_bd k hk_pos
    let M_p := 2 * (C_k * (1 + τ ^ (3 * k)) * (1 + R ^ k))
    refine ⟨(d : ℝ) ^ k * M_p, by positivity, fun j x hx ↦ ?_⟩
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    refine Analysis.norm_iteratedFDeriv_le_mul_sup_euclideanPartialDeriv (by positivity)
      (((hseq_c j).sub hf₀_c).of_le (by simp)) fun β hβ ↦ ?_
    rw [euclidPartialDeriv_sub β (hseq_c j) hf₀_c x]
    have h1 := hk_seq j β hβ x
    have h2 := hk_lim β hβ x
    have hRk : 1 + ‖x‖ ^ k ≤ 1 + R ^ k := by gcongr
    refine (abs_sub _ _).trans ?_
    dsimp only [M_p]
    linarith [mul_le_mul_of_nonneg_left hRk (show 0 ≤ C_k * (1 + τ ^ (3 * k)) by positivity)]

/-- **Weak-Convergence Stability of Subgaussian Schrödinger Potentials**: under weak convergence
and uniform `τ`-quadratic-subgaussianity, every partial derivative `D^α` of the normalized
unit-temperature Schrödinger potentials converges uniformly on every compact set `K ⊆ ℝ^d`. -/
theorem tendsto_isNormalizedSchroedingerPair_of_weak_subgaussian {d : ℕ} [NeZero d] {τ : ℝ}
    {μseq νseq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {P₀ Q₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ_weak : Tendsto μseq atTop (𝓝 P₀)) (hν_weak : Tendsto νseq atTop (𝓝 Q₀))
    (hP_sub : IsEuclideanSubgaussian τ (P₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (hQ_sub : IsEuclideanSubgaussian τ (Q₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (hμ_sub : ∀ j, IsEuclideanSubgaussian τ (μseq j : Measure (EuclideanSpace ℝ (Fin d))))
    (hν_sub : ∀ j, IsEuclideanSubgaussian τ (νseq j : Measure (EuclideanSpace ℝ (Fin d))))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : IsNormalizedSchroedingerPair 1 (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      (Q₀ : Measure (EuclideanSpace ℝ (Fin d))) f g)
    {u v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huv : ∀ j, IsNormalizedSchroedingerPair 1 (μseq j : Measure (EuclideanSpace ℝ (Fin d)))
      (νseq j : Measure (EuclideanSpace ℝ (Fin d))) (u j) (v j))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (α : Fin d → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ K,
      |Analysis.euclideanPartialDeriv α (u j) x - Analysis.euclideanPartialDeriv α f x| +
        |Analysis.euclideanPartialDeriv α (v j) x - Analysis.euclideanPartialDeriv α g x| < ε := by
  let E := EuclideanSpace ℝ (Fin d)
  have hτ := hP_sub.sigma_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  obtain ⟨C₀, C₁, hC₀_pos, hC₁_pos, hbd1⟩ :=
    IsNormalizedSchroedingerPair.polynomial_and_deriv_bounds_subgaussian (d := d) 1
  obtain ⟨hf_c, hg_c, hfg_0, -⟩ := hbd1 hP_sub hQ_sub hfg
  have huv_c : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (u j) ∧ ContDiff ℝ (⊤ : ℕ∞) (v j) := fun j ↦
    ⟨(hbd1 (hμ_sub j) (hν_sub j) (huv j)).1, (hbd1 (hμ_sub j) (hν_sub j) (huv j)).2.1⟩
  -- Step 1: prove locally uniform C⁰ convergence on every closed ball by Arzelà–Ascoli
  have hc0_ball : ∀ R : ℝ, 0 < R → ∀ δ > 0, ∀ᶠ j in atTop,
      ∀ x ∈ Metric.closedBall (0 : E) R, |u j x - f x| < δ ∧ |v j x - g x| < δ := by
    intro R hR δ hδ
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq := Filter.frequently_atTop.1 hnot
    choose bad hbad_ge hbad_fail using hfreq
    let φ₀ : ℕ → ℕ := Nat.rec (bad 0) fun _ ih ↦ bad (ih + 1)
    have hφ₀ : StrictMono φ₀ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (hbad_ge (φ₀ n + 1))
    have hφ₀_fail : ∀ n, ¬ ∀ x ∈ Metric.closedBall (0 : E) R,
        |u (φ₀ n) x - f x| < δ ∧ |v (φ₀ n) x - g x| < δ := by
      intro n; cases n <;> exact hbad_fail _
    let B_0 (N : ℕ) : ℝ := C₀ * (1 + τ ^ 4) * (1 + ((N + 1 : ℕ) : ℝ) ^ 2)
    let B_1 (N : ℕ) : ℝ := (d : ℝ) * (C₁ * (1 + τ ^ 3) * (1 + ((N + 1 : ℕ) : ℝ)))
    have hub_uv : ∀ (N j : ℕ), ∀ x ∈ Metric.closedBall (0 : E) ((N + 1 : ℕ) : ℝ),
        (|u j x| ≤ B_0 N ∧ ‖fderiv ℝ (u j) x‖ ≤ B_1 N) ∧
        (|v j x| ≤ B_0 N ∧ ‖fderiv ℝ (v j) x‖ ≤ B_1 N) := fun N j x hx ↦ by
      have hxN : ‖x‖ ≤ ((N + 1 : ℕ) : ℝ) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      obtain ⟨hu_s, hv_s, huv0, huv1⟩ := hbd1 (hμ_sub j) (hν_sub j) (huv j)
      have h0_u : |u j x| ≤ B_0 N := ((huv0 x).1).trans
        (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
      have h0_v : |v j x| ≤ B_0 N := ((huv0 x).2).trans
        (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
      have hf_u : ‖fderiv ℝ (u j) x‖ ≤ B_1 N := by
        rw [← norm_iteratedFDeriv_one]
        simpa [B_1] using Analysis.norm_iteratedFDeriv_le_mul_sup_euclideanPartialDeriv (k := 1)
          (by positivity) (hu_s.of_le (by simp)) (x := x) fun β hβ ↦ by
            have := (huv1 le_rfl β (by omega) (by omega) x).1
            simpa [mul_one, pow_one] using this.trans (mul_le_mul_of_nonneg_left
              (by linarith : 1 + ‖x‖ ^ 1 ≤ 1 + ((N + 1 : ℕ) : ℝ)) (by positivity))
      have hf_v : ‖fderiv ℝ (v j) x‖ ≤ B_1 N := by
        rw [← norm_iteratedFDeriv_one]
        simpa [B_1] using Analysis.norm_iteratedFDeriv_le_mul_sup_euclideanPartialDeriv (k := 1)
          (by positivity) (hv_s.of_le (by simp)) (x := x) fun β hβ ↦ by
            have := (huv1 le_rfl β (by omega) (by omega) x).2
            simpa [mul_one, pow_one] using this.trans (mul_le_mul_of_nonneg_left
              (by linarith : 1 + ‖x‖ ^ 1 ≤ 1 + ((N + 1 : ℕ) : ℝ)) (by positivity))
      exact ⟨⟨h0_u, hf_u⟩, ⟨h0_v, hf_v⟩⟩
    let P_diag (N : ℕ) (η : ℕ → ℕ) : Prop :=
      (∃ wu : Metric.closedBall (0 : E) ((N + 1 : ℕ) : ℝ) →ᵇ ℝ,
        ∀ ε' > 0, ∀ᶠ k in atTop, ∀ x : Metric.closedBall (0 : E) ((N + 1 : ℕ) : ℝ),
          |u (η k) x.val - wu x| < ε') ∧
      (∃ wv : Metric.closedBall (0 : E) ((N + 1 : ℕ) : ℝ) →ᵇ ℝ,
        ∀ ε' > 0, ∀ᶠ k in atTop, ∀ x : Metric.closedBall (0 : E) ((N + 1 : ℕ) : ℝ),
          |v (η k) x.val - wv x| < ε')
    obtain ⟨ψ, hψ, hP_all⟩ := exists_diagonal_subseq (P := P_diag)
      (fun N {_ ψ'} hψ' ⟨⟨wu, hwu⟩, ⟨wv, hwv⟩⟩ ↦
        ⟨⟨wu, fun ε' hε' ↦ hψ'.tendsto_atTop.eventually (hwu ε' hε')⟩,
         ⟨wv, fun ε' hε' ↦ hψ'.tendsto_atTop.eventually (hwv ε' hε')⟩⟩)
      (fun N {η₁ η₂} htail ⟨⟨wu, hwu⟩, ⟨wv, hwv⟩⟩ ↦
        ⟨⟨wu, fun ε' hε' ↦ by
          filter_upwards [hwu ε' hε', eventually_ge_atTop N] with k hk hkN x
          rw [← htail k hkN]; exact hk x⟩,
         ⟨wv, fun ε' hε' ↦ by
          filter_upwards [hwv ε' hε', eventually_ge_atTop N] with k hk hkN x
          rw [← htail k hkN]; exact hk x⟩⟩)
      (fun N η _ ↦ by
        obtain ⟨ψ₁, wu, hψ₁, hwu⟩ := arzela_ascoli_closedBall_subseq ((N + 1 : ℕ) : ℝ)
          (by dsimp only [B_1]; positivity)
          (fun j ↦ (huv_c j).1.of_le (by simp)) (fun j x hx ↦ (hub_uv N j x hx).1) η
        obtain ⟨ψ₂, wv, hψ₂, hwv⟩ := arzela_ascoli_closedBall_subseq ((N + 1 : ℕ) : ℝ)
          (by dsimp only [B_1]; positivity)
          (fun j ↦ (huv_c j).2.of_le (by simp)) (fun j x hx ↦ (hub_uv N j x hx).2)
          (η ∘ ψ₁)
        exact ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂,
          ⟨wu, fun ε' hε' ↦ hψ₂.tendsto_atTop.eventually (hwu ε' hε')⟩,
          ⟨wv, hwv⟩⟩)
      φ₀ hφ₀
    let η := φ₀ ∘ ψ
    have hη : StrictMono η := hφ₀.comp hψ
    choose wu hwu using fun N ↦ (hP_all N).1
    choose wv hwv using fun N ↦ (hP_all N).2
    obtain ⟨u_lim, hu_lim_c, hunif_u⟩ := continuous_and_unif_of_closedBall_limits wu hwu
    obtain ⟨v_lim, hv_lim_c, hunif_v⟩ := continuous_and_unif_of_closedBall_limits wv hwv
    -- Step 2: pass marginal equations and normalization to (u_lim, v_lim) and invoke uniqueness
    have hquad_exp : ∀ x : E, 1 + ‖x‖ ^ 2 ≤
        (1 + 4 * (d : ℝ) * τ ^ 2) * Real.exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2)) := fun x ↦ by
      have h1 := Real.add_one_le_exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2))
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 4 * (d : ℝ) * τ ^ 2 by positivity)
      have h3 : (1 + 4 * (d : ℝ) * τ ^ 2) * (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2) + 1) =
          1 + 4 * (d : ℝ) * τ ^ 2 + ‖x‖ ^ 2 + ‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2) := by
        field_simp [hd_pos.ne', hτ.ne']; ring
      have hnn : 0 ≤ ‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2) := by positivity
      have hdτ_nn : 0 ≤ 4 * (d : ℝ) * τ ^ 2 := by positivity
      linarith
    have hdom_u : ∀ k x, |u (η k) x| ≤
        (C₀ * (1 + τ ^ 4) * (1 + 4 * (d : ℝ) * τ ^ 2)) *
          Real.exp (‖x‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2)) := fun k x ↦
      ((hbd1 (hμ_sub (η k)) (hν_sub (η k)) (huv (η k))).2.2.1 x).1.trans
        ((mul_le_mul_of_nonneg_left (hquad_exp x) (by positivity)).trans_eq (by ring))
    have hdom_v : ∀ k y, |v (η k) y| ≤
        (C₀ * (1 + τ ^ 4) * (1 + 4 * (d : ℝ) * τ ^ 2)) *
          Real.exp (‖y‖ ^ 2 / (4 * (d : ℝ) * τ ^ 2)) := fun k y ↦
      ((hbd1 (hμ_sub (η k)) (hν_sub (η k)) (huv (η k))).2.2.1 y).2.trans
        ((mul_le_mul_of_nonneg_left (hquad_exp y) (by positivity)).trans_eq (by ring))
    have hu_lim_int : Integrable u_lim (P₀ : Measure E) :=
      ((hP_sub.integrable_exp_add_quarter_norm_sq 0).const_mul
          (C₀ * (1 + τ ^ 4) * (1 + 4 * (d : ℝ) * τ ^ 2))).mono'
        hu_lim_c.aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, zero_mul, zero_add]
          exact le_of_tendsto_closedBall hunif_u hdom_u x)
    have hv_lim_int : Integrable v_lim (Q₀ : Measure E) :=
      ((hQ_sub.integrable_exp_add_quarter_norm_sq 0).const_mul
          (C₀ * (1 + τ ^ 4) * (1 + 4 * (d : ℝ) * τ ^ 2))).mono'
        hv_lim_c.aestronglyMeasurable (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, zero_mul, zero_add]
          exact le_of_tendsto_closedBall hunif_v hdom_v y)
    have hrow_lim : ∀ x : E,
        Integrable (fun y ↦ Real.exp ((u_lim x + v_lim y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0)))
          (Q₀ : Measure E) ∧
        ∫ y, Real.exp ((u_lim x + v_lim y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0)) ∂(Q₀ : Measure E) =
          1 := fun x ↦
      marginal_limit_of_weak_subgaussian (hν_weak.comp hη.tendsto_atTop)
        (fun k ↦ hν_sub (η k)) hQ_sub x
        (Metric.tendsto_atTop.2 fun γ hγ ↦
          let ⟨K₀, hK₀⟩ := eventually_atTop.1 (hunif_u (‖x‖ + 1) (by positivity) γ hγ)
          ⟨K₀, fun k hk ↦ hK₀ k hk x (by simp [Metric.mem_closedBall, dist_zero_right])⟩)
        (fun k ↦ (huv_c (η k)).2.continuous) hv_lim_c hunif_v
        (fun N k y hy ↦ (hub_uv N (η k) y hy).2.1)
        (fun k ↦ ((huv (η k)).shifted_le_subgaussian (hμ_sub (η k)) (hν_sub (η k)) x).1)
        (fun k y ↦ ((huv (η k)).shifted_le_subgaussian (hμ_sub (η k)) (hν_sub (η k)) y).2)
        fun k ↦ by
          obtain ⟨⟨_, _, _, _, hrow, _⟩, _, _⟩ := huv (η k)
          simpa [η] using (hrow x).2
    have hcol_lim : ∀ y : E,
        Integrable (fun x ↦ Real.exp ((u_lim x + v_lim y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0)))
          (P₀ : Measure E) ∧
        ∫ x, Real.exp ((u_lim x + v_lim y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0)) ∂(P₀ : Measure E) =
          1 := fun y ↦ by
      have hcol := marginal_limit_of_weak_subgaussian (hμ_weak.comp hη.tendsto_atTop)
        (fun k ↦ hμ_sub (η k)) hP_sub y
        (Metric.tendsto_atTop.2 fun γ hγ ↦
          let ⟨K₀, hK₀⟩ := eventually_atTop.1 (hunif_v (‖y‖ + 1) (by positivity) γ hγ)
          ⟨K₀, fun k hk ↦ hK₀ k hk y (by simp [Metric.mem_closedBall, dist_zero_right])⟩)
        (fun k ↦ (huv_c (η k)).1.continuous) hu_lim_c hunif_u
        (fun N k x hx ↦ (hub_uv N (η k) x hx).1.1)
        (fun k ↦ ((huv (η k)).shifted_le_subgaussian (hμ_sub (η k)) (hν_sub (η k)) y).2)
        (fun k x ↦ ((huv (η k)).shifted_le_subgaussian (hμ_sub (η k)) (hν_sub (η k)) x).1)
        fun k ↦ by
          obtain ⟨⟨_, _, _, _, _, hcol⟩, _, _⟩ := huv (η k)
          simpa [η, add_comm, norm_sub_rev] using (hcol y).2
      simpa [add_comm, norm_sub_rev] using hcol
    have hpair_lim : IsSchroedingerPotentialPair 1 (P₀ : Measure E) (Q₀ : Measure E) u_lim v_lim :=
      ⟨hu_lim_c.measurable, hv_lim_c.measurable, hu_lim_int, hv_lim_int, hrow_lim, hcol_lim⟩
    have htend_u_int := tendsto_integral_of_uniform_compact_and_subgaussian
      (hμ_weak.comp hη.tendsto_atTop) (fun k ↦ hμ_sub (η k)) hP_sub
      (fun k ↦ (huv_c (η k)).1.continuous) hu_lim_c hunif_u (by positivity) hdom_u
    have htend_v_int := tendsto_integral_of_uniform_compact_and_subgaussian
      (hν_weak.comp hη.tendsto_atTop) (fun k ↦ hν_sub (η k)) hQ_sub
      (fun k ↦ (huv_c (η k)).2.continuous) hv_lim_c hunif_v (by positivity) hdom_v
    have hint_eq_uv : ∫ x, u_lim x ∂(P₀ : Measure E) = ∫ y, v_lim y ∂(Q₀ : Measure E) :=
      tendsto_nhds_unique htend_u_int (htend_v_int.congr fun k ↦ by
        obtain ⟨_, hu_eq, hv_eq⟩ := huv (η k)
        exact hv_eq.trans hu_eq.symm)
    have hsum_lim := (hpair_lim.entropicTransportCost_toReal_eq one_ne_zero).2
    have hnorm_lim : IsNormalizedSchroedingerPair 1 (P₀ : Measure E) (Q₀ : Measure E)
        u_lim v_lim :=
      ⟨hpair_lim, by linarith, by linarith⟩
    obtain ⟨rfl, rfl⟩ := eq_of_isNormalizedSchroedingerPair one_ne_zero hnorm_lim hfg
    obtain ⟨k, hku, hkv⟩ := ((hunif_u R hR δ hδ).and (hunif_v R hR δ hδ)).exists
    exact hφ₀_fail (ψ k) fun x hx ↦ ⟨hku x hx, hkv x hx⟩
  -- Step 3: upgrade locally uniform C⁰ convergence to all partial derivatives via interpolation
  have hbd_diff_u : ∀ (k : ℕ) (R : ℝ), 0 < R → ∃ M ≥ 0, ∀ j,
      ∀ x ∈ Metric.closedBall (0 : E) R, ‖iteratedFDeriv ℝ k (fun z ↦ u j z - f z) x‖ ≤ M :=
    iteratedFDeriv_sub_bound_closedBall hτ.le (fun j ↦ (huv_c j).1) hf_c hC₀_pos.le
      (fun j x ↦ ((hbd1 (hμ_sub j) (hν_sub j) (huv j)).2.2.1 x).1)
      (fun x ↦ (hfg_0 x).1)
      fun k hk_pos ↦ by
        obtain ⟨_, C_k, _, hCk_pos, hbdk⟩ :=
          IsNormalizedSchroedingerPair.polynomial_and_deriv_bounds_subgaussian (d := d) k
        exact ⟨C_k, hCk_pos.le,
          fun j β hβ x ↦ ((hbdk (hμ_sub j) (hν_sub j) (huv j)).2.2.2 hk_pos β
            (by omega) (by omega) x).1,
          fun β hβ x ↦ ((hbdk hP_sub hQ_sub hfg).2.2.2 hk_pos β (by omega) (by omega) x).1⟩
  have hbd_diff_v : ∀ (k : ℕ) (R : ℝ), 0 < R → ∃ M ≥ 0, ∀ j,
      ∀ x ∈ Metric.closedBall (0 : E) R, ‖iteratedFDeriv ℝ k (fun z ↦ v j z - g z) x‖ ≤ M :=
    iteratedFDeriv_sub_bound_closedBall hτ.le (fun j ↦ (huv_c j).2) hg_c hC₀_pos.le
      (fun j x ↦ ((hbd1 (hμ_sub j) (hν_sub j) (huv j)).2.2.1 x).2)
      (fun x ↦ (hfg_0 x).2)
      fun k hk_pos ↦ by
        obtain ⟨_, C_k, _, hCk_pos, hbdk⟩ :=
          IsNormalizedSchroedingerPair.polynomial_and_deriv_bounds_subgaussian (d := d) k
        exact ⟨C_k, hCk_pos.le,
          fun j β hβ x ↦ ((hbdk (hμ_sub j) (hν_sub j) (huv j)).2.2.2 hk_pos β
            (by omega) (by omega) x).2,
          fun β hβ x ↦ ((hbdk hP_sub hQ_sub hfg).2.2.2 hk_pos β (by omega) (by omega) x).2⟩
  obtain ⟨R_K, hK_sub⟩ := Metric.isBounded_iff_subset_closedBall (0 : E) |>.1 hK.isBounded
  let R₁ := max 1 R_K
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu_α := tendsto_evalBasis_of_zero (fun j ↦ (huv_c j).1.sub hf_c)
    (fun R hR δ hδ ↦ (hc0_ball R hR δ hδ).mono fun _ hj x hx ↦ (hj x hx).1) hbd_diff_u
    (∑ i, α i) (Analysis.multiIndexTuple α) R₁ hR₁_pos (ε / 2) (half_pos hε)
  have hv_α := tendsto_evalBasis_of_zero (fun j ↦ (huv_c j).2.sub hg_c)
    (fun R hR δ hδ ↦ (hc0_ball R hR δ hδ).mono fun _ hj x hx ↦ (hj x hx).2) hbd_diff_v
    (∑ i, α i) (Analysis.multiIndexTuple α) R₁ hR₁_pos (ε / 2) (half_pos hε)
  filter_upwards [hu_α, hv_α] with j hju hjv x hxK
  have hxB : x ∈ Metric.closedBall (0 : E) R₁ :=
    Metric.closedBall_subset_closedBall (le_max_right 1 R_K) (hK_sub hxK)
  have h1 := hju x hxB
  have h2 := hjv x hxB
  change |Analysis.euclideanPartialDeriv α (fun z ↦ u j z - f z) x| < ε / 2 at h1
  change |Analysis.euclideanPartialDeriv α (fun z ↦ v j z - g z) x| < ε / 2 at h2
  rw [euclidPartialDeriv_sub α (huv_c j).1 hf_c x] at h1
  rw [euclidPartialDeriv_sub α (huv_c j).2 hg_c x] at h2
  linarith

/-- **Locally Uniform Convergence of Empirical Subgaussian Schrödinger Potentials**: for
`σ`-quadratic-subgaussian marginals `P, Q` on `ℝ^d` (`d ≥ 1`) and i.i.d. sequences `X` (`~ P`) and
`Y` (`~ Q`), almost surely every partial derivative of the one-sample and two-sample empirical
normalized Schrödinger potentials converges uniformly on every compact set `K ⊆ ℝ^d`. -/
theorem tendsto_empirical_isNormalizedSchroedingerPair_compact {d : ℕ} [NeZero d]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hfg : IsNormalizedSchroedingerPair 1 P Q f g)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) Q μ) :
    ∀ᵐ ω ∂μ,
      let P_emp : ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
        fun n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (EuclideanSpace ℝ (Fin d)))
      let Q_emp : ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
        fun m ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
          Measure (EuclideanSpace ℝ (Fin d)))
      (∀ n, ∃ fn gn, IsNormalizedSchroedingerPair 1 (P_emp n) Q fn gn) ∧
      (∀ n m, ∃ fnm gnm, IsNormalizedSchroedingerPair 1 (P_emp n) (Q_emp m) fnm gnm) ∧
      ∀ (f₁ g₁ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ n, IsNormalizedSchroedingerPair 1 (P_emp n) Q (f₁ n) (g₁ n)) →
      ∀ (f₂ g₂ : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ n m, IsNormalizedSchroedingerPair 1 (P_emp n) (Q_emp m) (f₂ n m) (g₂ n m)) →
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∀ α : Fin d → ℕ, ∀ ε : ℝ, 0 < ε →
        (∀ᶠ n in atTop, ∀ x ∈ K,
          |Analysis.euclideanPartialDeriv α (f₁ n) x - Analysis.euclideanPartialDeriv α f x| +
            |Analysis.euclideanPartialDeriv α (g₁ n) x -
              Analysis.euclideanPartialDeriv α g x| < ε) ∧
        (∃ N : ℕ, ∀ n m : ℕ, N ≤ min n m → ∀ x ∈ K,
          |Analysis.euclideanPartialDeriv α (f₂ n m) x - Analysis.euclideanPartialDeriv α f x| +
            |Analysis.euclideanPartialDeriv α (g₂ n m) x -
              Analysis.euclideanPartialDeriv α g x| < ε) := by
  let E := EuclideanSpace ℝ (Fin d)
  -- Step 1: intersect the a.s. empirical subgaussian proxy and Varadarajan weak-convergence events
  obtain ⟨σX, _, _, hσX_ae, -⟩ :=
    exists_empiricalEuclideanSubgaussian_proxy hP hX_meas hX_indep hX_law
  obtain ⟨σY, _, _, hσY_ae, -⟩ :=
    exists_empiricalEuclideanSubgaussian_proxy hQ hY_meas hY_indep hY_law
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦ (hX_law i).identDistrib (hX_law 0)
  have hY_ident : ∀ j, IdentDistrib (Y j) (Y 0) μ μ := fun j ↦ (hY_law j).identDistrib (hY_law 0)
  have hX_weak := (TauCeti.Probability.ConditionallyIIDWith.of_iIndepFun_identDistrib
    hX_indep hX_ident).tendsto_empiricalMeasure_ae
  have hY_weak := (TauCeti.Probability.ConditionallyIIDWith.of_iIndepFun_identDistrib
    hY_indep hY_ident).tendsto_empiricalMeasure_ae
  have hP_pm : (⟨μ.map (X 0), (hX_law 0).map_eq ▸ inferInstance⟩ : ProbabilityMeasure E) =
      ⟨P, inferInstance⟩ := Subtype.ext (hX_law 0).map_eq
  have hQ_pm : (⟨μ.map (Y 0), (hY_law 0).map_eq ▸ inferInstance⟩ : ProbabilityMeasure E) =
      ⟨Q, inferInstance⟩ := Subtype.ext (hY_law 0).map_eq
  filter_upwards [hσX_ae, hσY_ae, hX_weak, hY_weak] with ω ⟨hP_X, hPn_X⟩ ⟨hQ_Y, hQm_Y⟩ hXw hYw
  rw [hP_pm] at hXw
  rw [hQ_pm] at hYw
  -- Step 2: deduce existence and compact C^α convergence from weak stability under common proxy τ
  let τ := max (σX ω) (σY ω)
  have hP_τ : IsEuclideanSubgaussian τ P := hP_X.mono (le_max_left _ _)
  have hQ_τ : IsEuclideanSubgaussian τ Q := hQ_Y.mono (le_max_right _ _)
  have hPn_τ : ∀ n, IsEuclideanSubgaussian τ
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) :=
    fun n ↦ (hPn_X n).mono (le_max_left _ _)
  have hQm_τ : ∀ m, IsEuclideanSubgaussian τ
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) :=
    fun m ↦ (hQm_Y m).mono (le_max_right _ _)
  refine ⟨fun n ↦ ?_, fun n m ↦ ?_, fun f₁ g₁ hf₁ f₂ g₂ hf₂ K hK α ε hε ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨fn, gn, -, -, hnorm⟩ :=
      exists_isNormalizedSchroedingerPair_subgaussian one_ne_zero (hPn_τ n) hQ_τ
    exact ⟨fn, gn, hnorm⟩
  · obtain ⟨fnm, gnm, -, -, hnorm⟩ :=
      exists_isNormalizedSchroedingerPair_subgaussian one_ne_zero (hPn_τ n) (hQm_τ m)
    exact ⟨fnm, gnm, hnorm⟩
  · exact tendsto_isNormalizedSchroedingerPair_of_weak_subgaussian
      (P₀ := ⟨P, inferInstance⟩) (Q₀ := ⟨Q, inferInstance⟩)
      (νseq := fun _ ↦ ⟨Q, inferInstance⟩)
      hXw tendsto_const_nhds hP_τ hQ_τ hPn_τ (fun _ ↦ hQ_τ) hfg hf₁ hK α hε
  · by_contra hnot
    push Not at hnot
    choose n_seq m_seq hmin_ge hfail using hnot
    have hn_top : Tendsto n_seq atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hmin_ge k).trans (min_le_left _ _)) tendsto_id
    have hm_top : Tendsto m_seq atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hmin_ge k).trans (min_le_right _ _)) tendsto_id
    have hev := tendsto_isNormalizedSchroedingerPair_of_weak_subgaussian
      (P₀ := ⟨P, inferInstance⟩) (Q₀ := ⟨Q, inferInstance⟩)
      (hXw.comp hn_top) (hYw.comp hm_top) hP_τ hQ_τ
      (fun k ↦ hPn_τ (n_seq k)) (fun k ↦ hQm_τ (m_seq k)) hfg
      (fun k ↦ hf₂ (n_seq k) (m_seq k)) hK α hε
    obtain ⟨k, hk⟩ := hev.exists
    obtain ⟨x, hxK, hge⟩ := hfail k
    linarith [hk x hxK]

end MeasureTheory
