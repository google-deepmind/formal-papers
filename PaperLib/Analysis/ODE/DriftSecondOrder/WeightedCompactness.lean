/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DriftSecondOrder.Kernel

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exponential Weights and Whole-Line Arzelà–Ascoli Compactness in `ℝ →ᵇ ℝ`

This module develops under standard Lean axioms the symmetric exponential weight `expWeight`
and Arzelà–Ascoli compactness criteria on `ℝ →ᵇ ℝ` (`BoundedContinuousFunction ℝ ℝ`) for
equicontinuous families with uniform decay at `±∞`, together with compactness of the drift
resolvent `ODE.driftResolventBCF` on exponentially decaying bounded subsets.

## Main declarations

* **Exponential weight**: `ODE.expWeight`, positivity, boundedness, triangle-inequality bounds
  (`ODE.expWeight_le_mul_exp_abs_sub`, `ODE.mul_expWeight_le_expWeight_sub`),
  `cocompact ℝ` vanishing (`ODE.tendsto_expWeight_cocompact`), and integrability/integral
  (`ODE.integrable_expWeight`, `ODE.integral_expWeight`).
* **Whole-line compactness in `ℝ →ᵇ ℝ`**:
  `ODE.isCompact_closure_of_uniform_tendsto_zero_of_equicontinuous`,
  `ODE.isCompact_closure_of_equicontinuous_of_le_tendsto_zero`,
  `ODE.isCompact_closure_of_expDecay_of_equicontinuous`,
  `ODE.isCompact_closure_of_expDecay_of_lipschitz`.
* **Resolvent compactness**: `ODE.equicontinuous_driftResolventBCF_image`,
  `ODE.isCompact_closure_driftResolventBCF_image`.

## References

* Léna Kläy, Léo Girardin, Vincent Calvez, Florence Débarre, *Pulled, pushed or failed: the
  demographic impact of a gene drive can change the nature of its spatial spread*,
  arXiv:2210.13935 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal

namespace ODE

/-! ### 1. Exponential Weight `expWeight` -/

section ExpWeight

/-- Symmetric exponential weight `w_μ(x) = exp (-μ * |x|)` on `ℝ`. -/
def expWeight (μ x : ℝ) : ℝ := Real.exp (-μ * |x|)

theorem expWeight_def (μ : ℝ) : expWeight μ = fun x ↦ Real.exp (-μ * |x|) := rfl

@[simp, grind =]
theorem expWeight_apply (μ x : ℝ) : expWeight μ x = Real.exp (-μ * |x|) := rfl

/-- Strict positivity of `ODE.expWeight`. -/
theorem expWeight_pos (μ x : ℝ) : 0 < expWeight μ x := Real.exp_pos _

/-- Nonnegativity of `ODE.expWeight`. -/
theorem expWeight_nonneg (μ x : ℝ) : 0 ≤ expWeight μ x := (expWeight_pos μ x).le

theorem expWeight_zero (μ : ℝ) : expWeight μ 0 = 1 := by simp

theorem expWeight_neg (μ x : ℝ) : expWeight μ (-x) = expWeight μ x := by
  simp [expWeight_apply, abs_neg]

/-- Continuity of `ODE.expWeight μ` on `ℝ`. -/
theorem continuous_expWeight (μ : ℝ) : Continuous (expWeight μ) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_abs)

/-- Upper bound `expWeight μ x ≤ 1` when `0 ≤ μ`. -/
theorem expWeight_le_one {μ : ℝ} (hμ : 0 ≤ μ) (x : ℝ) : expWeight μ x ≤ 1 := by
  rw [expWeight_apply, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (abs_nonneg x)

/-- Triangle comparison `expWeight μ x ≤ expWeight μ y * exp (μ * |x - y|)` when `0 ≤ μ`. -/
theorem expWeight_le_mul_exp_abs_sub {μ : ℝ} (hμ : 0 ≤ μ) (x y : ℝ) :
    expWeight μ x ≤ expWeight μ y * Real.exp (μ * |x - y|) := by
  have htri : |y| ≤ |x| + |x - y| := by
    calc
      |y| = |x - (x - y)| := by ring_nf
      _ ≤ |x| + |x - y| := abs_sub _ _
  rw [expWeight_apply, expWeight_apply, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

/-- Symmetric multiplicative lower bound
`expWeight μ x * expWeight μ y ≤ expWeight μ (x - y)` when `0 ≤ μ`. -/
theorem mul_expWeight_le_expWeight_sub {μ : ℝ} (hμ : 0 ≤ μ) (x y : ℝ) :
    expWeight μ x * expWeight μ y ≤ expWeight μ (x - y) := by
  have htri : |x - y| ≤ |x| + |y| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  rw [expWeight_apply, expWeight_apply, expWeight_apply, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

/-- Vanishing at `±∞`: `expWeight μ x → 0` along `cocompact ℝ` when `0 < μ`. -/
theorem tendsto_expWeight_cocompact {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (expWeight μ) (cocompact ℝ) (𝓝 0) := by
  have hnorm : Tendsto (fun x : ℝ ↦ |x|) (cocompact ℝ) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun x ↦ Real.norm_eq_abs x
  have hcomp : (fun x : ℝ ↦ expWeight μ x) = Real.exp ∘ Neg.neg ∘ (fun x : ℝ ↦ μ * |x|) := by
    ext x
    simp [expWeight_apply, neg_mul]
  rw [show expWeight μ = Real.exp ∘ Neg.neg ∘ (fun x : ℝ ↦ μ * |x|) from hcomp]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hnorm.const_mul_atTop hμ))

/-- Integrability of `ODE.expWeight μ` on `ℝ` when `0 < μ`. -/
theorem integrable_expWeight {μ : ℝ} (hμ : 0 < μ) : Integrable (expWeight μ) := by
  simpa only [expWeight_def, neg_mul] using TauCeti.integrable_exp_neg_mul_abs hμ

/-- Whole-line integral `∫ x, expWeight μ x = 2 / μ` when `0 < μ`. -/
theorem integral_expWeight {μ : ℝ} (hμ : 0 < μ) : ∫ x : ℝ, expWeight μ x = 2 / μ := by
  simpa only [expWeight_def, neg_mul] using TauCeti.integral_exp_neg_mul_abs hμ

end ExpWeight

/-! ### 2. Whole-Line Arzelà–Ascoli Compactness in `ℝ →ᵇ ℝ` -/

section Compactness

private lemma exists_bound_on_Icc_of_equicontinuousOn {S : Set (ℝ →ᵇ ℝ)}
    {R δ : ℝ} (hR : 0 < R) (hright : ∀ f ∈ S, |f R| ≤ δ)
    (hequi : EquicontinuousOn (fun (f : S) (x : ℝ) ↦ f.val x) (Icc (-R) R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ S, ∀ x ∈ Icc (-R) R, |f x| ≤ M := by
  let K := Icc (-R) R
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have : PreconnectedSpace K := Subtype.preconnectedSpace isPreconnected_Icc
  have heqK : Equicontinuous (fun (f : S) (x : K) ↦ f.val x) :=
    (equicontinuous_restrict_iff (fun (f : S) (x : ℝ) ↦ f.val x)).mpr hequi
  have hstep : ∀ x : K, ∃ r > 0, ∀ y : K, dist y x < r →
      ∀ f : S, |f.val x - f.val y| < 1 := fun x ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.equicontinuousAt_iff.mp (heqK x) 1 zero_lt_one
    exact ⟨r, hr, fun y hy f ↦ by simpa [Real.dist_eq] using hball y hy f⟩
  let U : Set K := {x : K | ∃ B : ℝ, ∀ f ∈ S, |f x| ≤ B}
  have hRU : (⟨R, ⟨by linarith, le_rfl⟩⟩ : K) ∈ U := ⟨δ, hright⟩
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨B, hB⟩
    obtain ⟨r, hr, hball⟩ := hstep x
    refine ⟨r, hr, fun y hy ↦ ⟨B + 1, fun f hf ↦ ?_⟩⟩
    have hdiff := hball y (Metric.mem_ball.mp hy) ⟨f, hf⟩
    have hfx := hB f hf
    linarith [(abs_sub_abs_le_abs_sub (f y) (f x)).trans_eq (abs_sub_comm _ _)]
  have hU_closed : IsClosed U := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    rintro x hx
    obtain ⟨r, hr, hball⟩ := hstep x
    refine ⟨r, hr, fun y hy hyU ↦ hx ?_⟩
    obtain ⟨B, hB⟩ := hyU
    refine ⟨B + 1, fun f hf ↦ ?_⟩
    have hdiff := hball y (Metric.mem_ball.mp hy) ⟨f, hf⟩
    have hfy := hB f hf
    linarith [abs_sub_abs_le_abs_sub (f x) (f y)]
  have hU_univ : U = univ :=
    (isClopen_iff.mp ⟨hU_closed, hU_open⟩).resolve_left (Set.Nonempty.ne_empty ⟨_, hRU⟩)
  have hloc : ∀ x : K, ∃ r > 0, ∃ B : ℝ, ∀ y ∈ Metric.ball x r, ∀ f ∈ S, |f y| ≤ B := fun x ↦ by
    have hxU : x ∈ U := hU_univ ▸ trivial
    obtain ⟨B, hB⟩ := hxU
    obtain ⟨r, hr, hball⟩ := hstep x
    refine ⟨r, hr, B + 1, fun y hy f hf ↦ ?_⟩
    have hdiff := hball y (Metric.mem_ball.mp hy) ⟨f, hf⟩
    have hfx := hB f hf
    linarith [(abs_sub_abs_le_abs_sub (f y) (f x)).trans_eq (abs_sub_comm _ _)]
  choose rad hrad_pos bound hbound using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x : K ↦ Metric.ball x (rad x))
    (fun x _ ↦ Metric.ball_mem_nhds x (hrad_pos x))
  have ht_ne : t.Nonempty := by
    by_contra hte
    rw [Finset.not_nonempty_iff_eq_empty] at hte
    have hmem : (⟨R, ⟨by linarith, le_rfl⟩⟩ : K) ∈ univ := trivial
    have hcov := ht hmem
    simp [hte] at hcov
  let M : ℝ := max 0 (t.sup' ht_ne bound)
  refine ⟨M, le_max_left _ _, fun f hf x hx ↦ ?_⟩
  have hcov : (⟨x, hx⟩ : K) ∈ ⋃ y ∈ t, Metric.ball y (rad y) := ht (Set.mem_univ _)
  obtain ⟨y, hyt, hyball⟩ := Set.mem_iUnion₂.mp hcov
  exact (hbound y ⟨x, hx⟩ hyball f hf).trans
    ((Finset.le_sup' bound hyt).trans (le_max_right _ _))

/-- **Whole-Line Arzelà–Ascoli Compactness in `ℝ →ᵇ ℝ`**: if `S : Set (ℝ →ᵇ ℝ)` vanishes
uniformly at `±∞` and is equicontinuous on every compact interval `[-R, R]`, then `closure S` is
compact in `ℝ →ᵇ ℝ`. -/
theorem isCompact_closure_of_uniform_tendsto_zero_of_equicontinuous (S : Set (ℝ →ᵇ ℝ))
    (htail : ∀ ε > 0, ∃ R > 0, ∀ f ∈ S, ∀ x : ℝ, R ≤ |x| → |f x| ≤ ε)
    (hequi : ∀ R > 0, EquicontinuousOn (fun (f : S) (x : ℝ) ↦ f.val x) (Icc (-R) R)) :
    IsCompact (closure S) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨totallyBounded_closure.mpr ?_,
    isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨R, hR, hRtail⟩ := htail δ hδ
  obtain ⟨M, _, hM⟩ := exists_bound_on_Icc_of_equicontinuousOn hR
    (fun f hf ↦ hRtail f hf R (by simp [abs_of_pos hR])) (hequi R hR)
  let K := Icc (-R) R
  have hK : IsCompact K := isCompact_Icc
  let res : (ℝ →ᵇ ℝ) → (K →ᵇ ℝ) := fun f ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x : K ↦ f x.val, f.continuous.comp continuous_subtypeVal⟩
  let A : Set (K →ᵇ ℝ) := res '' S
  have hA_in : ∀ (g : K →ᵇ ℝ) (x : K), g ∈ A → g x ∈ Icc (-M) M := by
    rintro g x ⟨f, hf, rfl⟩
    exact abs_le.mp (hM f hf x.val x.property)
  have hA_eq : Equicontinuous ((↑) : A → K → ℝ) := by
    have heqK : Equicontinuous (fun (f : S) (x : K) ↦ f.val x) :=
      (equicontinuous_restrict_iff (fun (f : S) (x : ℝ) ↦ f.val x)).mpr (hequi R hR)
    intro x U hU
    filter_upwards [heqK x U hU] with y hy ⟨g, hgA⟩
    obtain ⟨f, hf, hfg⟩ := hgA
    have hyf : (res f x, res f y) ∈ U := hy ⟨f, hf⟩
    simpa only [← hfg] using hyf
  have hA_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A hA_in hA_eq
  have hA_tb : TotallyBounded A := hA_comp.totallyBounded.subset subset_closure
  obtain ⟨T₁, hT₁_sub, hT₁_fin, hT₁_cov⟩ := Metric.finite_approx_of_totallyBounded hA_tb δ hδ
  have hchoose : ∀ g : T₁, ∃ f ∈ S, res f = g.val := fun g ↦ hT₁_sub g.property
  choose lift hlift_mem hlift_eq using hchoose
  let T : Set (ℝ →ᵇ ℝ) := Set.range lift
  refine ⟨T, @Set.finite_range _ _ lift hT₁_fin.to_subtype, ?_⟩
  · intro f hf
    have hfA : res f ∈ A := ⟨f, hf, rfl⟩
    obtain ⟨g, hgT₁, hfg⟩ := Set.mem_iUnion₂.mp (hT₁_cov hfA)
    let f₀ : ℝ →ᵇ ℝ := lift ⟨g, hgT₁⟩
    refine Set.mem_iUnion₂.mpr ⟨f₀, ⟨⟨g, hgT₁⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball]
    have hdist_le : dist f f₀ ≤ 2 * δ := by
      refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x ↦ ?_
      rw [Real.dist_eq]
      by_cases hx : x ∈ K
      · have hpt : |f x - f₀ x| ≤ dist (res f) g := by
          have h1 : res f ⟨x, hx⟩ = f x := rfl
          have h2 : res f₀ ⟨x, hx⟩ = f₀ x := rfl
          rw [← h1, ← h2, hlift_eq ⟨g, hgT₁⟩, ← Real.dist_eq]
          exact BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : K)
        exact hpt.trans (by linarith [Metric.mem_ball.mp hfg])
      · have hx_abs : R ≤ |x| := by
          by_contra hlt
          push Not at hlt
          exact hx ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
        have hf1 : |f x| ≤ δ := hRtail f hf x hx_abs
        have hf0 : |f₀ x| ≤ δ := hRtail f₀ (hlift_mem ⟨g, hgT₁⟩) x hx_abs
        exact (abs_sub _ _).trans (by linarith)
    have h2δε : 2 * δ < ε := by dsimp only [δ]; linarith
    exact hdist_le.trans_lt h2δε

/-- **Arzelà–Ascoli Compactness under a Vanishing Envelope**: if `S : Set (ℝ →ᵇ ℝ)` is dominated
pointwise by `g : ℝ → ℝ` with `g x → 0` along `cocompact ℝ` and is equicontinuous on compact
intervals `[-R, R]`, then `closure S` is compact in `ℝ →ᵇ ℝ`. -/
theorem isCompact_closure_of_equicontinuous_of_le_tendsto_zero (S : Set (ℝ →ᵇ ℝ))
    {g : ℝ → ℝ} (hg : Tendsto g (cocompact ℝ) (𝓝 0))
    (hdom : ∀ f ∈ S, ∀ x : ℝ, |f x| ≤ g x)
    (hequi : ∀ R > 0, EquicontinuousOn (fun (f : S) (x : ℝ) ↦ f.val x) (Icc (-R) R)) :
    IsCompact (closure S) := by
  refine isCompact_closure_of_uniform_tendsto_zero_of_equicontinuous S ?_ hequi
  intro ε hε
  have hev : ∀ᶠ x : ℝ in cocompact ℝ, g x ≤ ε := hg.eventually (Iic_mem_nhds hε)
  change {x : ℝ | g x ≤ ε} ∈ cocompact ℝ at hev
  rw [Filter.mem_cocompact] at hev
  obtain ⟨K, hK, hKg⟩ := hev
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max r 0 + 1, by positivity, fun f hf x hx ↦ ?_⟩
  have hx_not : x ∉ K := by
    intro hxK
    have hxb := hr hxK
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxb
    linarith [le_max_left r 0]
  exact (hdom f hf x).trans (hKg hx_not)

/-- **Exponential-Decay Arzelà–Ascoli Compactness**: if `|f x| ≤ M * expWeight μ x` (`μ > 0`) for
all `f ∈ S` and `S` is equicontinuous on compact intervals `[-R, R]`, then `closure S` is compact
in `ℝ →ᵇ ℝ`. -/
theorem isCompact_closure_of_expDecay_of_equicontinuous (S : Set (ℝ →ᵇ ℝ)) {M μ : ℝ}
    (hμ : 0 < μ) (hdom : ∀ f ∈ S, ∀ x : ℝ, |f x| ≤ M * expWeight μ x)
    (hequi : ∀ R > 0, EquicontinuousOn (fun (f : S) (x : ℝ) ↦ f.val x) (Icc (-R) R)) :
    IsCompact (closure S) :=
  isCompact_closure_of_equicontinuous_of_le_tendsto_zero S
    (by simpa using (tendsto_expWeight_cocompact hμ).const_mul M) hdom hequi

/-- **Exponential-Decay + Uniform-Lipschitz Compactness**: if `|f x| ≤ M * expWeight μ x` (`μ > 0`)
and every `f ∈ S` is `L`-Lipschitz, then `closure S` is compact in `ℝ →ᵇ ℝ`. -/
theorem isCompact_closure_of_expDecay_of_lipschitz (S : Set (ℝ →ᵇ ℝ)) {M μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hdom : ∀ f ∈ S, ∀ x : ℝ, |f x| ≤ M * expWeight μ x)
    (hlip : ∀ f ∈ S, LipschitzWith L f) :
    IsCompact (closure S) := by
  refine isCompact_closure_of_expDecay_of_equicontinuous S hμ hdom fun R _ ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ (L : ℝ) * t) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_const_nhds (x := (L : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
  refine (Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ (L : ℝ) * t)
    hlim (fun (f : S) (x : ℝ) ↦ f.val x) fun x y f ↦ ?_).equicontinuousOn _
  exact (hlip f.val f.property).dist_le_mul x y

/-! ### 3. Compactness of `driftResolventBCF` on Exponentially Decaying Sets -/

/-- The image of any norm-bounded set `B ⊆ (ℝ →ᵇ ℝ)` under `ODE.driftResolventBCF v α hα` is
equicontinuous on `ℝ`. -/
theorem equicontinuous_driftResolventBCF_image {v α : ℝ} (hα : 0 < α) {B : Set (ℝ →ᵇ ℝ)}
    {M : ℝ} (hB : ∀ h ∈ B, ‖h‖ ≤ M) :
    Equicontinuous (fun (u : driftResolventBCF v α hα '' B) (x : ℝ) ↦ u.val x) := by
  have hM : 0 ≤ max M 0 := le_max_right M 0
  have hlim : Tendsto (fun t : ℝ ↦ ((2 / driftGap v α) * max M 0) * t) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_const_nhds (x := (2 / driftGap v α) * max M 0)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
  refine Metric.equicontinuous_of_continuity_modulus
    (fun t : ℝ ↦ ((2 / driftGap v α) * max M 0) * t)
    hlim (fun (u : driftResolventBCF v α hα '' B) (x : ℝ) ↦ u.val x) fun x y u ↦ ?_
  obtain ⟨h, hhB, hu⟩ := u.property
  rw [← hu]
  have hlip := lipschitzWith_driftResolventBCF_apply v α hα h
  have hle : (2 / driftGap v α) * ‖h‖ ≤ (2 / driftGap v α) * max M 0 :=
    mul_le_mul_of_nonneg_left ((hB h hhB).trans (le_max_left M 0))
      (div_nonneg zero_le_two (driftGap_nonneg v α))
  exact (hlip.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hle dist_nonneg)

/-- **Compactness of the Drift Resolvent on Exponentially Decaying Sets**: if `0 < α`, `0 < μ`,
`μ < driftDecayRate v α`, and every `h ∈ B` satisfies `|h x| ≤ C * expWeight μ x`, then
`closure (driftResolventBCF v α hα '' B)` is compact in `ℝ →ᵇ ℝ`. -/
theorem isCompact_closure_driftResolventBCF_image {v α C μ : ℝ} (hα : 0 < α) (hμ0 : 0 < μ)
    (hμ : μ < driftDecayRate v α) {B : Set (ℝ →ᵇ ℝ)}
    (hB : ∀ h ∈ B, ∀ x : ℝ, |h x| ≤ C * expWeight μ x) :
    IsCompact (closure (driftResolventBCF v α hα '' B)) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨h₀, hh₀⟩
  · simp
  have hC : 0 ≤ C := by
    have h0 := hB h₀ hh₀ 0
    simpa using (abs_nonneg (h₀ 0)).trans h0
  have hnorm : ∀ h ∈ B, ‖h‖ ≤ C := fun h hh ↦
    (BoundedContinuousFunction.norm_le hC).mpr fun x ↦ by
      simpa [Real.norm_eq_abs] using (hB h hh x).trans
        (mul_le_mul_of_nonneg_left (expWeight_le_one hμ0.le x) hC)
  let M' : ℝ := C * ((driftGap v α)⁻¹ * ((-driftRootNeg v α - μ)⁻¹ + (driftRootPos v α - μ)⁻¹))
  have hdom : ∀ u ∈ driftResolventBCF v α hα '' B, ∀ x : ℝ, |u x| ≤ M' * expWeight μ x := by
    rintro _ ⟨h, hh, rfl⟩ x
    rw [driftResolventBCF_apply, expWeight_apply]
    exact abs_driftResolvent_le_expDecay hα hμ0.le hμ h.continuous.aestronglyMeasurable
      (fun t ↦ by simpa [expWeight_apply] using hB h hh t) x
  exact isCompact_closure_of_expDecay_of_equicontinuous _ hμ0 hdom fun R _ ↦
    (equicontinuous_driftResolventBCF_image hα hnorm).equicontinuousOn _

end Compactness

end ODE
