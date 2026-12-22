module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Blaschke's Rolling Theorem in Euclidean Spaces

This module develops countable-exception real monotonicity lemmas, local and global
$\lambda$-convexity in Euclidean spaces, and Blaschke's rolling theorem for compact convex bodies
in $\mathbb{R}^n$ ($n \ge 2$).

## Main declarations

- `Convex.le_of_right_slope_nonneg_of_countable`,
  `Convex.monotoneOn_of_right_slope_nonneg_of_countable`,
  `Convex.antitoneOn_of_right_slope_nonpos_of_countable`,
  `Convex.monotoneOn_of_hasDerivAt_nonneg_of_countable`: countable-exception real monotonicity.
- `Convex.IsLocallyLambdaConvex`, `Convex.IsGloballyLambdaConvex`,
  `Convex.isLocallyLambdaConvex_iff_local_body`,
  `Convex.isGloballyLambdaConvex_iff_eq_sInter`: $\lambda$-convexity definitions and equivalences.
- `Convex.subset_closedBall_of_isLocallyLambdaConvex`, `Convex.blaschke_rolling_euclidean`,
  `Convex.isLocallyLambdaConvex_iff_isGloballyLambdaConvex`: Euclidean Blaschke's rolling theorem.
- `Convex.isGloballyLambdaConvex_closedBall`, `Convex.isLocallyLambdaConvex_closedBall`,
  `Convex.not_isLocallyLambdaConvex_closedBall_two_div`,
  `Convex.isGloballyLambdaConvex_lens_finTwo`, `Convex.isLocallyLambdaConvex_lens_finTwo`,
  `Convex.lens_finTwo_isLambdaConvexBody`: nontrivial Euclidean witnesses.

## References

* Kostiantyn Drach, Kateryna Tatarko, *A complete solution to the reverse isoperimetric problem
  for $λ$-convex bodies*, arXiv:2610.40291 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Filter
open scoped Topology RealInnerProductSpace

namespace Convex

/-! ### Countable-exception real monotonicity -/

section CountableMonotone

private lemma summable_jump (s : ℕ → ℝ) (t : ℝ) :
    Summable fun k : ℕ ↦ if s k < t then ((1 : ℝ) / 2) ^ k else 0 :=
  Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
    (fun k ↦ by split_ifs <;> first | exact le_rfl | positivity) hasSum_geometric_two.summable

private lemma jump_mono (s : ℕ → ℝ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    (∑' k : ℕ, if s k < t₁ then ((1 : ℝ) / 2) ^ k else 0) ≤
      ∑' k : ℕ, if s k < t₂ then ((1 : ℝ) / 2) ^ k else 0 :=
  (summable_jump s t₁).tsum_le_tsum (fun k ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (lt_of_lt_of_le h1 h)).elim
    · positivity
    · exact le_rfl) (summable_jump s t₂)

private lemma jump_step_ge (s : ℕ → ℝ) {k₀ : ℕ} {c u : ℝ} (hc : s k₀ = c) (hcu : c < u) :
    ((1 : ℝ) / 2) ^ k₀ ≤
      (∑' k : ℕ, if s k < u then ((1 : ℝ) / 2) ^ k else 0) -
        (∑' k : ℕ, if s k < c then ((1 : ℝ) / 2) ^ k else 0) := by
  classical
  rw [← (summable_jump s u).tsum_sub (summable_jump s c)]
  have hsum := hasSum_ite_eq k₀ (((1 : ℝ) / 2) ^ k₀)
  have hterm : ∀ k : ℕ, (if k = k₀ then ((1 : ℝ) / 2) ^ k₀ else 0) ≤
      (if s k < u then ((1 : ℝ) / 2) ^ k else 0) -
        (if s k < c then ((1 : ℝ) / 2) ^ k else 0) := fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; simp [hc, hcu]
    · simp only [hk, ↓reduceIte]
      by_cases h1 : s k < u
      · by_cases h2 : s k < c
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte, sub_zero]; positivity
      · have h2 : ¬ s k < c := fun h ↦ h1 (lt_trans h hcu)
        simp [h1, h2]
  calc ((1 : ℝ) / 2) ^ k₀
      = ∑' k : ℕ, if k = k₀ then ((1 : ℝ) / 2) ^ k₀ else 0 := hsum.tsum_eq.symm
    _ ≤ _ := hsum.summable.tsum_le_tsum hterm ((summable_jump s u).sub (summable_jump s c))

/-- If $f \colon \mathbb{R} \to \mathbb{R}$ is continuous on $[a, b]$ ($a \le b$) and outside a
countable set $S$ admits arbitrarily flat nonnegative lower right secant slopes inside $[a, b]$,
then $f(a) \le f(b)$. -/
theorem le_of_right_slope_nonneg_of_countable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {S : Set ℝ} (hS : S.Countable)
    (hslope : ∀ t ∈ Ioo a b \ S, ∀ ε > 0, ∃ h > 0, t + h ≤ b ∧ -ε * h ≤ f (t + h) - f t) :
    f a ≤ f b := by
  obtain ⟨s, hs⟩ := (hS.insert a).exists_eq_range (insert_nonempty a S)
  let J : ℝ → ℝ := fun t ↦ ∑' k : ℕ, if s k < t then ((1 : ℝ) / 2) ^ k else 0
  have hJ_nonneg : ∀ t, 0 ≤ J t := fun t ↦ tsum_nonneg fun k ↦ by split_ifs <;> positivity
  have hJ_le_two : ∀ t, J t ≤ 2 := fun t ↦
    ((summable_jump s t).tsum_le_tsum (fun k ↦ by split_ifs <;> first | exact le_rfl | positivity)
      hasSum_geometric_two.summable).trans_eq hasSum_geometric_two.tsum_eq
  suffices hε_bound : ∀ ε > 0, f a ≤ f b + ε * (b - a + 2) by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hpos : 0 < b - a + 2 := by linarith
    simpa [div_mul_cancel₀ _ hpos.ne'] using hε_bound (δ / (b - a + 2)) (div_pos hδ hpos)
  intro ε hε
  let g : ℝ → ℝ := fun t ↦ f t + ε * (t - a) + ε * J t
  let A : Set ℝ := {t ∈ Icc a b | g a ≤ g t}
  have haA : a ∈ A := ⟨⟨le_rfl, hab⟩, le_rfl⟩
  have hAbdd : BddAbove A := ⟨b, fun _ ht ↦ ht.1.2⟩
  let c : ℝ := sSup A
  have hac : a ≤ c := le_csSup hAbdd haA
  have hcb : c ≤ b := csSup_le ⟨a, haA⟩ fun _ ht ↦ ht.1.2
  have hcA : c ∈ A := by
    refine ⟨⟨hac, hcb⟩, ?_⟩
    rcases hac.eq_or_lt with hac_eq | _
    · rw [← hac_eq]
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hcont : ContinuousWithinAt (fun t ↦ f t + ε * (t - a)) (Icc a b) c :=
        (hf c ⟨hac, hcb⟩).add (continuousWithinAt_const.mul
          (continuousWithinAt_id.sub continuousWithinAt_const))
      obtain ⟨η, hη, hη_bound⟩ := Metric.continuousWithinAt_iff.mp hcont δ hδ
      obtain ⟨t, htA, htc⟩ := exists_lt_of_lt_csSup ⟨a, haA⟩ (sub_lt_self c hη)
      have htc_le : t ≤ c := le_csSup hAbdd htA
      have hdiff : |(f t + ε * (t - a)) - (f c + ε * (c - a))| < δ := by
        simpa [Real.dist_eq] using hη_bound htA.1 (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htc_le)]; linarith)
      have hga : g a ≤ g t := htA.2
      dsimp only [g] at hga ⊢
      nlinarith [(abs_lt.mp hdiff).2, jump_mono s htc_le]
  have hcb_eq : c = b := by
    by_contra hne
    have hcb_lt : c < b := lt_of_le_of_ne hcb hne
    by_cases hcS : c ∈ insert a S
    · obtain ⟨k₀, hk₀⟩ := hs ▸ hcS
      obtain ⟨η, hη, hη_bound⟩ :=
        Metric.continuousWithinAt_iff.mp (hf c ⟨hac, hcb⟩) (ε * ((1 : ℝ) / 2) ^ k₀) (by positivity)
      let u : ℝ := min b (c + η / 2)
      have hcu : c < u := lt_min hcb_lt (by linarith)
      have hu_mem : u ∈ Icc a b := ⟨le_trans hac hcu.le, min_le_left _ _⟩
      have hf_diff : |f u - f c| < ε * ((1 : ℝ) / 2) ^ k₀ := by
        simpa [Real.dist_eq] using hη_bound hu_mem (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hcu)]; linarith [min_le_right b (c + η / 2)])
      have hgu : g c < g u := by
        dsimp only [g]; nlinarith [(abs_lt.mp hf_diff).1, jump_step_ge s hk₀ hcu]
      exact not_lt_of_ge (le_csSup hAbdd ⟨hu_mem, hcA.2.trans hgu.le⟩) hcu
    · have hc_mem : c ∈ Ioo a b \ S :=
        ⟨⟨lt_of_le_of_ne hac (fun (h : a = c) ↦ hcS (h ▸ mem_insert a S)), hcb_lt⟩,
          fun h ↦ hcS (mem_insert_of_mem a h)⟩
      obtain ⟨h, hh_pos, hch_le, hch_slope⟩ := hslope c hc_mem ε hε
      have hgc_le : g c ≤ g (c + h) := by
        dsimp only [g]; nlinarith [jump_mono s (show c ≤ c + h by linarith)]
      exact not_lt_of_ge (le_csSup hAbdd ⟨⟨by linarith, hch_le⟩, hcA.2.trans hgc_le⟩) (by linarith)
  have hgb : g a ≤ g b := hcb_eq ▸ hcA.2
  dsimp only [g] at hgb
  nlinarith [hJ_nonneg a, hJ_le_two b]

/-- A continuous function on $[a, b]$ whose right lower secant slopes are arbitrarily close to
nonnegative at arbitrarily small steps outside a countable exceptional set is monotone on
$[a, b]$. -/
theorem monotoneOn_of_right_slope_nonneg_of_countable {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {S : Set ℝ} (hS : S.Countable)
    (hslope : ∀ t ∈ Ioo a b \ S, ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, -ε * h ≤ f (t + h) - f t) :
    MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  refine le_of_right_slope_nonneg_of_countable hxy (hf.mono (Icc_subset_Icc hx.1 hy.2)) hS ?_
  intro t ⟨⟨hxt, hty⟩, htS⟩ ε hε
  obtain ⟨h, ⟨hh_pos, hh_lt⟩, hbound⟩ :=
    hslope t ⟨⟨lt_of_le_of_lt hx.1 hxt, lt_of_lt_of_le hty hy.2⟩, htS⟩ ε hε (y - t)
      (sub_pos.mpr hty)
  exact ⟨h, hh_pos, by linarith, hbound⟩

/-- A continuous function on $[a, b]$ whose right upper secant slopes are arbitrarily close to
nonpositive at arbitrarily small steps outside a countable exceptional set is antitone on
$[a, b]$. -/
theorem antitoneOn_of_right_slope_nonpos_of_countable {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {S : Set ℝ} (hS : S.Countable)
    (hslope : ∀ t ∈ Ioo a b \ S, ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, f (t + h) - f t ≤ ε * h) :
    AntitoneOn f (Icc a b) := by
  have hmono : MonotoneOn (fun t ↦ -f t) (Icc a b) :=
    monotoneOn_of_right_slope_nonneg_of_countable hf.neg hS fun t ht ε hε δ hδ ↦
      let ⟨h, hh, hb⟩ := hslope t ht ε hε δ hδ; ⟨h, hh, by linarith⟩
  intro x hx y hy hxy
  linarith [hmono hx hy hxy]

/-- A continuous function on $[a, b]$ with nonnegative derivative outside a countable exceptional
set is monotone on $[a, b]$. -/
theorem monotoneOn_of_hasDerivAt_nonneg_of_countable {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) {S : Set ℝ} (hS : S.Countable)
    (hderiv : ∀ t ∈ Ioo a b \ S, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt f d t) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_right_slope_nonneg_of_countable hf hS fun t ht ε hε δ hδ ↦ ?_
  obtain ⟨d, hd0, hdt⟩ := hderiv t ht
  obtain ⟨h, hslope_gt, hhIoo⟩ := ((hdt.tendsto_slope_zero_right.eventually
    (Ioi_mem_nhds (sub_lt_self d hε))).and (Ioo_mem_nhdsGT hδ)).exists
  refine ⟨h, hhIoo, ?_⟩
  rw [smul_eq_mul] at hslope_gt
  have h1 := mul_lt_mul_of_pos_left hslope_gt hhIoo.1
  rw [← mul_assoc, mul_inv_cancel₀ hhIoo.1.ne', one_mul] at h1; nlinarith

end CountableMonotone

/-! ### Local and global $\lambda$-convexity -/

section LambdaConvexDefs

variable {E : Type*} [PseudoMetricSpace E]

/-- A set $K$ in a pseudometric space is *locally $\lambda$-convex* if every boundary point
$p \in \partial K$ admits a supporting ball of radius $1 / \lambda$ whose sphere passes through
$p$ and which contains $U \cap \partial K$ for some neighborhood $U$ of $p$. -/
@[expose] def IsLocallyLambdaConvex (lam : ℝ) (K : Set E) : Prop :=
  ∀ p ∈ frontier K, ∃ z : E, ∃ U ∈ 𝓝 p,
    p ∈ Metric.sphere z (1 / lam) ∧ U ∩ frontier K ⊆ Metric.closedBall z (1 / lam)

/-- Definitional unfolding of `Convex.IsLocallyLambdaConvex`. -/
theorem isLocallyLambdaConvex_def (lam : ℝ) (K : Set E) :
    IsLocallyLambdaConvex lam K =
      ∀ p ∈ frontier K, ∃ z : E, ∃ U ∈ 𝓝 p,
        p ∈ Metric.sphere z (1 / lam) ∧ U ∩ frontier K ⊆ Metric.closedBall z (1 / lam) := rfl

/-- Characterization of `Convex.IsLocallyLambdaConvex`. -/
@[simp, grind =]
theorem isLocallyLambdaConvex_iff {lam : ℝ} {K : Set E} :
    IsLocallyLambdaConvex lam K ↔
      ∀ p ∈ frontier K, ∃ z : E, ∃ U ∈ 𝓝 p,
        p ∈ Metric.sphere z (1 / lam) ∧ U ∩ frontier K ⊆ Metric.closedBall z (1 / lam) := Iff.rfl

/-- A set $K$ in a pseudometric space is *globally $\lambda$-convex* if every boundary point
$p \in \partial K$ admits a supporting closed ball of radius $1 / \lambda$ whose sphere passes
through $p$ and which contains all of $K$. -/
@[expose] def IsGloballyLambdaConvex (lam : ℝ) (K : Set E) : Prop :=
  ∀ p ∈ frontier K, ∃ z : E,
    p ∈ Metric.sphere z (1 / lam) ∧ K ⊆ Metric.closedBall z (1 / lam)

/-- Definitional unfolding of `Convex.IsGloballyLambdaConvex`. -/
theorem isGloballyLambdaConvex_def (lam : ℝ) (K : Set E) :
    IsGloballyLambdaConvex lam K =
      ∀ p ∈ frontier K, ∃ z : E,
        p ∈ Metric.sphere z (1 / lam) ∧ K ⊆ Metric.closedBall z (1 / lam) := rfl

/-- Characterization of `Convex.IsGloballyLambdaConvex`. -/
@[simp, grind =]
theorem isGloballyLambdaConvex_iff {lam : ℝ} {K : Set E} :
    IsGloballyLambdaConvex lam K ↔
      ∀ p ∈ frontier K, ∃ z : E,
        p ∈ Metric.sphere z (1 / lam) ∧ K ⊆ Metric.closedBall z (1 / lam) := Iff.rfl

/-- Every closed globally $\lambda$-convex set is locally $\lambda$-convex. -/
theorem IsGloballyLambdaConvex.isLocallyLambdaConvex {lam : ℝ} {K : Set E}
    (hK_closed : IsClosed K) (h : IsGloballyLambdaConvex lam K) :
    IsLocallyLambdaConvex lam K := fun p hp ↦
  let ⟨z, hpz, hKz⟩ := h p hp
  ⟨z, univ, univ_mem, hpz, by
    rw [univ_inter]; exact (frontier_subset_iff_isClosed.mpr hK_closed).trans hKz⟩

end LambdaConvexDefs

section LambdaConvexEquivs

private lemma norm_smul_add_orth_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (huv : ⟪v, u⟫ = 0) (a : ℝ) :
    ‖a • u + v‖ ^ 2 = a ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, real_inner_comm, huv, norm_smul, hu, Real.norm_eq_abs,
    mul_one, mul_zero, mul_zero, add_zero, sq_abs]

private lemma norm_orthonormal_comb_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (a b : ℝ) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h1 : ⟪b • v, u⟫ = 0 := by rw [inner_smul_left, real_inner_comm, huv, mul_zero]
  rw [norm_smul_add_orth_sq hu h1 a, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]

private lemma parallelogram_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

private lemma exists_unit_orth_euclidean {n : ℕ} (hn : 2 ≤ n) (u : EuclideanSpace ℝ (Fin n)) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ ⟪v, u⟫ = 0 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hle : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := by
    by_cases hu : u = 0
    · rw [hu, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hu).le
  have hne_top : (ℝ ∙ u) ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top, hfin] at hle; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hne_top (Submodule.orthogonal_eq_bot_iff.mp hbot))
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  · rw [inner_smul_left, real_inner_comm,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw_mem, mul_zero]

private lemma arc_mem_ball_diff_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p z u₀ e₂ : E} {R ρ r θ φ : ℝ}
    (hu₀ : ‖u₀‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪u₀, e₂⟫ = 0) (hpz : p - z = R • u₀)
    (hR : 0 < R) (hr0 : 0 < r) (hrρ : r < ρ) (hcos_le : Real.cos θ ≤ Real.cos φ)
    (hgt : R ^ 2 < R ^ 2 + r ^ 2 + 2 * R * r * Real.cos θ) :
    p + (r * Real.cos φ) • u₀ + (r * Real.sin φ) • e₂ ∈
      Metric.ball p ρ \ Metric.closedBall z R := by
  let q : E := p + (r * Real.cos φ) • u₀ + (r * Real.sin φ) • e₂
  have hnp : ‖q - p‖ ^ 2 = r ^ 2 := by
    rw [show q - p = (r * Real.cos φ) • u₀ + (r * Real.sin φ) • e₂ by simp only [q]; abel,
      norm_orthonormal_comb_sq hu₀ he₂ horth]
    nlinarith [Real.cos_sq_add_sin_sq φ]
  have hnz : ‖q - z‖ ^ 2 = R ^ 2 + r ^ 2 + 2 * R * r * Real.cos φ := by
    have hqsub : q - z = (R + r * Real.cos φ) • u₀ + (r * Real.sin φ) • e₂ := by
      rw [show q - z = (p - z) + (r * Real.cos φ) • u₀ + (r * Real.sin φ) • e₂ by
        simp only [q]; abel, hpz, ← add_smul]
    rw [hqsub, norm_orthonormal_comb_sq hu₀ he₂ horth]
    nlinarith [Real.cos_sq_add_sin_sq φ]
  have hcos_mul : 2 * R * r * Real.cos θ ≤ 2 * R * r * Real.cos φ :=
    mul_le_mul_of_nonneg_left hcos_le (by positivity)
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]; nlinarith [norm_nonneg (q - p)]
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le]; nlinarith [norm_nonneg (q - z)]

private lemma isPreconnected_ball_diff_closedBall {n : ℕ} {p z : EuclideanSpace ℝ (Fin n)}
    {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ ≤ R) (hpz : p ∈ Metric.sphere z R) :
    IsPreconnected (Metric.ball p ρ \ Metric.closedBall z R) := by
  set W : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball p ρ \ Metric.closedBall z R
  have hpz_norm : ‖p - z‖ = R := by rw [Metric.mem_sphere, dist_eq_norm] at hpz; exact hpz
  let u₀ : EuclideanSpace ℝ (Fin n) := R⁻¹ • (p - z)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hpz_norm, inv_mul_cancel₀ hR.ne']
  have hpz_eq : p - z = R • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hR.ne']
  have hray_mem : ∀ c : ℝ, 0 < c → c < ρ → p + c • u₀ ∈ W := fun c hc0 hcρ ↦ by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hc0.le, hu₀_norm, mul_one]; exact hcρ
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le,
        show p + c • u₀ - z = (R + c) • u₀ by
          rw [show p + c • u₀ - z = (p - z) + c • u₀ by abel, hpz_eq, add_smul],
        norm_smul, Real.norm_of_nonneg (by linarith), hu₀_norm, mul_one]; linarith
  let w₀ : EuclideanSpace ℝ (Fin n) := p + (ρ / 2) • u₀
  have hw₀_mem : w₀ ∈ W := hray_mem (ρ / 2) (half_pos hρ) (half_lt_self hρ)
  have hray_join : ∀ r : ℝ, 0 < r → r < ρ → JoinedIn W (p + r • u₀) w₀ := fun r hr0 hrρ ↦ by
    let γ : unitInterval → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ p + ((1 - (t : ℝ)) * r + (t : ℝ) * (ρ / 2)) • u₀
    refine ⟨⟨⟨γ, by fun_prop⟩, by simp [γ], by simp [γ, w₀]⟩, fun t ↦
      hray_mem _ (by nlinarith [t.property.1, t.property.2])
          (by nlinarith [t.property.1, t.property.2])⟩
  have hpath : IsPathConnected W := by
    refine ⟨w₀, hw₀_mem, fun w hw ↦ (?_ : JoinedIn W w w₀).symm⟩
    have hw_ball : ‖w - p‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hw.1
    have hw_out : R < ‖w - z‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
    let a : ℝ := ⟪w - p, u₀⟫
    let v : EuclideanSpace ℝ (Fin n) := (w - p) - a • u₀
    have hvu₀ : ⟪v, u₀⟫ = 0 := by simp [v, a, inner_sub_left, inner_smul_left, hu₀_norm]
    have hpyth : ‖w - p‖ ^ 2 = a ^ 2 + ‖v‖ ^ 2 := by
      rw [show w - p = a • u₀ + v by simp [v], norm_smul_add_orth_sq hu₀_norm hvu₀]
    have hpyth_z : ‖w - z‖ ^ 2 = (R + a) ^ 2 + ‖v‖ ^ 2 := by
      rw [show w - z = (R + a) • u₀ + v by
        rw [show w - z = (p - z) + (w - p) by abel, hpz_eq, show w - p = a • u₀ + v by simp [v],
          ← add_assoc, ← add_smul], norm_smul_add_orth_sq hu₀_norm hvu₀]
    have hr_pos : 0 < ‖w - p‖ := by
      by_contra h0
      have hwp : w = p :=
        sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _)))
      rw [hwp, hpz_norm] at hw_out; exact lt_irrefl R hw_out
    by_cases hv : v = 0
    · have ha_abs : |a| < ρ := by
        have : a ^ 2 = ‖w - p‖ ^ 2 := by simp [hpyth, hv]
        nlinarith [sq_abs a, norm_nonneg (w - p)]
      have ha_pos : 0 < a := by
        rw [hv, norm_zero, zero_pow two_ne_zero, add_zero] at hpyth_z
        nlinarith [(abs_lt.mp ha_abs).1]
      have hw_eq : w = p + a • u₀ := by rw [← sub_eq_zero.mp hv]; abel
      rw [hw_eq]
      exact hray_join a ha_pos (by linarith [(abs_lt.mp ha_abs).2])
    · let r : ℝ := ‖w - p‖
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let e₂ : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have he₂_norm : ‖e₂‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hu₀e₂ : ⟪u₀, e₂⟫ = 0 := by rw [inner_smul_right, real_inner_comm, hvu₀, mul_zero]
      have har_le : |a / r| ≤ 1 := by
        rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]; nlinarith [sq_abs a, sq_nonneg ‖v‖]
      let θ : ℝ := Real.arccos (a / r)
      have hcosθ : Real.cos θ = a / r := Real.cos_arccos (abs_le.mp har_le).1 (abs_le.mp har_le).2
      have hsinθ : Real.sin θ = ‖v‖ / r := by
        have h1 : 1 - (a / r) ^ 2 = (‖v‖ / r) ^ 2 := by
          rw [div_pow, div_pow, one_sub_div (pow_ne_zero 2 hr_ne)]
          congr 1; dsimp only [r]; linarith
        rw [Real.sin_arccos, h1, Real.sqrt_sq (by positivity)]
      let α : unitInterval → EuclideanSpace ℝ (Fin n) :=
        fun t ↦ p + (r * Real.cos ((1 - (t : ℝ)) * θ)) • u₀ +
          (r * Real.sin ((1 - (t : ℝ)) * θ)) • e₂
      have hα_src : α 0 = w := by
        change p + (r * Real.cos ((1 - (0 : ℝ)) * θ)) • u₀ +
          (r * Real.sin ((1 - (0 : ℝ)) * θ)) • e₂ = w
        rw [sub_zero, one_mul, hcosθ, hsinθ, mul_div_cancel₀ a hr_ne, mul_div_cancel₀ ‖v‖ hr_ne]
        simp only [e₂, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
        rw [add_assoc, show a • u₀ + v = w - p by simp [v]]; abel
      have hα_tgt : α 1 = p + r • u₀ := by
        change p + (r * Real.cos ((1 - (1 : ℝ)) * θ)) • u₀ +
          (r * Real.sin ((1 - (1 : ℝ)) * θ)) • e₂ = p + r • u₀
        simp
      have hgt : R ^ 2 < R ^ 2 + r ^ 2 + 2 * R * r * Real.cos θ := by
        rw [hcosθ, mul_assoc (2 * R), mul_div_cancel₀ a hr_ne]; dsimp only [r]; nlinarith
      exact JoinedIn.trans ⟨⟨⟨α, by fun_prop⟩, hα_src, hα_tgt⟩, fun t ↦
        arc_mem_ball_diff_closedBall hu₀_norm he₂_norm hu₀e₂ hpz_eq hR hr_pos hw_ball
          (Real.cos_le_cos_of_nonneg_of_le_pi
            (mul_nonneg (sub_nonneg.mpr t.property.2) (Real.arccos_nonneg _)) (Real.arccos_le_pi _)
            (mul_le_of_le_one_left (Real.arccos_nonneg _) (by linarith [t.property.1]))) hgt⟩
        (hray_join r hr_pos hw_ball)
  exact hpath.isConnected.isPreconnected

/-- For a closed convex set $K \subseteq \mathbb{R}^n$ ($n \ge 2$) and a boundary point
$p \in \partial K$ lying on $\partial B(z, 1 / \lambda)$ ($\lambda > 0$), local containment of
$\partial K$ inside $B(z, 1 / \lambda)$ near $p$ is equivalent to local containment of $K$ inside
$B(z, 1 / \lambda)$ near $p$. -/
theorem isLocallyLambdaConvex_iff_local_body {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {p z : EuclideanSpace ℝ (Fin n)} (hp : p ∈ frontier K)
    (hpz : p ∈ Metric.sphere z (1 / lam)) :
    (∃ U ∈ 𝓝 p, U ∩ frontier K ⊆ Metric.closedBall z (1 / lam)) ↔
      (∃ U ∈ 𝓝 p, U ∩ K ⊆ Metric.closedBall z (1 / lam)) := by
  constructor
  · rintro ⟨U, hU, hU_sub⟩
    set R : ℝ := 1 / lam
    have hR : 0 < R := one_div_pos.mpr hlam
    obtain ⟨ρ₀, hρ₀, hball_sub⟩ := Metric.mem_nhds_iff.mp hU
    set ρ : ℝ := min ρ₀ R
    have hρ : 0 < ρ := lt_min hρ₀ hR
    set W : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball p ρ \ Metric.closedBall z R
    have hW_cov : W ⊆ interior K ∪ (closure K)ᶜ := fun w hw ↦ by
      by_cases hcl : w ∈ closure K
      · left; by_contra hint
        exact hw.2 (hU_sub ⟨hball_sub (Metric.ball_subset_ball (min_le_left _ _) hw.1), hcl, hint⟩)
      · exact Or.inr hcl
    rcases (isPreconnected_ball_diff_closedBall hR hρ (min_le_right _ _) hpz).subset_or_subset
      isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset_closure) hW_cov with hW_int | hW_compl
    · exfalso
      obtain ⟨v, hv_norm, hvu⟩ := exists_unit_orth_euclidean hn (p - z)
      let v' : EuclideanSpace ℝ (Fin n) := (ρ / 2) • v
      have hv'_norm : ‖v'‖ = ρ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hv_norm, mul_one]
      have hv'_orth : ⟪v', p - z⟫ = 0 := by rw [inner_smul_left, hvu, mul_zero]
      have hpz_norm : ‖p - z‖ = R := by rw [Metric.mem_sphere, dist_eq_norm] at hpz; exact hpz
      have hpm : ∀ s : ℝ, |s| = 1 → p + s • v' ∈ W := fun s hs ↦ by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs,
            one_mul, hv'_norm]; linarith
        · rw [Metric.mem_closedBall, dist_eq_norm, not_le]
          have hsq : ‖p + s • v' - z‖ ^ 2 = R ^ 2 + (ρ / 2) ^ 2 := by
            rw [show p + s • v' - z = (p - z) + s • v' by abel, norm_add_sq_real, inner_smul_right,
              real_inner_comm, hv'_orth, hpz_norm, norm_smul, Real.norm_eq_abs, hs, one_mul,
              hv'_norm]; ring
          nlinarith [norm_nonneg (p + s • v' - z)]
      have hmid : (1 / 2 : ℝ) • (p + (1 : ℝ) • v') + (1 / 2 : ℝ) • (p + (-1 : ℝ) • v') = p := by
        module
      exact hp.2 (hmid ▸ hK_conv.interior (hW_int (hpm 1 (by norm_num)))
        (hW_int (hpm (-1) (by norm_num))) (by norm_num) (by norm_num) (by norm_num))
    · exact ⟨Metric.ball p ρ, Metric.ball_mem_nhds p hρ, fun x ⟨hx_ball, hxK⟩ ↦
        by_contra fun hxB ↦ hW_compl ⟨hx_ball, hxB⟩ (subset_closure hxK)⟩
  · rintro ⟨U, hU, hU_sub⟩
    exact ⟨U, hU, fun x ⟨hxU, hxfr⟩ ↦ hU_sub ⟨hxU, frontier_subset_iff_isClosed.mpr hK_closed hxfr⟩⟩

/-- A closed set $K$ with nonempty interior in a proper real normed space is globally
$\lambda$-convex ($\lambda > 0$) if and only if it equals the intersection of all closed balls of
radius $1 / \lambda$ containing $K$. -/
theorem isGloballyLambdaConvex_iff_eq_sInter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {lam : ℝ} (hlam : 0 < lam) {K : Set E} (hK_closed : IsClosed K)
    (hK_int : (interior K).Nonempty) :
    IsGloballyLambdaConvex lam K ↔
      K = ⋂₀ {B : Set E | ∃ z : E, B = Metric.closedBall z (1 / lam) ∧ K ⊆ B} := by
  set R : ℝ := 1 / lam
  have hR : 0 < R := one_div_pos.mpr hlam
  constructor
  · intro hglob
    refine Subset.antisymm (fun x hx B ⟨_, _, hKB⟩ ↦ hKB hx) fun x hx ↦ ?_
    by_contra hxK
    obtain ⟨x₀, hx₀⟩ := hK_int
    let γ : ℝ → E := fun s ↦ (1 - s) • x₀ + s • x
    have hγ_cont : Continuous γ := by fun_prop
    let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ K}
    have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using interior_subset hx₀⟩
    have hAbdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
    let t : ℝ := sSup A
    have ht0 : 0 ≤ t := le_csSup hAbdd h0A
    have ht1 : t ≤ 1 := csSup_le ⟨0, h0A⟩ fun _ hs ↦ hs.1.2
    have htA : t ∈ A := (isClosed_Icc.inter (hK_closed.preimage hγ_cont)).csSup_mem ⟨0, h0A⟩ hAbdd
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 fun h ↦ hxK (by simpa [A, γ, h] using htA.2)
    have hqt_fr : γ t ∈ frontier K := by
      refine ⟨subset_closure htA.2, fun hint ↦ ?_⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hγ_cont) t hint
      let s : ℝ := min 1 (t + δ / 2)
      have hts : t < s := lt_min ht_lt1 (by linarith)
      have hs_ball : s ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
        linarith [min_le_right (1 : ℝ) (t + δ / 2)]
      exact not_lt_of_ge
        (le_csSup hAbdd ⟨⟨le_trans ht0 hts.le, min_le_left _ _⟩, interior_subset (hδ_sub hs_ball)⟩)
        hts
    obtain ⟨z, hqz, hKz⟩ := hglob (γ t) hqt_fr
    have h1 : ‖x₀ - z‖ < R := by
      have : x₀ ∈ Metric.ball z R := (interior_closedBall z hR.ne') ▸ interior_mono hKz hx₀
      rwa [Metric.mem_ball, dist_eq_norm] at this
    have h2 : ‖x - z‖ ≤ R := by
      have : x ∈ Metric.closedBall z R := hx (Metric.closedBall z R) ⟨z, rfl, hKz⟩
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    have h3 : ‖γ t - z‖ = R := by rw [Metric.mem_sphere, dist_eq_norm] at hqz; exact hqz
    have htri : ‖γ t - z‖ ≤ (1 - t) * ‖x₀ - z‖ + t * ‖x - z‖ := by
      have hdecomp : γ t - z = (1 - t) • (x₀ - z) + t • (x - z) := by simp only [γ]; module
      calc ‖γ t - z‖ ≤ ‖(1 - t) • (x₀ - z)‖ + ‖t • (x - z)‖ := hdecomp ▸ norm_add_le _ _
        _ = (1 - t) * ‖x₀ - z‖ + t * ‖x - z‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    nlinarith
  · intro hK_eq p hp
    have hpK : p ∈ K := frontier_subset_iff_isClosed.mpr hK_closed hp
    have hex_seq : ∀ k : ℕ, ∃ x : E, x ∉ K ∧ dist x p < 1 / ((k : ℝ) + 1) := fun k ↦ by
      by_contra h; push Not at h
      exact hp.2 (mem_interior.mpr ⟨Metric.ball p (1 / ((k : ℝ) + 1)), fun y hy ↦ by
        by_contra hyK; exact not_lt_of_ge (h y hyK) (by simpa [Metric.mem_ball] using hy),
        Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩)
    choose x hxK hxdist using hex_seq
    have hex_ball : ∀ k : ℕ, ∃ z : E, K ⊆ Metric.closedBall z R ∧ x k ∉ Metric.closedBall z R := by
      intro k
      have hx_not : x k ∉ ⋂₀ {B : Set E | ∃ z : E, B = Metric.closedBall z R ∧ K ⊆ B} :=
        hK_eq ▸ hxK k
      simp only [mem_sInter, mem_ofPred_eq, not_forall, exists_prop] at hx_not
      obtain ⟨_, ⟨z, rfl, hKz⟩, hxkB⟩ := hx_not
      exact ⟨z, hKz, hxkB⟩
    choose z hKz hxz using hex_ball
    obtain ⟨z₀, _, φ, hφ_mono, hz_tend⟩ := (isCompact_closedBall p R).tendsto_subseq
      (fun k ↦ by rw [Metric.mem_closedBall, dist_comm]; exact hKz k hpK)
    have hx_tend : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 p) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun k hk ↦ lt_trans (hxdist (φ k)) (lt_of_le_of_lt (one_div_le_one_div_of_le
        (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_trans hk (hφ_mono.id_le k)) 1))
        hN)⟩
    have hKz₀ : K ⊆ Metric.closedBall z₀ R := fun y hy ↦
      le_of_tendsto (tendsto_const_nhds.dist hz_tend) (Eventually.of_forall fun k ↦ hKz (φ k) hy)
    have hpz₀_ge : R ≤ dist p z₀ := ge_of_tendsto (hx_tend.dist hz_tend)
      (Eventually.of_forall fun k ↦ le_of_not_ge (by simpa [Metric.mem_closedBall] using hxz (φ k)))
    exact ⟨z₀, by rw [Metric.mem_sphere]; exact le_antisymm (hKz₀ hpK) hpz₀_ge, hKz₀⟩

end LambdaConvexEquivs

/-! ### Two-dimensional Euclidean Blaschke rolling theorem -/

section PlanarBlaschke

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def vec2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma e2_norm_sq (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  have := real_inner_self_eq_norm_sq v
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, ← sq] at this
  linarith

private lemma inner_vec2 (x : E2) (a b : ℝ) : ⟪x, vec2 a b⟫ = x 0 * a + x 1 * b := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, vec2, mul_comm]

private lemma norm_vec2_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [e2_norm_sq, vec2_zero, vec2_one]

private lemma norm_vec2 (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec2 a b)), norm_vec2_sq]

private lemma vec2_ne_zero_of_one {a b : ℝ} (hb : b ≠ 0) : vec2 a b ≠ 0 := fun h ↦
  hb (by simpa [vec2] using congr_fun (congr_arg WithLp.ofLp h) 1)

private lemma continuous_vec2 : Continuous fun p : ℝ × ℝ ↦ vec2 p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private noncomputable def rotToE1 (e : E2) (he : ‖e‖ = 1) : E2 ≃ₗᵢ[ℝ] E2 where
  toFun v := vec2 (e 0 * v 0 + e 1 * v 1) (-e 1 * v 0 + e 0 * v 1)
  invFun v := vec2 (e 0 * v 0 - e 1 * v 1) (e 1 * v 0 + e 0 * v 1)
  map_add' _ _ := by ext i; fin_cases i <;> simp [vec2] <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [vec2] <;> ring
  left_inv v := by
    have hsq : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← e2_norm_sq, he, one_pow]
    ext i; fin_cases i <;> simp [vec2]
    · linear_combination v 0 * hsq
    · linear_combination v 1 * hsq
  right_inv v := by
    have hsq : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← e2_norm_sq, he, one_pow]
    ext i; fin_cases i <;> simp [vec2]
    · linear_combination v 0 * hsq
    · linear_combination v 1 * hsq
  norm_map' v := by
    change ‖vec2 (e 0 * v 0 + e 1 * v 1) (-e 1 * v 0 + e 0 * v 1)‖ = ‖v‖
    have hsq : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← e2_norm_sq, he, one_pow]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg v)).mp ?_
    rw [norm_vec2_sq, e2_norm_sq]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hsq

private lemma rotToE1_self (e : E2) (he : ‖e‖ = 1) : rotToE1 e he e = vec2 1 0 := by
  have hsq : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← e2_norm_sq, he, one_pow]
  ext i; fin_cases i <;> simp [rotToE1, vec2] <;> linarith

private noncomputable def reflY : E2 ≃ₗᵢ[ℝ] E2 where
  toFun v := vec2 (v 0) (-v 1)
  invFun v := vec2 (v 0) (-v 1)
  map_add' _ _ := by ext i; fin_cases i <;> simp [vec2]; abel
  map_smul' _ _ := by ext i; fin_cases i <;> simp [vec2]
  left_inv v := by ext i; fin_cases i <;> simp [vec2]
  right_inv v := by ext i; fin_cases i <;> simp [vec2]
  norm_map' v := by
    change ‖vec2 (v 0) (-v 1)‖ = ‖v‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg v)).mp (by rw [norm_vec2_sq, e2_norm_sq]; ring)

private lemma inner_le_zero_of_local_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) {q z : E} (hqK : q ∈ K) {R : ℝ} (hR : 0 < R)
    (hqz : q ∈ Metric.sphere z R) {U : Set E} (hU : U ∈ 𝓝 q)
    (hUK : U ∩ K ⊆ Metric.closedBall z R) {y : E} (hy : y ∈ K) :
    ⟪y - q, q - z⟫ ≤ 0 := by
  have hqz_norm : ‖q - z‖ = R := by rw [Metric.mem_sphere, dist_eq_norm] at hqz; exact hqz
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (1 - t) • q + t • y ∈ U :=
    (show Continuous (fun t : ℝ ↦ (1 - t) • q + t • y) by fun_prop).continuousAt.eventually
      (by simpa using hU)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
  by_contra hpos; push Not at hpos
  let t : ℝ := min 1 (min (δ / 2) (⟪y - q, q - z⟫ / (‖y - q‖ ^ 2 + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (lt_min (half_pos hδ) (by positivity))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have hyt_B : (1 - t) • q + t • y ∈ Metric.closedBall z R :=
    hUK ⟨hδ_sub (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ)),
      hK_conv hqK hy (by linarith) ht_pos.le (by ring)⟩
  have hnorm_le : ‖((1 - t) • q + t • y) - z‖ ^ 2 ≤ R ^ 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hyt_B
    nlinarith [norm_nonneg (((1 - t) • q + t • y) - z)]
  rw [show ((1 - t) • q + t • y) - z = (q - z) + t • (y - q) by module, norm_add_sq_real,
    hqz_norm, inner_smul_right, real_inner_comm, norm_smul,
    Real.norm_of_nonneg ht_pos.le] at hnorm_le
  have ht_bound : t * (‖y - q‖ ^ 2 + 1) ≤ ⟪y - q, q - z⟫ :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  nlinarith

private lemma linear_support_mem_frontier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {u m : E} (hu : u ≠ 0) (hmK : m ∈ K) (hmax : ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪m, u⟫) :
    m ∈ frontier K := by
  refine ⟨subset_closure hmK, fun hint ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let y : E := m + (δ / (2 * ‖u‖)) • u
  have hyK : y ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity),
      show δ / (2 * ‖u‖) * ‖u‖ = δ / 2 by field_simp [hu_pos.ne']]; linarith)
  have hy_val : ⟪y, u⟫ = ⟪m, u⟫ + (δ / (2 * ‖u‖)) * ‖u‖ ^ 2 := by
    rw [show y = m + (δ / (2 * ‖u‖)) • u from rfl, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  nlinarith [hmax y hyK, show (0 : ℝ) < (δ / (2 * ‖u‖)) * ‖u‖ ^ 2 by positivity]

private lemma strict_support_unique_finTwo {K : Set E2} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_loc : IsLocallyLambdaConvex 1 K) {u : E2} (hu : u ≠ 0)
    {x₁ x₂ : E2} (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K)
    (hmax₁ : ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x₁, u⟫) (hmax₂ : ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x₂, u⟫) :
    x₁ = x₂ := by
  by_contra hne
  have heq : ⟪x₁, u⟫ = ⟪x₂, u⟫ := le_antisymm (hmax₂ x₁ hx₁) (hmax₁ x₂ hx₂)
  let m : E2 := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hm_fr : m ∈ frontier K :=
    linear_support_mem_frontier hu (hK_conv hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num))
      fun y hy ↦ by
        have hm_val : ⟪m, u⟫ = ⟪x₁, u⟫ := by
          simp only [m, inner_add_left, inner_smul_left, RCLike.conj_to_real]; linarith
        linarith [hmax₁ y hy]
  obtain ⟨z, U, hU, hmz, hUfr⟩ := hK_loc m hm_fr
  obtain ⟨V, hV, hVK⟩ := (isLocallyLambdaConvex_iff_local_body (by norm_num) zero_lt_one
    hK_cpt.isClosed hK_conv hm_fr hmz).mp ⟨U, hU, hUfr⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  let d : E2 := (1 / 2 : ℝ) • (x₂ - x₁)
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr fun hd0 ↦
    hne (sub_eq_zero.mp (by simpa [d] using hd0)).symm
  let t : ℝ := min 1 (δ / (2 * ‖d‖))
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_norm : t * ‖d‖ < δ := by
    have h2 : δ / (2 * ‖d‖) * ‖d‖ = δ / 2 := by field_simp [hd_pos.ne']
    nlinarith [min_le_right (1 : ℝ) (δ / (2 * ‖d‖))]
  have hpm_B : ∀ s : ℝ, |s| = 1 → ‖(m + (s * t) • d) - z‖ ≤ 1 := fun s hs ↦ by
    have hK' : m + (s * t) • d ∈ K := by
      rw [show m + (s * t) • d = ((1 - s * t) / 2) • x₁ + ((1 + s * t) / 2) • x₂ by
        simp only [m, d]; module]
      have hst : |s * t| ≤ 1 := by rw [abs_mul, hs, one_mul, abs_of_pos ht_pos]; exact ht_le1
      exact hK_conv hx₁ hx₂ (by linarith [(abs_le.mp hst).2]) (by linarith [(abs_le.mp hst).1])
        (by ring)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hVK ⟨hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_mul, hs, one_mul, abs_of_pos ht_pos]; exact ht_norm), hK'⟩
  have hplus_B : ‖(m + t • d) - z‖ ≤ 1 := by simpa using hpm_B 1 (by norm_num)
  have hminus_B : ‖(m - t • d) - z‖ ≤ 1 := by
    simpa [neg_smul, ← sub_eq_add_neg] using hpm_B (-1) (by norm_num)
  have hmz_norm : ‖m - z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hmz
  have hpara := parallelogram_sq (m - z) (t • d)
  rw [show (m - z) + t • d = (m + t • d) - z by abel,
    show (m - z) - t • d = (m - t • d) - z by abel,
    norm_smul, Real.norm_of_nonneg ht_pos.le] at hpara
  nlinarith [norm_nonneg ((m + t • d) - z), norm_nonneg ((m - t • d) - z),
    show (0 : ℝ) < (t * ‖d‖) ^ 2 by positivity]

private lemma div_sqrt_one_add_sq_strictMono :
    StrictMono fun s : ℝ ↦ s / Real.sqrt (1 + s ^ 2) := fun a b hab ↦ by
  have ha : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ ha hb]
  by_cases ha0 : 0 ≤ a
  · nlinarith [Real.sq_sqrt (show 0 ≤ 1 + a ^ 2 by positivity),
      Real.sq_sqrt (show 0 ≤ 1 + b ^ 2 by positivity),
      mul_nonneg ha0 hb.le, mul_nonneg (le_trans ha0 hab.le) ha.le]
  · by_cases hb0 : 0 ≤ b
    · linarith [mul_neg_of_neg_of_pos (not_le.mp ha0) hb, mul_nonneg hb0 ha.le]
    · push Not at ha0 hb0
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 + a ^ 2 by positivity),
        Real.sq_sqrt (show 0 ≤ 1 + b ^ 2 by positivity),
        mul_nonneg (neg_nonneg.mpr ha0.le) hb.le, mul_nonneg (neg_nonneg.mpr hb0.le) ha.le]

private lemma supportPoint_continuousAt {K : Set E2} (hK_cpt : IsCompact K)
    {KB : ConvexBody E2} (hKB : (KB : Set E2) = K) {x : E2 → E2}
    (hx_mem : ∀ u, x u ∈ K) (hx_eq : ∀ u, ⟪x u, u⟫ = KB.innerSupportFun u)
    (hx_unique : ∀ {u y : E2}, u ≠ 0 → y ∈ K → (∀ w ∈ K, ⟪w, u⟫ ≤ ⟪y, u⟫) → y = x u)
    {u₀ : E2} (hu₀ : u₀ ≠ 0) : ContinuousAt x u₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_contra hnot; push Not at hnot
  choose u hu_dist hx_dist using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨y, hyK, φ, hφ_mono, hy_tend⟩ := hK_cpt.tendsto_subseq (fun k ↦ hx_mem (u k))
  have hu_tend : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 u₀) := Metric.tendsto_atTop.mpr fun η hη ↦
    let ⟨N, hN⟩ := exists_nat_one_div_lt hη
    ⟨N, fun k hk ↦ lt_trans (hu_dist (φ k)) (lt_of_le_of_lt (one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_trans hk (hφ_mono.id_le k)) 1))
      hN)⟩
  have hmax_y : ∀ w ∈ K, ⟪w, u₀⟫ ≤ ⟪y, u₀⟫ := fun w hw ↦
    le_of_tendsto_of_tendsto (tendsto_const_nhds.inner hu_tend) (hy_tend.inner hu_tend)
      (Eventually.of_forall fun k ↦
        (KB.inner_le_innerSupportFun (u (φ k)) (by rwa [← SetLike.mem_coe, hKB])).trans_eq
          (hx_eq (u (φ k))).symm)
  have hge : ε ≤ dist y (x u₀) :=
    ge_of_tendsto (hy_tend.dist tendsto_const_nhds) (Eventually.of_forall fun k ↦ hx_dist (φ k))
  rw [hx_unique hu₀ hyK hmax_y, dist_self] at hge; linarith

private lemma hasDerivAt_upperSupportFun {KB : ConvexBody E2} {q : ℝ → E2}
    (hq_mem : ∀ s, q s ∈ (KB : Set E2))
    (hq_eq : ∀ s, ⟪q s, vec2 s 1⟫ = KB.innerSupportFun (vec2 s 1))
    (hq_cont : Continuous q) (s : ℝ) :
    HasDerivAt (fun t ↦ KB.innerSupportFun (vec2 t 1)) (q s 0) s := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousAt_iff.mp
    (((PiLp.continuous_apply 2 _ 0).comp hq_cont).continuousAt (x := s)) ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht hts ↦ ?_⟩
  let dH : ℝ := KB.innerSupportFun (vec2 t 1) - KB.innerSupportFun (vec2 s 1)
  have h1 : (t - s) * q s 0 ≤ dH := by
    have hge := KB.inner_le_innerSupportFun (vec2 t 1) (hq_mem s)
    have heq := hq_eq s; rw [inner_vec2] at hge heq; dsimp only [dH]; nlinarith
  have h2 : dH ≤ (t - s) * q t 0 := by
    have hge := KB.inner_le_innerSupportFun (vec2 s 1) (hq_mem t)
    have heq := hq_eq t; rw [inner_vec2] at hge heq; dsimp only [dH]; nlinarith
  have hqdist : |q t 0 - q s 0| < ε := by simpa [Real.dist_eq] using hδ_bound ht
  rw [slope_def_field, Real.dist_eq]; change |dH / (t - s) - q s 0| < ε
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hts) with hneg | hpos
  · have hlo : q t 0 ≤ dH / (t - s) := (le_div_iff_of_neg hneg).mpr (by linarith)
    have hhi : dH / (t - s) ≤ q s 0 := (div_le_iff_of_neg hneg).mpr (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hhi)]; linarith [neg_le_abs (q t 0 - q s 0)]
  · have hlo : q s 0 ≤ dH / (t - s) := (le_div_iff₀ hpos).mpr (by linarith)
    have hhi : dH / (t - s) ≤ q t 0 := (div_le_iff₀ hpos).mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith [le_abs_self (q t 0 - q s 0)]

private lemma smooth_normal_eq_vec2 {K : Set E2} (hK_int : (interior K).Nonempty)
    {KB : ConvexBody E2} (hKB : (KB : Set E2) = K) {q : ℝ → E2}
    (hq_mem : ∀ s, q s ∈ K) (hq_eq : ∀ s, ⟪q s, vec2 s 1⟫ = KB.innerSupportFun (vec2 s 1))
    (hq_unique : ∀ {s : ℝ} {y : E2}, y ∈ K → (∀ w ∈ K, ⟪w, vec2 s 1⟫ ≤ ⟪y, vec2 s 1⟫) → y = q s)
    {s₀ : ℝ} (huniq : ∀ t : ℝ, q t = q s₀ → t = s₀) {w₀ : E2}
    (hw₀_norm : ‖w₀‖ = 1) (hw₀_out : ∀ y ∈ K, ⟪y - q s₀, w₀⟫ ≤ 0) :
    w₀ 0 = s₀ * w₀ 1 ∧ w₀ 1 = 1 / Real.sqrt (1 + s₀ ^ 2) := by
  have hcol : w₀ 0 = s₀ * w₀ 1 := by
    by_contra hne_col
    let α : ℝ := 1 / (2 * (|w₀ 1| + 1))
    have hα_pos : 0 < α := by positivity
    let vα : E2 := (1 - α) • vec2 s₀ 1 + α • w₀
    have hvα1_pos : 0 < vα 1 := by
      have h1 : vα 1 = (1 - α) * 1 + α * w₀ 1 := by simp [vα, vec2_one]
      have h2 : α * |w₀ 1| < 1 / 2 := by
        rw [show α * |w₀ 1| = |w₀ 1| / (2 * (|w₀ 1| + 1)) by ring, div_lt_iff₀ (by positivity)]
        linarith [abs_nonneg (w₀ 1)]
      have h4 : α ≤ 1 / 2 := by
        rw [show α = 1 / (2 * (|w₀ 1| + 1)) from rfl, div_le_iff₀ (by positivity)]
        linarith [abs_nonneg (w₀ 1)]
      nlinarith [neg_abs_le (w₀ 1)]
    let tα : ℝ := vα 0 / vα 1
    have htα_ne : tα ≠ s₀ := fun heq ↦ by
      have h1 : vα 0 = s₀ * vα 1 := by linarith [(div_eq_iff hvα1_pos.ne').mp heq]
      simp only [vα, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one] at h1
      rcases mul_eq_zero.mp (show α * (w₀ 0 - s₀ * w₀ 1) = 0 by linarith) with h0 | hd
      · exact hα_pos.ne' h0
      · exact hne_col (sub_eq_zero.mp hd)
    have hqtα : q tα = q s₀ := by
      refine (hq_unique (hq_mem s₀) fun y hy ↦ ?_).symm
      have hvec_eq : vα = (vα 1) • vec2 tα 1 := by
        ext i; fin_cases i
        · simp [tα, vec2_zero, mul_div_cancel₀ _ hvα1_pos.ne']
        · simp [vec2_one]
      have hα_le1 : α ≤ 1 := by
        rw [show α = 1 / (2 * (|w₀ 1| + 1)) from rfl, div_le_one (by positivity)]
        linarith [abs_nonneg (w₀ 1)]
      have hle_vα : ⟪y - q s₀, vα⟫ ≤ 0 := by
        rw [show vα = (1 - α) • vec2 s₀ 1 + α • w₀ from rfl, inner_add_right, inner_smul_right,
          inner_smul_right]
        have h1 : ⟪y - q s₀, vec2 s₀ 1⟫ ≤ 0 := by
          rw [inner_sub_left]
          linarith [(KB.inner_le_innerSupportFun (vec2 s₀ 1)
            (by rwa [← SetLike.mem_coe, hKB])).trans_eq (hq_eq s₀).symm]
        nlinarith [hw₀_out y hy]
      rw [hvec_eq, inner_smul_right, inner_sub_left] at hle_vα; nlinarith
    exact htα_ne (huniq tα hqtα)
  have hw₀1_pos : 0 < w₀ 1 := by
    by_contra hle0; push Not at hle0
    have hw₀_neg : w₀ 1 < 0 := lt_of_le_of_ne hle0 fun h0 ↦ by
      have hw0 : w₀ = 0 := by ext i; fin_cases i <;> simp [hcol, h0]
      rw [hw0, norm_zero] at hw₀_norm; norm_num at hw₀_norm
    have hw₀_eq : w₀ = (w₀ 1) • vec2 s₀ 1 := by
      ext i; fin_cases i <;> simp [hcol, vec2_zero, vec2_one, mul_comm]
    obtain ⟨x_int, hx_int⟩ := hK_int
    let v₀ : E2 := vec2 s₀ 1
    have hconst : ∀ y ∈ K, ⟪y - q s₀, v₀⟫ = 0 := fun y hy ↦ by
      have h1 : ⟪y - q s₀, v₀⟫ ≤ 0 := by
        rw [inner_sub_left]
        linarith [(KB.inner_le_innerSupportFun v₀
          (by rwa [← SetLike.mem_coe, hKB])).trans_eq (hq_eq s₀).symm]
      have h2 : w₀ 1 * ⟪y - q s₀, v₀⟫ ≤ 0 := by
        have := hw₀_out y hy; rwa [hw₀_eq, inner_smul_right] at this
      nlinarith
    exact (linear_support_mem_frontier (vec2_ne_zero_of_one one_ne_zero) (interior_subset hx_int)
      fun y hy ↦ by
        have := hconst y hy; have := hconst x_int (interior_subset hx_int)
        rw [inner_sub_left] at *; linarith).2 hx_int
  have hsq_s₀ : 0 < Real.sqrt (1 + s₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨hcol, eq_one_div_of_mul_eq_one_left ?_⟩
  have hsq : w₀ 0 ^ 2 + w₀ 1 ^ 2 = 1 := by rw [← e2_norm_sq, hw₀_norm, one_pow]
  rw [hcol] at hsq
  have h2 : (w₀ 1 * Real.sqrt (1 + s₀ ^ 2)) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
  nlinarith [mul_pos hw₀1_pos hsq_s₀]

private lemma upper_support_le_norm_finTwo {K : Set E2} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) (hK_loc : IsLocallyLambdaConvex 1 K)
    (hp_fr : vec2 1 0 ∈ frontier K) {U₁ : Set E2} (hU₁ : U₁ ∈ 𝓝 (vec2 1 0))
    (hU₁K : U₁ ∩ K ⊆ Metric.closedBall 0 1) :
    ∀ s : ℝ, ∀ y ∈ K, ⟪y, vec2 s 1⟫ ≤ Real.sqrt (1 + s ^ 2) := by
  let KB : ConvexBody E2 := ⟨K, hK_conv, hK_cpt, hK_int.mono interior_subset⟩
  let h : ℝ → ℝ := fun s ↦ KB.innerSupportFun (vec2 s 1)
  let x : E2 → E2 := fun u ↦ Classical.choose (KB.exists_mem_inner_eq_innerSupportFun u)
  have hx_mem : ∀ u, x u ∈ K := fun u ↦
    (Classical.choose_spec (KB.exists_mem_inner_eq_innerSupportFun u)).1
  have hx_eq : ∀ u, ⟪x u, u⟫ = KB.innerSupportFun u := fun u ↦
    (Classical.choose_spec (KB.exists_mem_inner_eq_innerSupportFun u)).2
  have hx_unique : ∀ {u y : E2}, u ≠ 0 → y ∈ K → (∀ w ∈ K, ⟪w, u⟫ ≤ ⟪y, u⟫) → y = x u :=
    fun {u _} hu hy hmax ↦ strict_support_unique_finTwo hK_cpt hK_conv hK_loc hu hy (hx_mem u) hmax
      (fun w hw ↦ (KB.inner_le_innerSupportFun u hw).trans_eq (hx_eq u).symm)
  have hx_cont : ∀ u₀ : E2, u₀ ≠ 0 → ContinuousAt x u₀ := fun _ hu₀ ↦
    supportPoint_continuousAt hK_cpt rfl hx_mem hx_eq hx_unique hu₀
  let q : ℝ → E2 := fun s ↦ x (vec2 s 1)
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun s ↦
    ContinuousAt.comp (g := x) (f := fun t : ℝ ↦ vec2 t 1)
      (hx_cont (vec2 s 1) (vec2_ne_zero_of_one one_ne_zero))
      (continuous_vec2.comp (continuous_id.prodMk continuous_const)).continuousAt
  let g : ℝ → ℝ := fun s ↦ h s - Real.sqrt (1 + s ^ 2)
  let dg : ℝ → ℝ := fun s ↦ q s 0 - s / Real.sqrt (1 + s ^ 2)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (dg s) s := fun s ↦ by
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) (s / Real.sqrt (1 + s ^ 2)) s :=
      ((Real.hasDerivAt_sqrt (show 1 + s ^ 2 ≠ 0 by positivity)).comp s
        ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s))).congr_deriv (by simp; ring)
    exact (hasDerivAt_upperSupportFun (fun t ↦ hx_mem (vec2 t 1)) (fun t ↦ hx_eq (vec2 t 1))
      hq_cont s).sub hsqrt
  have hdg_cont : Continuous dg :=
    ((PiLp.continuous_apply 2 _ 0).comp hq_cont).sub
      (continuous_id.div (Real.continuous_sqrt.comp (by fun_prop))
        (fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne'))
  have hfiber_conv : ∀ {t₁ t₂ t : ℝ}, t₁ ≤ t → t ≤ t₂ → q t₁ = q t₂ → q t = q t₁ := by
    intro t₁ t₂ t ht₁ ht₂ hqeq
    by_cases h12 : t₁ = t₂
    · rw [le_antisymm (h12 ▸ ht₂) ht₁]
    · have hpos : 0 < t₂ - t₁ := sub_pos.mpr (lt_of_le_of_ne (le_trans ht₁ ht₂) h12)
      let α : ℝ := (t₂ - t) / (t₂ - t₁)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht₂) hpos.le
      have h1α0 : 0 ≤ 1 - α := sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))
      have hv_comb : vec2 t 1 = α • vec2 t₁ 1 + (1 - α) • vec2 t₂ 1 := by
        ext i; fin_cases i
        · change t = α * t₁ + (1 - α) * t₂; dsimp only [α]; field_simp [hpos.ne']; ring
        · change (1 : ℝ) = α * 1 + (1 - α) * 1; ring
      refine (hx_unique (vec2_ne_zero_of_one one_ne_zero) (hx_mem (vec2 t₁ 1)) fun w hw ↦ ?_).symm
      rw [hv_comb, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right]
      have hle1 := (KB.inner_le_innerSupportFun (vec2 t₁ 1) hw).trans_eq (hx_eq (vec2 t₁ 1)).symm
      have hle2 : ⟪w, vec2 t₂ 1⟫ ≤ ⟪q t₁, vec2 t₂ 1⟫ :=
        hqeq ▸ (KB.inner_le_innerSupportFun (vec2 t₂ 1) hw).trans_eq (hx_eq (vec2 t₂ 1)).symm
      nlinarith
  let S : Set ℝ := {s : ℝ | (∃ t < s, q t = q s) ∧ (∀ u > s, q u ≠ q s)}
  have hS_cnt : S.Countable := by
    have hex_rat : ∀ s ∈ S, ∃ r : ℚ, (r : ℝ) < s ∧ q (r : ℝ) = q s := fun s hs ↦ by
      obtain ⟨t, hts, hqt⟩ := hs.1
      obtain ⟨r, htr, hrs⟩ := exists_rat_btwn hts
      exact ⟨r, hrs, (hfiber_conv htr.le hrs.le hqt).trans hqt⟩
    choose r _ hr_eq using hex_rat
    classical
    refine Set.countable_iff_exists_injOn.mpr
      ⟨fun s ↦ if hs : s ∈ S then Encodable.encode (r s hs) else 0, fun s₁ hs₁ s₂ hs₂ heq ↦ ?_⟩
    simp only [hs₁, hs₂, ↓reduceDIte] at heq
    have hr12 := Encodable.encode_injective heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hs₁.2 s₂ hlt (by rw [← hr_eq s₂ hs₂, ← hr12, hr_eq s₁ hs₁])
    · exact hs₂.2 s₁ hgt (by rw [← hr_eq s₁ hs₁, hr12, hr_eq s₂ hs₂])
  have hdg_anti : Antitone dg := fun a b hab ↦ by
    refine antitoneOn_of_right_slope_nonpos_of_countable hdg_cont.continuousOn hS_cnt
      (fun s₀ ⟨_, hs₀S⟩ ε hε δ hδ ↦ ?_) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    by_cases hex_right : ∃ u > s₀, q u = q s₀
    · obtain ⟨u, hu_gt, hqu⟩ := hex_right
      let h' : ℝ := min (u - s₀) δ / 2
      have hh'_pos : 0 < h' := half_pos (lt_min (sub_pos.mpr hu_gt) hδ)
      have hh'_le1 : h' ≤ u - s₀ := (div_le_div_of_nonneg_right (min_le_left _ _)
        zero_le_two).trans (half_le_self (sub_pos.mpr hu_gt).le)
      have hh'_le2 : h' < δ := (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_lt
        (half_lt_self hδ)
      have hq_eq' : q (s₀ + h') = q s₀ := hfiber_conv (by linarith) (by linarith) hqu.symm
      refine ⟨h', ⟨hh'_pos, hh'_le2⟩, ?_⟩
      dsimp only [dg]; rw [hq_eq']
      nlinarith [div_sqrt_one_add_sq_strictMono (show s₀ < s₀ + h' by linarith)]
    · push Not at hex_right
      have huniq_q : ∀ t : ℝ, q t = q s₀ → t = s₀ := fun t hqt ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hs₀S ⟨⟨t, hlt, hqt⟩, fun u hu ↦ hex_right u hu⟩
        · exact hex_right t hgt hqt
      have hq₀_fr : q s₀ ∈ frontier K :=
        linear_support_mem_frontier (vec2_ne_zero_of_one one_ne_zero) (hx_mem (vec2 s₀ 1))
          fun y hy ↦ (KB.inner_le_innerSupportFun (vec2 s₀ 1) hy).trans_eq (hx_eq (vec2 s₀ 1)).symm
      obtain ⟨z₀, U₀, hU₀, hqz₀, hU₀fr⟩ := hK_loc (q s₀) hq₀_fr
      obtain ⟨V₀, hV₀, hV₀K⟩ := (isLocallyLambdaConvex_iff_local_body (by norm_num) zero_lt_one
        hK_cpt.isClosed hK_conv hq₀_fr hqz₀).mp ⟨U₀, hU₀, hU₀fr⟩
      let w₀ : E2 := q s₀ - z₀
      have hw₀_norm : ‖w₀‖ = 1 := by simpa [w₀, Metric.mem_sphere, dist_eq_norm] using hqz₀
      have hw₀_out : ∀ y ∈ K, ⟪y - q s₀, w₀⟫ ≤ 0 := fun y hy ↦
        inner_le_zero_of_local_ball hK_conv (hx_mem (vec2 s₀ 1)) (one_div_pos.mpr zero_lt_one)
          hqz₀ hV₀ hV₀K hy
      obtain ⟨hw₀_col, hw₀1_eq⟩ := smooth_normal_eq_vec2 hK_int rfl
        (fun t ↦ hx_mem (vec2 t 1)) (fun t ↦ hx_eq (vec2 t 1))
        (fun hy hm ↦ hx_unique (vec2_ne_zero_of_one one_ne_zero) hy hm)
        huniq_q hw₀_norm hw₀_out
      have hz₀_inner : ∀ s : ℝ, ⟪z₀, vec2 s 1⟫ = g s₀ + dg s₀ * (s - s₀) := fun s ↦ by
        have hsq_s₀ : 0 < Real.sqrt (1 + s₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hz0 : z₀ 0 = q s₀ 0 - s₀ / Real.sqrt (1 + s₀ ^ 2) := by
          have h1 : w₀ 0 = q s₀ 0 - z₀ 0 := rfl
          rw [hw₀_col, hw₀1_eq, mul_one_div] at h1; linarith
        have hz1 : z₀ 1 = q s₀ 1 - 1 / Real.sqrt (1 + s₀ ^ 2) := by
          have h1 : w₀ 1 = q s₀ 1 - z₀ 1 := rfl; rw [hw₀1_eq] at h1; linarith
        have hhs₀ : h s₀ = q s₀ 0 * s₀ + q s₀ 1 := by
          have := hx_eq (vec2 s₀ 1); rw [inner_vec2, mul_one] at this; exact this.symm
        rw [inner_vec2, hz0, hz1]; dsimp only [g, dg]; rw [hhs₀]
        have hsq := Real.sq_sqrt (show 0 ≤ 1 + s₀ ^ 2 by positivity)
        field_simp [hsq_s₀.ne']; nlinarith
      obtain ⟨η, hη, hη_sub⟩ := Metric.eventually_nhds_iff.mp (hq_cont.continuousAt.eventually hV₀)
      let r : ℝ := min η δ / 2
      have hr_pos : 0 < r := half_pos (lt_min hη hδ)
      have hr_ltη : r < η :=
        (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two).trans_lt (half_lt_self hη)
      have hr_ltδ : r < δ :=
        (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_lt (half_lt_self hδ)
      have hgr_le : g (s₀ + r) ≤ g s₀ + dg s₀ * r := by
        have hqr_B : ‖q (s₀ + r) - z₀‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hV₀K ⟨hη_sub (by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]; exact hr_ltη),
            hx_mem (vec2 (s₀ + r) 1)⟩
        have hcs := real_inner_le_norm (q (s₀ + r) - z₀) (vec2 (s₀ + r) 1)
        rw [inner_sub_left, norm_vec2, one_pow, add_comm ((s₀ + r) ^ 2) 1] at hcs
        have hle_norm : ‖q (s₀ + r) - z₀‖ * Real.sqrt (1 + (s₀ + r) ^ 2) ≤
            Real.sqrt (1 + (s₀ + r) ^ 2) := mul_le_of_le_one_left (Real.sqrt_nonneg _) hqr_B
        have hlin := hz₀_inner (s₀ + r); rw [add_sub_cancel_left] at hlin
        have hhsr : h (s₀ + r) = ⟪q (s₀ + r), vec2 (s₀ + r) 1⟫ := (hx_eq (vec2 (s₀ + r) 1)).symm
        dsimp only [g]; linarith
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g dg (show s₀ < s₀ + r by linarith)
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
      have hdg_le : dg c ≤ dg s₀ := by
        rw [hc_eq, add_sub_cancel_left, div_le_iff₀ hr_pos]; linarith
      refine ⟨c - s₀, ⟨sub_pos.mpr hc_mem.1, by linarith [hc_mem.2]⟩, ?_⟩
      rw [add_sub_cancel]; nlinarith [sub_pos.mpr hc_mem.1]
  have hx_e1 : x (vec2 1 0) = vec2 1 0 := by
    have hpK : vec2 1 0 ∈ K := frontier_subset_iff_isClosed.mpr hK_cpt.isClosed hp_fr
    have hpsph : vec2 1 0 ∈ Metric.sphere (0 : E2) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_vec2]; norm_num
    refine (hx_unique (fun h ↦ by simpa [vec2] using congr_fun (congr_arg WithLp.ofLp h) 0) hpK
      fun y hy ↦ ?_).symm
    have hle := inner_le_zero_of_local_ball hK_conv hpK zero_lt_one hpsph hU₁ hU₁K hy
    rw [sub_zero, inner_sub_left] at hle; linarith
  have hq_tend_e1 : Tendsto q atTop (𝓝 (vec2 1 0)) := by
    have hxtend : Tendsto (fun s : ℝ ↦ x (vec2 1 (1 / s))) atTop (𝓝 (vec2 1 0)) := by
      rw [← hx_e1]
      exact (hx_cont (vec2 1 0)
        (fun h ↦ by simpa [vec2] using congr_fun (congr_arg WithLp.ofLp h) 0)).tendsto.comp
        ((continuous_vec2.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp
          (tendsto_const_nhds.div_atTop tendsto_id))
    refine hxtend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hscale : vec2 s 1 = s • vec2 1 (1 / s) := by
      ext i; fin_cases i <;> simp [vec2, mul_inv_cancel₀ hs.ne']
    refine hx_unique (vec2_ne_zero_of_one one_ne_zero) (hx_mem (vec2 1 (1 / s))) fun w hw ↦ ?_
    rw [hscale, inner_smul_right, inner_smul_right]
    exact mul_le_mul_of_nonneg_left
      ((KB.inner_le_innerSupportFun (vec2 1 (1 / s)) hw).trans_eq (hx_eq (vec2 1 (1 / s))).symm)
      hs.le
  have hdg_tend : Tendsto dg atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ q s 0) atTop (𝓝 1) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto).comp hq_tend_e1
    have h2 : Tendsto (fun s : ℝ ↦ s / Real.sqrt (1 + s ^ 2)) atTop (𝓝 1) := by
      have hsq : Tendsto (fun s : ℝ ↦ (Real.sqrt (1 / s ^ 2 + 1))⁻¹) atTop (𝓝 1) := by
        have hinv2 : Tendsto (fun s : ℝ ↦ (1 : ℝ) / s ^ 2 + 1) atTop (𝓝 (0 + 1)) :=
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).add tendsto_const_nhds
        simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hinv2).inv₀ (by norm_num)
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have h3 : 1 + s ^ 2 = s ^ 2 * (1 / s ^ 2 + 1) := by field_simp [hs.ne']
      rw [h3, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
      field_simp [hs.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 / s ^ 2 + 1)).ne']
    simpa using h1.sub h2
  have hg_mono : Monotone g := monotone_of_deriv_nonneg (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv ▸ le_of_tendsto_of_tendsto hdg_tend tendsto_const_nhds
      (by filter_upwards [eventually_ge_atTop s] with t ht; exact hdg_anti ht))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (show ∀ᶠ s in atTop, g s ≤ 0 by
    filter_upwards [hq_tend_e1.eventually hU₁] with s hsU
    have hq_B : ‖q s‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hU₁K ⟨hsU, hx_mem (vec2 s 1)⟩
    have hcs := real_inner_le_norm (q s) (vec2 s 1)
    rw [hx_eq (vec2 s 1), norm_vec2, one_pow, add_comm] at hcs
    dsimp only [g, h]; nlinarith [Real.sqrt_nonneg (1 + s ^ 2)])
  intro s y hy
  have hgs : g s ≤ 0 := (hg_mono (le_max_left s M)).trans (hM (max s M) (le_max_right s M))
  dsimp only [g] at hgs; linarith [KB.inner_le_innerSupportFun (vec2 s 1) hy]

private lemma isLocallyLambdaConvex_image_sim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam c : ℝ} (hc : 0 < c) {K : Set E} (hloc : IsLocallyLambdaConvex lam K)
    (f : E ≃ₗᵢ[ℝ] E) (z : E) :
    IsLocallyLambdaConvex (lam / c) ((fun y ↦ f (c • (y - z))) '' K) := by
  let Φ : E ≃ₜ E :=
    { toFun := fun y ↦ f (c • (y - z)), invFun := fun w ↦ z + c⁻¹ • f.symm w
      left_inv := fun y ↦ by simp [smul_smul, inv_mul_cancel₀ hc.ne']
      right_inv := fun w ↦ by simp [smul_smul, mul_inv_cancel₀ hc.ne']
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hdist : ∀ a b : E, dist (Φ a) (Φ b) = c * dist a b := fun a b ↦ by
    change dist (f (c • (a - z))) (f (c • (b - z))) = c * dist a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, f.norm_map, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_of_nonneg hc.le]
  intro p' hp'
  rw [show (fun y ↦ f (c • (y - z))) '' K = Φ '' K from rfl, ← Φ.image_frontier] at hp'
  obtain ⟨p, hp_fr, rfl⟩ := hp'
  obtain ⟨w, U, hU, hpw, hUfr⟩ := hloc p hp_fr
  refine ⟨Φ w, Φ '' U, Φ.isOpenMap.image_mem_nhds hU, ?_, ?_⟩
  · rw [Metric.mem_sphere, hdist, Metric.mem_sphere.mp hpw]; field_simp [hc.ne']
  · rintro _ ⟨⟨u, huU, rfl⟩, hu_fr⟩
    rw [show (fun y ↦ f (c • (y - z))) '' K = Φ '' K from rfl, ← Φ.image_frontier] at hu_fr
    obtain ⟨u', hu'_fr, hu_eq⟩ := hu_fr
    rcases Φ.injective hu_eq with rfl
    rw [Metric.mem_closedBall, hdist, show 1 / (lam / c) = c * (1 / lam) by field_simp [hc.ne']]
    exact mul_le_mul_of_nonneg_left (hUfr ⟨huU, hu'_fr⟩) hc.le

private lemma subset_closedBall_zero_one_finTwo {K : Set E2} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) (hK_loc : IsLocallyLambdaConvex 1 K)
    (hp_fr : vec2 1 0 ∈ frontier K) {U₁ : Set E2} (hU₁ : U₁ ∈ 𝓝 (vec2 1 0))
    (hU₁K : U₁ ∩ K ⊆ Metric.closedBall 0 1) :
    K ⊆ Metric.closedBall 0 1 := by
  have hupper := upper_support_le_norm_finTwo hK_cpt hK_conv hK_int hK_loc hp_fr hU₁ hU₁K
  have hK'_int : (interior (reflY '' K)).Nonempty := by
    change (interior (reflY.toHomeomorph '' K)).Nonempty
    rw [← reflY.toHomeomorph.image_interior]; exact hK_int.image reflY
  have hK'_loc : IsLocallyLambdaConvex 1 (reflY '' K) := by
    simpa using isLocallyLambdaConvex_image_sim zero_lt_one hK_loc reflY 0
  have hrefl_e1 : reflY (vec2 1 0) = vec2 1 0 := by ext i; fin_cases i <;> simp [reflY, vec2]
  have hp'_fr : vec2 1 0 ∈ frontier (reflY '' K) := by
    change vec2 1 0 ∈ frontier (reflY.toHomeomorph '' K)
    rw [← reflY.toHomeomorph.image_frontier]; exact ⟨vec2 1 0, hp_fr, hrefl_e1⟩
  have hU₁' : reflY '' U₁ ∈ 𝓝 (vec2 1 0) :=
    hrefl_e1 ▸ reflY.toHomeomorph.isOpenMap.image_mem_nhds hU₁
  have hU₁'K : (reflY '' U₁) ∩ (reflY '' K) ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨⟨u, huU, rfl⟩, ⟨v, hvK, hvu⟩⟩
    rcases reflY.injective hvu with rfl
    have huB : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hU₁K ⟨huU, hvK⟩
    simpa [Metric.mem_closedBall, dist_zero_right, reflY.norm_map] using huB
  have hlower := upper_support_le_norm_finTwo (hK_cpt.image reflY.continuous)
    (hK_conv.linear_image reflY.toLinearMap) hK'_int hK'_loc hp'_fr hU₁' hU₁'K
  have hall_pos : ∀ {S : Set E2}, (∀ s : ℝ, ∀ y ∈ S, ⟪y, vec2 s 1⟫ ≤ Real.sqrt (1 + s ^ 2)) →
      ∀ u : E2, 0 < u 1 → ∀ y ∈ S, ⟪y, u⟫ ≤ ‖u‖ := fun hsup u hu1 y hy ↦ by
    have hu_eq : u = (u 1) • vec2 (u 0 / u 1) 1 := by
      ext i; fin_cases i
      · simp [vec2_zero, mul_div_cancel₀ _ hu1.ne']
      · simp [vec2_one]
    rw [hu_eq, inner_smul_right, norm_smul, Real.norm_of_nonneg hu1.le, norm_vec2, one_pow,
      add_comm]
    exact mul_le_mul_of_nonneg_left (hsup (u 0 / u 1) y hy) hu1.le
  have hall : ∀ u : E2, ∀ y ∈ K, ⟪y, u⟫ ≤ ‖u‖ := fun u y hy ↦ by
    rcases lt_trichotomy (u 1) 0 with hneg | hzero | hpos
    · have h2 := hall_pos hlower (reflY u) (by change 0 < -u 1; linarith) (reflY y) ⟨y, hy, rfl⟩
      rwa [reflY.inner_map_map, reflY.norm_map] at h2
    · have htend_u : Tendsto (fun k : ℕ ↦ vec2 (u 0) (1 / ((k : ℝ) + 1))) atTop (𝓝 u) := by
        have hu_eq : vec2 (u 0) 0 = u := by
          ext i; fin_cases i <;> simp [vec2_zero, vec2_one, hzero]
        rw [← hu_eq]
        exact (continuous_vec2.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto
          |>.comp tendsto_one_div_add_atTop_nhds_zero_nat
      exact le_of_tendsto_of_tendsto (tendsto_const_nhds.inner htend_u) htend_u.norm
        (Eventually.of_forall fun k ↦
          hall_pos hupper _ (by change 0 < 1 / ((k : ℝ) + 1); positivity) y hy)
    · exact hall_pos hupper u hpos y hy
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := hall y y hy; rw [real_inner_self_eq_norm_sq] at h1; nlinarith [norm_nonneg y]

private lemma subset_closedBall_of_isLocallyLambdaConvex_finTwo {lam : ℝ} (hlam : 0 < lam)
    {K : Set E2} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    (hK_loc : IsLocallyLambdaConvex lam K) {p z : E2} (hp : p ∈ frontier K)
    (hpz : p ∈ Metric.sphere z (1 / lam)) {U : Set E2} (hU : U ∈ 𝓝 p)
    (hUK : U ∩ K ⊆ Metric.closedBall z (1 / lam)) :
    K ⊆ Metric.closedBall z (1 / lam) := by
  let e : E2 := lam • (p - z)
  have he : ‖e‖ = 1 := by
    have hpz' : ‖p - z‖ = 1 / lam := by rw [Metric.mem_sphere, dist_eq_norm] at hpz; exact hpz
    rw [norm_smul, Real.norm_of_nonneg hlam.le, hpz', mul_one_div_cancel hlam.ne']
  let R := rotToE1 e he
  let Φ : E2 ≃ₜ E2 :=
    { toFun := fun y ↦ R (lam • (y - z)), invFun := fun w ↦ z + lam⁻¹ • R.symm w
      left_inv := fun y ↦ by simp [smul_smul, inv_mul_cancel₀ hlam.ne']
      right_inv := fun w ↦ by simp [smul_smul, mul_inv_cancel₀ hlam.ne']
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hΦp : Φ p = vec2 1 0 := rotToE1_self e he
  have hΦnorm : ∀ y : E2, ‖Φ y‖ = lam * dist y z := fun y ↦ by
    change ‖R (lam • (y - z))‖ = lam * dist y z
    rw [R.norm_map, norm_smul, Real.norm_of_nonneg hlam.le, dist_eq_norm]
  have hK'_conv : Convex ℝ (Φ '' K) := by
    have h1 : Convex ℝ ((fun y ↦ y - z) '' K) := by
      have : (fun y ↦ y - z) '' K = (fun y ↦ -z + y) '' K := by congr 1; ext y; abel_nf
      rw [this]; exact hK_conv.translate (-z)
    simpa [Φ, image_image] using h1.linear_image (R.toLinearMap.comp (LinearMap.lsmul ℝ E2 lam))
  have hK'_sub := subset_closedBall_zero_one_finTwo (hK_cpt.image Φ.continuous) hK'_conv
    (by rw [← Φ.image_interior]; exact hK_int.image Φ)
    (by have h1 := isLocallyLambdaConvex_image_sim hlam hK_loc R z; rwa [div_self hlam.ne'] at h1)
    (by rw [← Φ.image_frontier, ← hΦp]; exact ⟨p, hp, rfl⟩)
    (by rw [← hΦp]; exact Φ.isOpenMap.image_mem_nhds hU)
    (by
      rintro _ ⟨⟨u, huU, rfl⟩, ⟨v, hvK, hvu⟩⟩
      rcases Φ.injective hvu with rfl
      rw [Metric.mem_closedBall, dist_zero_right, hΦnorm]
      exact (mul_le_mul_of_nonneg_left (hUK ⟨huU, hvK⟩) hlam.le).trans_eq
        (mul_one_div_cancel hlam.ne'))
  intro y hy
  have hle : ‖Φ y‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hK'_sub ⟨y, hy, rfl⟩
  rw [hΦnorm] at hle; rw [Metric.mem_closedBall, le_div_iff₀' hlam]; exact hle

end PlanarBlaschke

/-! ### Higher-dimensional slice reduction and Euclidean Blaschke rolling theorem -/

section EuclideanBlaschke

/-- **Euclidean Blaschke Rolling Theorem (supporting-ball form)**: if $K \subseteq \mathbb{R}^n$
($n \ge 2$) is a compact convex body with nonempty interior that is locally $\lambda$-convex
($\lambda > 0$), then every locally supporting closed ball $B(z, 1 / \lambda)$ at a boundary point
$p \in \partial K$ contains all of $K$. -/
theorem subset_closedBall_of_isLocallyLambdaConvex {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_int : (interior K).Nonempty) (hK_loc : IsLocallyLambdaConvex lam K)
    {p z : EuclideanSpace ℝ (Fin n)} (hp : p ∈ frontier K)
    (hpz : p ∈ Metric.sphere z (1 / lam)) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 p)
    (hUK : U ∩ K ⊆ Metric.closedBall z (1 / lam)) :
    K ⊆ Metric.closedBall z (1 / lam) := by
  set R : ℝ := 1 / lam
  have hR : 0 < R := one_div_pos.mpr hlam
  rw [show K = closure (interior K) by
    rw [hK_conv.closure_interior_eq_closure_of_nonempty_interior hK_int,
      hK_cpt.isClosed.closure_eq]]
  refine closure_minimal (fun x hx_int ↦ ?_) Metric.isClosed_closedBall
  have hpz_norm : ‖p - z‖ = R := by rw [Metric.mem_sphere, dist_eq_norm] at hpz; exact hpz
  obtain ⟨e₁, he₁_norm, hp_eq⟩ : ∃ e₁ : EuclideanSpace ℝ (Fin n), ‖e₁‖ = 1 ∧ p = z + R • e₁ :=
    ⟨R⁻¹ • (p - z), by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hpz_norm, inv_mul_cancel₀ hR.ne'],
      by simp [smul_smul, mul_inv_cancel₀ hR.ne']⟩
  let w : EuclideanSpace ℝ (Fin n) := (x - z) - ⟪x - z, e₁⟫ • e₁
  have hwe₁ : ⟪w, e₁⟫ = 0 := by simp [w, inner_sub_left, inner_smul_left, he₁_norm]
  obtain ⟨e₂, he₂_norm, he₁e₂, x', hx'_eq⟩ :
      ∃ e₂ : EuclideanSpace ℝ (Fin n), ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
        ∃ x' : E2, z + x' 0 • e₁ + x' 1 • e₂ = x := by
    by_cases hw : w = 0
    · obtain ⟨e₂, he₂, he₂e₁⟩ := exists_unit_orth_euclidean hn e₁
      refine ⟨e₂, he₂, by rwa [real_inner_comm], vec2 ⟪x - z, e₁⟫ 0, ?_⟩
      simp only [vec2_zero, vec2_one, zero_smul, add_zero, ← sub_eq_zero.mp hw]; abel
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      refine ⟨‖w‖⁻¹ • w, by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne'],
        by rw [inner_smul_right, real_inner_comm, hwe₁, mul_zero],
        vec2 ⟪x - z, e₁⟫ ‖w‖, ?_⟩
      simp only [vec2_zero, vec2_one, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      rw [add_assoc, show ⟪x - z, e₁⟫ • e₁ + w = x - z by simp [w]]; abel
  let ι : E2 → EuclideanSpace ℝ (Fin n) := fun u ↦ z + u 0 • e₁ + u 1 • e₂
  have hι_iso : Isometry ι := Isometry.of_dist_eq fun u v ↦ by
    have hsq1 : ‖ι u - ι v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
      rw [show ι u - ι v = (u 0 - v 0) • e₁ + (u 1 - v 1) • e₂ by simp only [ι]; module,
        norm_orthonormal_comb_sq he₁_norm he₂_norm he₁e₂]
    have hsq2 : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by rw [e2_norm_sq]; rfl
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq1.trans hsq2.symm)
  have hι_zero : ι 0 = z := by simp [ι]
  have hι_p' : ι (vec2 R 0) = p := by simp [ι, vec2_zero, vec2_one, hp_eq]
  let K₂ : Set E2 := ι ⁻¹' K
  have hK₂_closed : IsClosed K₂ := hK_cpt.isClosed.preimage hι_iso.continuous
  have hK₂_cpt : IsCompact K₂ := Metric.isCompact_of_isClosed_isBounded hK₂_closed (by
    obtain ⟨C, hC⟩ := hK_cpt.isBounded.subset_closedBall z
    exact (Metric.isBounded_closedBall (x := (0 : E2)) (r := C)).subset fun u hu ↦ by
      rw [Metric.mem_closedBall, ← hι_iso.dist_eq, hι_zero]; exact hC hu)
  have hK₂_conv : Convex ℝ K₂ := fun u hu v hv a b ha hb hab ↦ by
    have hcomb : ι (a • u + b • v) = a • ι u + b • ι v := by
      have hz : z = a • z + b • z := by rw [← add_smul, hab, one_smul]
      change z + (a * u 0 + b * v 0) • e₁ + (a * u 1 + b * v 1) • e₂ =
        a • (z + u 0 • e₁ + u 1 • e₂) + b • (z + v 0 • e₁ + v 1 • e₂)
      conv_lhs => rw [hz]
      module
    change ι (a • u + b • v) ∈ K; rw [hcomb]; exact hK_conv hu hv ha hb hab
  have hx'_int : x' ∈ interior K₂ :=
    interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage hι_iso.continuous)
      (by simp only [mem_preimage, ι, hx'_eq]; exact hx_int)
  have hp'_fr : vec2 R 0 ∈ frontier K₂ := by
    refine ⟨subset_closure (by
      change ι (vec2 R 0) ∈ K; rw [hι_p']
      exact frontier_subset_iff_isClosed.mpr hK_cpt.isClosed hp), fun hint ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    let u : E2 := vec2 (R + δ) 0
    have hdu : dist u (vec2 R 0) = δ := by
      rw [dist_eq_norm, show u - vec2 R 0 = vec2 δ 0 by ext i; fin_cases i <;> simp [u, vec2],
        norm_vec2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hδ_pos.le]
    have hιuB : dist (ι u) z ≤ R := hUK
      ⟨hball₂ (by
        rw [Metric.mem_ball, ← hι_p', hι_iso.dist_eq, hdu]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
          (half_lt_self hδ₂)),
       hball₁ (by
        rw [Metric.mem_ball, hdu]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
          (half_lt_self hδ₁))⟩
    rw [← hι_zero, hι_iso.dist_eq, dist_zero_right, norm_vec2, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (by linarith)] at hιuB
    linarith
  have hK₂_loc : IsLocallyLambdaConvex lam K₂ := by
    intro q' hq'_fr
    have hq_fr : ι q' ∈ frontier K :=
      ⟨subset_closure (frontier_subset_iff_isClosed.mpr hK₂_closed hq'_fr), fun hint ↦
        hq'_fr.2 (interior_maximal (preimage_mono interior_subset)
          (isOpen_interior.preimage hι_iso.continuous) hint)⟩
    obtain ⟨z_q, U_q, hU_q, hqz_q, hU_qfr⟩ := hK_loc (ι q') hq_fr
    obtain ⟨V_q, hV_q, hV_qK⟩ := (isLocallyLambdaConvex_iff_local_body hn hlam hK_cpt.isClosed
      hK_conv hq_fr hqz_q).mp ⟨U_q, hU_q, hU_qfr⟩
    let c' : E2 := vec2 ⟪z_q - z, e₁⟫ ⟪z_q - z, e₂⟫
    let w_perp : EuclideanSpace ℝ (Fin n) := z_q - ι c'
    have hwp1 : ⟪w_perp, e₁⟫ = 0 := by
      rw [show w_perp = (z_q - z) - (c' 0 • e₁ + c' 1 • e₂) by simp only [w_perp, ι]; abel,
        inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, he₁_norm, real_inner_comm e₁ e₂, he₁e₂]; simp [c', vec2_zero]
    have hwp2 : ⟪w_perp, e₂⟫ = 0 := by
      rw [show w_perp = (z_q - z) - (c' 0 • e₁ + c' 1 • e₂) by simp only [w_perp, ι]; abel,
        inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, he₂_norm, he₁e₂]; simp [c', vec2_one]
    have hpyth_q : ∀ u : E2, dist (ι u) z_q ^ 2 = dist u c' ^ 2 + ‖w_perp‖ ^ 2 := fun u ↦ by
      have horth : ⟪ι u - ι c', w_perp⟫ = 0 := by
        rw [show ι u - ι c' = (u 0 - c' 0) • e₁ + (u 1 - c' 1) • e₂ by simp only [ι]; module,
          inner_add_left, inner_smul_left, inner_smul_left, real_inner_comm w_perp e₁,
          real_inner_comm w_perp e₂, hwp1, hwp2]; ring
      rw [dist_eq_norm, show ι u - z_q = (ι u - ι c') - w_perp by simp only [w_perp]; abel,
        norm_sub_sq_real, horth, ← dist_eq_norm, hι_iso.dist_eq]; ring
    have hq_sq : dist q' c' ^ 2 + ‖w_perp‖ ^ 2 = R ^ 2 := by
      rw [← hpyth_q q', Metric.mem_sphere.mp hqz_q]
    set r : ℝ := dist q' c'
    have hr_le : r ≤ R := by nlinarith [dist_nonneg (x := q') (y := c'), sq_nonneg ‖w_perp‖]
    have hV'_nhds : ι ⁻¹' V_q ∈ 𝓝 q' := hι_iso.continuous.continuousAt.preimage_mem_nhds hV_q
    have huc'_bound : ∀ u, u ∈ ι ⁻¹' V_q ∩ frontier K₂ → dist u c' ≤ r := fun u ⟨huV, hufr⟩ ↦ by
      have huB : dist (ι u) z_q ≤ R :=
        hV_qK ⟨huV, frontier_subset_iff_isClosed.mpr hK₂_closed hufr⟩
      have h1 : dist u c' ^ 2 + ‖w_perp‖ ^ 2 ≤ R ^ 2 := by
        rw [← hpyth_q u]; nlinarith [dist_nonneg (x := ι u) (y := z_q)]
      nlinarith [dist_nonneg (x := u) (y := c'), dist_nonneg (x := q') (y := c')]
    by_cases hr0 : r = 0
    · refine ⟨q' + vec2 R 0, ι ⁻¹' V_q, hV'_nhds, ?_, fun u hu ↦ ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_vec2,
          zero_pow two_ne_zero, add_zero, Real.sqrt_sq hR.le]
      · have huc' : u = c' := dist_eq_zero.mp (le_antisymm ((huc'_bound u hu).trans_eq hr0)
          dist_nonneg)
        rw [huc'.trans (dist_eq_zero.mp hr0).symm, Metric.mem_closedBall, dist_eq_norm,
          sub_add_cancel_left, norm_neg, norm_vec2, zero_pow two_ne_zero, add_zero,
          Real.sqrt_sq hR.le]
    · have hr_pos : 0 < r := lt_of_le_of_ne dist_nonneg (Ne.symm hr0)
      let z₂ : E2 := q' + (R / r) • (c' - q')
      refine ⟨z₂, ι ⁻¹' V_q, hV'_nhds, ?_, fun u hu ↦ ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm,
          show q' - z₂ = -((R / r) • (c' - q')) by simp only [z₂]; module,
          norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm,
          div_mul_cancel₀ _ hr_pos.ne']
      · have hc'z₂ : dist c' z₂ = R - r := by
          rw [dist_eq_norm, show c' - z₂ = -(((R - r) / r) • (c' - q')) by
              simp only [z₂, sub_div, div_self hr_pos.ne']; module,
            norm_neg, norm_smul,
            Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hr_le) hr_pos.le),
            ← dist_eq_norm, dist_comm, div_mul_cancel₀ _ hr_pos.ne']
        rw [Metric.mem_closedBall]; linarith [dist_triangle u c' z₂, huc'_bound u hu]
  have hK₂_sub := subset_closedBall_of_isLocallyLambdaConvex_finTwo hlam hK₂_cpt hK₂_conv
    ⟨x', hx'_int⟩ hK₂_loc hp'_fr
    (by rw [Metric.mem_sphere, dist_zero_right, norm_vec2, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq hR.le])
    (hι_iso.continuous.continuousAt.preimage_mem_nhds (by rwa [hι_p']))
    (fun u ⟨(huU : ι u ∈ U), huK₂⟩ ↦ by
      have := hUK ⟨huU, huK₂⟩; rwa [Metric.mem_closedBall, ← hι_zero, hι_iso.dist_eq] at this)
  have hx'_B : dist x' 0 ≤ R := hK₂_sub (interior_subset hx'_int)
  have hι_x' : ι x' = x := hx'_eq
  rw [Metric.mem_closedBall, ← hι_x', ← hι_zero, hι_iso.dist_eq]; exact hx'_B

/-- **Euclidean Blaschke Rolling Theorem**: every compact locally $\lambda$-convex body
$K \subseteq \mathbb{R}^n$ ($n \ge 2$, $\lambda > 0$) with nonempty interior is globally
$\lambda$-convex. -/
theorem blaschke_rolling_euclidean {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_int : (interior K).Nonempty) (hK_loc : IsLocallyLambdaConvex lam K) :
    IsGloballyLambdaConvex lam K := fun p hp ↦ by
  obtain ⟨z, U, hU, hpz, hUfr⟩ := hK_loc p hp
  obtain ⟨V, hV, hVK⟩ := (isLocallyLambdaConvex_iff_local_body hn hlam hK_cpt.isClosed hK_conv
    hp hpz).mp ⟨U, hU, hUfr⟩
  exact ⟨z, hpz, subset_closedBall_of_isLocallyLambdaConvex hn hlam hK_cpt hK_conv hK_int hK_loc
    hp hpz hV hVK⟩

/-- For a compact convex body $K \subseteq \mathbb{R}^n$ ($n \ge 2$) with nonempty interior and
$\lambda > 0$, local $\lambda$-convexity and global $\lambda$-convexity are equivalent. -/
theorem isLocallyLambdaConvex_iff_isGloballyLambdaConvex {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {K : Set (EuclideanSpace ℝ (Fin n))} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty) :
    IsLocallyLambdaConvex lam K ↔ IsGloballyLambdaConvex lam K :=
  ⟨blaschke_rolling_euclidean hn hlam hK_cpt hK_conv hK_int,
    IsGloballyLambdaConvex.isLocallyLambdaConvex hK_cpt.isClosed⟩

end EuclideanBlaschke

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Every closed ball of radius $1 / \lambda$ ($\lambda > 0$) in a real normed space is globally
$\lambda$-convex. -/
theorem isGloballyLambdaConvex_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {lam : ℝ} (hlam : 0 < lam) :
    IsGloballyLambdaConvex lam (Metric.closedBall c (1 / lam)) := fun p hp ↦
  ⟨c, by rwa [frontier_closedBall c (one_div_pos.mpr hlam).ne'] at hp, Subset.rfl⟩

/-- Every closed ball of radius $1 / \lambda$ ($\lambda > 0$) in a real normed space is locally
$\lambda$-convex. -/
theorem isLocallyLambdaConvex_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {lam : ℝ} (hlam : 0 < lam) :
    IsLocallyLambdaConvex lam (Metric.closedBall c (1 / lam)) :=
  (isGloballyLambdaConvex_closedBall c hlam).isLocallyLambdaConvex Metric.isClosed_closedBall

/-- In $\mathbb{R}^2$, the closed ball of radius $2 / \lambda$ ($\lambda > 0$) is not locally
$\lambda$-convex. -/
theorem not_isLocallyLambdaConvex_closedBall_two_div {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsLocallyLambdaConvex lam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 / lam)) := by
  intro hloc
  set R₂ : ℝ := 2 / lam
  have hR₂ : 0 < R₂ := div_pos two_pos hlam
  have hglob := blaschke_rolling_euclidean (by norm_num) hlam
    (isCompact_closedBall (0 : E2) R₂) (convex_closedBall 0 R₂)
    ⟨0, by rw [interior_closedBall 0 hR₂.ne']; exact Metric.mem_ball_self hR₂⟩ hloc
  let p : E2 := vec2 R₂ 0
  have hp_norm : ‖p‖ = R₂ := by
    rw [norm_vec2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hR₂.le]
  obtain ⟨z, _, hsub⟩ := hglob p (by
    rw [frontier_closedBall 0 hR₂.ne', Metric.mem_sphere, dist_zero_right]; exact hp_norm)
  have h1 : dist p z ≤ 1 / lam := hsub (by rw [Metric.mem_closedBall, dist_zero_right, hp_norm])
  have h2 : dist (-p) z ≤ 1 / lam :=
    hsub (by rw [Metric.mem_closedBall, dist_zero_right, norm_neg, hp_norm])
  have h3 : dist p (-p) = 2 * R₂ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul, Real.norm_of_nonneg two_pos.le,
      hp_norm]
  have htri : dist p (-p) ≤ dist p z + dist (-p) z := by
    rw [dist_comm (-p) z]; exact dist_triangle p z (-p)
  have h4 : 2 * R₂ = 4 * (1 / lam) := by simp only [R₂]; ring
  linarith [one_div_pos.mpr hlam]

/-- Any intersection of two closed balls of radius $1 / \lambda$ ($\lambda > 0$) in $\mathbb{R}^2$
is globally $\lambda$-convex. -/
theorem isGloballyLambdaConvex_lens_finTwo {lam : ℝ} (hlam : 0 < lam)
    (a : EuclideanSpace ℝ (Fin 2)) :
    IsGloballyLambdaConvex lam
      (Metric.closedBall (-a) (1 / lam) ∩ Metric.closedBall a (1 / lam)) := by
  set R : ℝ := 1 / lam
  have hR : 0 < R := one_div_pos.mpr hlam
  intro p hp
  have hpL : p ∈ Metric.closedBall (-a) R ∩ Metric.closedBall a R :=
    frontier_subset_iff_isClosed.mpr
      (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall) hp
  by_cases h1 : dist p (-a) = R
  · exact ⟨-a, by rw [Metric.mem_sphere]; exact h1, inter_subset_left⟩
  · by_cases h2 : dist p a = R
    · exact ⟨a, by rw [Metric.mem_sphere]; exact h2, inter_subset_right⟩
    · exfalso
      exact hp.2 (by
        rw [interior_inter, interior_closedBall (-a) hR.ne', interior_closedBall a hR.ne']
        exact ⟨lt_of_le_of_ne hpL.1 h1, lt_of_le_of_ne hpL.2 h2⟩)

/-- Any two-dimensional $\lambda$-convex lens $B(-a, 1 / \lambda) \cap B(a, 1 / \lambda)$
($\lambda > 0$) is locally $\lambda$-convex. -/
theorem isLocallyLambdaConvex_lens_finTwo {lam : ℝ} (hlam : 0 < lam)
    (a : EuclideanSpace ℝ (Fin 2)) :
    IsLocallyLambdaConvex lam
      (Metric.closedBall (-a) (1 / lam) ∩ Metric.closedBall a (1 / lam)) :=
  (isGloballyLambdaConvex_lens_finTwo hlam a).isLocallyLambdaConvex
    (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall)

/-- A nondegenerate two-dimensional $\lambda$-convex lens
$L = B(-a, 1 / \lambda) \cap B(a, 1 / \lambda)$ ($0 < \|a\| < 1 / \lambda$, $\lambda > 0$) is a
compact convex body with nonempty interior that is both locally and globally $\lambda$-convex and
strictly smaller than $B(a, 1 / \lambda)$. -/
theorem lens_finTwo_isLambdaConvexBody {lam : ℝ} (hlam : 0 < lam)
    {a : EuclideanSpace ℝ (Fin 2)} (ha_pos : 0 < ‖a‖) (ha_lt : ‖a‖ < 1 / lam) :
    let L : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall (-a) (1 / lam) ∩ Metric.closedBall a (1 / lam)
    IsCompact L ∧ Convex ℝ L ∧ (interior L).Nonempty ∧
      IsLocallyLambdaConvex lam L ∧ IsGloballyLambdaConvex lam L ∧
      L ≠ Metric.closedBall a (1 / lam) := by
  set R : ℝ := 1 / lam
  have hR : 0 < R := one_div_pos.mpr hlam
  refine ⟨(isCompact_closedBall (-a) R).inter_right Metric.isClosed_closedBall,
    (convex_closedBall (-a) R).inter (convex_closedBall a R), ?_,
    isLocallyLambdaConvex_lens_finTwo hlam a, isGloballyLambdaConvex_lens_finTwo hlam a, ?_⟩
  · refine ⟨0, ?_⟩
    rw [interior_inter, interior_closedBall (-a) hR.ne', interior_closedBall a hR.ne']
    exact ⟨by simpa [Metric.mem_ball, dist_eq_norm] using ha_lt,
      by simpa [Metric.mem_ball, dist_eq_norm] using ha_lt⟩
  · intro heq
    let q : E2 := a + (R / ‖a‖) • a
    have hq_mem : q ∈ Metric.closedBall a R := by
      rw [Metric.mem_closedBall, dist_eq_norm, show q - a = (R / ‖a‖) • a by simp [q],
        norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ ha_pos.ne']
    have hq_in_neg : q ∈ Metric.closedBall (-a) R := (heq ▸ hq_mem).1
    rw [Metric.mem_closedBall, dist_eq_norm,
      show q - (-a) = (2 + R / ‖a‖) • a by simp only [q]; module, norm_smul,
      Real.norm_of_nonneg (by positivity), add_mul, div_mul_cancel₀ _ ha_pos.ne'] at hq_in_neg
    linarith

end Witnesses

end Convex
