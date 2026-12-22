/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import PaperLib.Optimization.FirstOrder.SpanFirstOrder
public import PaperLib.Optimization.FirstOrder.ConvexSmoothDescent
public import PaperLib.Analysis.Normed.SubmultiplicativeRay

/-!
# One-Sided Hölder Gradient Smoothness and Gradient Descent Preliminaries

Foundational definitions and analytic tools for first-order optimization under one-sided
`(ν, M)`-Hölder gradient bounds with respect to a general seminorm `N` on a real inner product
space `E`:

- **Definite seminorm metric equivalence**: `Seminorm.IsDefinite.exists_pos_norm_equiv`,
  `Seminorm.IsDefinite.lipschitzWith`, `Seminorm.IsDefinite.uniformContinuous`,
  `Seminorm.IsDefinite.continuous`, and `Seminorm.IsDefinite.isBounded_iff_bddAbove_image`.
- **One-sided `(ν, M)`-Hölder gradient smoothness**: `Optimization.HasOneSidedHolderGrad`, its
  basic algebraic and monotonicity API (`mono_const`, `subset`, `mono_seminorm`, `add`,
  `const_smul`), and bridges from `Optimization.HasHolderGradOn` and `TauCeti.HasLipschitzGrad`.
- **Gradient descent sequences**: `Optimization.IsGradientDescentSeq` and its identifications
  with `PaperLib.Optimization.spanFirstOrderIter` and `Optimization.gradDescentIter`.
- **Real `limsup` and series convergence lemmas**: pure real-valued `Filter.limsup` equivalence
  `Optimization.tendsto_zero_iff_isBoundedUnder_le_and_limsup_eq_zero`, divergence of partial
  sums (`Optimization.not_summable_iff_tendsto_sum_range_atTop`), `Set.Ioo`-indicator
  summability, monotone convergence on `Set.Ici`, quasi-monotone summable variation, sublinear
  partial-sum bounds, and Young-coupled `rpow` summability.

## References

* Arzu Ahmadova, *Convergence results for gradient flow and gradient descent systems in the
  artificial neural network training*, arXiv:2306.13086 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Seminorm

section FiniteDimDefinite

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Any definite seminorm `N` on a finite-dimensional normed space `E` is equivalent to the
ambient norm `‖·‖` up to strictly positive constants. -/
theorem IsDefinite.exists_pos_norm_equiv {N : Seminorm 𝕜 E} (hN : N.IsDefinite) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ v : E, c₁ * ‖v‖ ≤ N v ∧ N v ≤ c₂ * ‖v‖ := by
  simpa only [coe_normSeminorm] using exists_pos_le_le (isDefinite_normSeminorm 𝕜 E) hN

/-- Every definite seminorm on a finite-dimensional normed space is globally Lipschitz. -/
theorem IsDefinite.lipschitzWith {N : Seminorm 𝕜 E} (hN : N.IsDefinite) :
    ∃ K : ℝ≥0, LipschitzWith K N := by
  obtain ⟨_, c₂, _, hc₂, hle⟩ := hN.exists_pos_norm_equiv
  refine ⟨⟨c₂, hc₂.le⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  have h1 : N x - N y ≤ N (x - y) := by
    have := map_add_le_add N (x - y) y
    rw [sub_add_cancel] at this; linarith
  have h2 : N y - N x ≤ N (x - y) := by
    have := map_add_le_add N (y - x) x
    rw [sub_add_cancel, map_sub_rev] at this; linarith
  exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hle (x - y)).2

/-- Every definite seminorm on a finite-dimensional normed space is uniformly continuous. -/
theorem IsDefinite.uniformContinuous {N : Seminorm 𝕜 E} (hN : N.IsDefinite) :
    UniformContinuous N := by
  obtain ⟨_, hL⟩ := hN.lipschitzWith
  exact hL.uniformContinuous

/-- Every definite seminorm on a finite-dimensional normed space is continuous. -/
theorem IsDefinite.continuous {N : Seminorm 𝕜 E} (hN : N.IsDefinite) : Continuous N :=
  hN.uniformContinuous.continuous

/-- A subset `s` of a finite-dimensional normed space is bounded if and only if the image of `s`
under a definite seminorm `N` is bounded above. -/
theorem IsDefinite.isBounded_iff_bddAbove_image {N : Seminorm 𝕜 E} (hN : N.IsDefinite)
    (s : Set E) : Bornology.IsBounded s ↔ BddAbove (N '' s) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hle⟩ := hN.exists_pos_norm_equiv
  refine ⟨fun hs ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : E)
    refine ⟨c₂ * max R 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ max R 0 := by simpa using (hR hx).trans (le_max_left R 0)
    exact (hle x).2.trans (mul_le_mul_of_nonneg_left hxR hc₂.le)
  · refine isBounded_iff_forall_norm_le.mpr ⟨max (B / c₁) 0, fun x hx ↦ ?_⟩
    exact ((le_div_iff₀' hc₁).mpr ((hle x).1.trans (hB ⟨x, hx, rfl⟩))).trans (le_max_left _ _)

end FiniteDimDefinite

end Seminorm

namespace Optimization

/-! ### One-sided `(ν, M)`-Hölder gradient smoothness -/

section OneSidedHolder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-sided `(ν, M)`-Hölder gradient smoothness on `X : Set E` with respect to a seminorm `N`:
`0 ≤ ν ≤ 1`, `0 ≤ M`, `f` has Fréchet derivative `innerSL ℝ (g x)` on `X`, and
`(fderiv ℝ f x - fderiv ℝ f y) (x - y) ≤ M * N (x - y) ^ (1 + ν)` for all `x, y ∈ X`. -/
@[expose] def HasOneSidedHolderGrad (ν M : ℝ) (f : E → ℝ) (g : E → E)
    (N : Seminorm ℝ E) (X : Set E) : Prop :=
  0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ M ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x ∈ X, ∀ y ∈ X, (fderiv ℝ f x - fderiv ℝ f y) (x - y) ≤ M * N (x - y) ^ (1 + ν)

/-- Definitional unfolding of `Optimization.HasOneSidedHolderGrad`. -/
theorem hasOneSidedHolderGrad_def (ν M : ℝ) (f : E → ℝ) (g : E → E)
    (N : Seminorm ℝ E) (X : Set E) :
    HasOneSidedHolderGrad ν M f g N X =
      (0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ M ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ X, ∀ y ∈ X, (fderiv ℝ f x - fderiv ℝ f y) (x - y) ≤ M * N (x - y) ^ (1 + ν)) :=
  rfl

/-- Characterization of `Optimization.HasOneSidedHolderGrad`. -/
@[simp, grind =]
theorem hasOneSidedHolderGrad_iff {ν M : ℝ} {f : E → ℝ} {g : E → E}
    {N : Seminorm ℝ E} {X : Set E} :
    HasOneSidedHolderGrad ν M f g N X ↔
      0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ M ∧ (∀ x ∈ X, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ X, ∀ y ∈ X, (fderiv ℝ f x - fderiv ℝ f y) (x - y) ≤ M * N (x - y) ^ (1 + ν) :=
  Iff.rfl

variable {ν M M₁ M₂ c : ℝ} {f f₁ f₂ : E → ℝ} {g g₁ g₂ : E →
  E} {N N₁ N₂ : Seminorm ℝ E} {X X' : Set E}

/-- The Hölder exponent `ν` satisfies `0 ≤ ν`. -/
theorem HasOneSidedHolderGrad.nu_nonneg (h : HasOneSidedHolderGrad ν M f g N X) : 0 ≤ ν := h.1

/-- The Hölder exponent `ν` satisfies `ν ≤ 1`. -/
theorem HasOneSidedHolderGrad.nu_le_one (h : HasOneSidedHolderGrad ν M f g N X) : ν ≤ 1 := h.2.1

/-- The shifted exponent `1 + ν` is strictly positive. -/
theorem HasOneSidedHolderGrad.one_add_nu_pos (h : HasOneSidedHolderGrad ν M f g N X) :
    0 < 1 + ν := by linarith [h.nu_nonneg]

/-- The Hölder constant `M` is nonnegative. -/
theorem HasOneSidedHolderGrad.nonneg (h : HasOneSidedHolderGrad ν M f g N X) : 0 ≤ M := h.2.2.1

/-- Fréchet differentiability of `f` with gradient `g x` at every `x ∈ X`. -/
theorem HasOneSidedHolderGrad.hasFDerivAt (h : HasOneSidedHolderGrad ν M f g N X)
    {x : E} (hx : x ∈ X) : HasFDerivAt f (innerSL ℝ (g x)) x := h.2.2.2.1 x hx

/-- Pointwise one-sided Hölder gradient inequality on `X`. -/
theorem HasOneSidedHolderGrad.apply_le (h : HasOneSidedHolderGrad ν M f g N X)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    (fderiv ℝ f x - fderiv ℝ f y) (x - y) ≤ M * N (x - y) ^ (1 + ν) := h.2.2.2.2 x hx y hy

/-- Increasing the constant `M` preserves `HasOneSidedHolderGrad`. -/
theorem HasOneSidedHolderGrad.mono_const (h : HasOneSidedHolderGrad ν M f g N X) {M' : ℝ}
    (hMM' : M ≤ M') : HasOneSidedHolderGrad ν M' f g N X :=
  ⟨h.nu_nonneg, h.nu_le_one, h.nonneg.trans hMM', fun _ hx ↦ h.hasFDerivAt hx, fun _ hx _ hy ↦
    (h.apply_le hx hy).trans (mul_le_mul_of_nonneg_right hMM'
      (Real.rpow_nonneg (apply_nonneg N _) _))⟩

/-- Restricting to a subset preserves `HasOneSidedHolderGrad`. -/
theorem HasOneSidedHolderGrad.subset (h : HasOneSidedHolderGrad ν M f g N X) (hX : X' ⊆ X) :
    HasOneSidedHolderGrad ν M f g N X' :=
  ⟨h.nu_nonneg, h.nu_le_one, h.nonneg, fun _ hx ↦ h.hasFDerivAt (hX hx),
    fun _ hx _ hy ↦ h.apply_le (hX hx) (hX hy)⟩

/-- Replacing `N₁` by a pointwise larger seminorm `N₂` preserves `HasOneSidedHolderGrad`. -/
theorem HasOneSidedHolderGrad.mono_seminorm (h : HasOneSidedHolderGrad ν M f g N₁ X)
    (hN : ∀ v, N₁ v ≤ N₂ v) : HasOneSidedHolderGrad ν M f g N₂ X :=
  ⟨h.nu_nonneg, h.nu_le_one, h.nonneg, fun _ hx ↦ h.hasFDerivAt hx, fun _ hx _ hy ↦
    (h.apply_le hx hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (apply_nonneg N₁ _) (hN _) h.one_add_nu_pos.le) h.nonneg)⟩

/-- Nonnegative addition preserves `HasOneSidedHolderGrad`. -/
theorem HasOneSidedHolderGrad.add (h₁ : HasOneSidedHolderGrad ν M₁ f₁ g₁ N X)
    (h₂ : HasOneSidedHolderGrad ν M₂ f₂ g₂ N X) :
    HasOneSidedHolderGrad ν (M₁ + M₂) (f₁ + f₂) (g₁ + g₂) N X := by
  refine ⟨h₁.nu_nonneg, h₁.nu_le_one, add_nonneg h₁.nonneg h₂.nonneg, fun x hx ↦ ?_,
    fun x hx y hy ↦ ?_⟩
  · simpa only [Pi.add_apply, map_add] using (h₁.hasFDerivAt hx).add (h₂.hasFDerivAt hx)
  · have hd (z : E) (hz : z ∈ X) : fderiv ℝ (f₁ + f₂) z = fderiv ℝ f₁ z + fderiv ℝ f₂ z := by
      rw [((h₁.hasFDerivAt hz).add (h₂.hasFDerivAt hz)).fderiv,
        (h₁.hasFDerivAt hz).fderiv, (h₂.hasFDerivAt hz).fderiv]
    rw [hd x hx, hd y hy, add_sub_add_comm, add_apply, add_mul]
    exact add_le_add (h₁.apply_le hx hy) (h₂.apply_le hx hy)

/-- Nonnegative scalar multiplication preserves `HasOneSidedHolderGrad`. -/
theorem HasOneSidedHolderGrad.const_smul (h : HasOneSidedHolderGrad ν M f g N X) (hc : 0 ≤ c) :
    HasOneSidedHolderGrad ν (c * M) (c • f) (c • g) N X := by
  refine ⟨h.nu_nonneg, h.nu_le_one, mul_nonneg hc h.nonneg, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simpa only [Pi.smul_apply, map_smul] using (h.hasFDerivAt hx).const_smul c
  · have hd (z : E) (hz : z ∈ X) : fderiv ℝ (c • f) z = c • fderiv ℝ f z := by
      rw [((h.hasFDerivAt hz).const_smul c).fderiv, (h.hasFDerivAt hz).fderiv]
    rw [hd x hx, hd y hy, ← smul_sub, smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.apply_le hx hy) hc

/-- Two-sided `(ν, M)`-Hölder gradient continuity implies one-sided `(ν, M)`-Hölder gradient
smoothness with respect to `normSeminorm ℝ E`. -/
theorem HasHolderGradOn.hasOneSidedHolderGrad (h : HasHolderGradOn ν M f g X) :
    HasOneSidedHolderGrad ν M f g (normSeminorm ℝ E) X := by
  refine ⟨h.nu_nonneg, h.nu_le_one, h.nonneg, fun x hx ↦ h.hasFDerivAt hx, fun x hx y hy ↦ ?_⟩
  rw [(h.hasFDerivAt hx).fderiv, (h.hasFDerivAt hy).fderiv]
  simp only [sub_apply, innerSL_apply_apply, coe_normSeminorm, ← inner_sub_left]
  by_cases hxy : x = y
  · subst hxy
    have hpos : 0 < 1 + ν := by linarith [h.nu_nonneg]
    simp [Real.zero_rpow hpos.ne']
  · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    calc ⟪g x - g y, x - y⟫_ℝ
      _ ≤ ‖g x - g y‖ * ‖x - y‖ := real_inner_le_norm _ _
      _ ≤ (M * ‖x - y‖ ^ ν) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (by simpa only [norm_sub_rev] using h.norm_sub_le hy hx)
          hnorm_pos.le
      _ = M * (‖x - y‖ ^ ν * ‖x - y‖) := by ring
      _ = M * ‖x - y‖ ^ (1 + ν) := by rw [← Real.rpow_add_one hnorm_pos.ne', add_comm ν 1]

/-- Global `M`-Lipschitz gradient smoothness implies `HasOneSidedHolderGrad 1 M f g
(normSeminorm ℝ E) X`. -/
theorem HasOneSidedHolderGrad.of_hasLipschitzGrad (h : TauCeti.HasLipschitzGrad M f g) :
    HasOneSidedHolderGrad 1 M f g (normSeminorm ℝ E) X :=
  (HasHolderGradOn.of_hasLipschitzGrad h).hasOneSidedHolderGrad

end OneSidedHolder

/-! ### Gradient descent sequences -/

section GradientDescentSeq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A sequence `x : ℕ → E` is a gradient descent trajectory for `f : E → ℝ` with step sizes
`γ : ℕ → ℝ` if `x (n + 1) = x n - γ n • gradient f (x n)` for every `n : ℕ`. -/
@[expose] def IsGradientDescentSeq (f : E → ℝ) (γ : ℕ → ℝ) (x : ℕ → E) : Prop :=
  ∀ n : ℕ, x (n + 1) = x n - γ n • gradient f (x n)

/-- Definitional unfolding of `Optimization.IsGradientDescentSeq`. -/
theorem isGradientDescentSeq_def (f : E → ℝ) (γ : ℕ → ℝ) (x : ℕ → E) :
    IsGradientDescentSeq f γ x = ∀ n : ℕ, x (n + 1) = x n - γ n • gradient f (x n) :=
  rfl

/-- Characterization of `Optimization.IsGradientDescentSeq`. -/
@[simp, grind =]
theorem isGradientDescentSeq_iff {f : E → ℝ} {γ : ℕ → ℝ} {x : ℕ → E} :
    IsGradientDescentSeq f γ x ↔ ∀ n : ℕ, x (n + 1) = x n - γ n • gradient f (x n) :=
  Iff.rfl

/-- Step relation `x (n + 1) = x n - γ n • gradient f (x n)` for a gradient descent sequence. -/
theorem IsGradientDescentSeq.succ {f : E → ℝ} {γ : ℕ → ℝ} {x : ℕ → E}
    (hx : IsGradientDescentSeq f γ x) (n : ℕ) :
    x (n + 1) = x n - γ n • gradient f (x n) := hx n

/-- Every gradient descent sequence equals `spanFirstOrderIter` with step coefficients `γ i`. -/
theorem IsGradientDescentSeq.spanFirstOrderIter_eq {f : E → ℝ} {γ : ℕ → ℝ} {x : ℕ → E}
    (hx : IsGradientDescentSeq f γ x) (n : ℕ) :
    PaperLib.Optimization.spanFirstOrderIter (gradient f) (fun i _ ↦ γ i) (x 0) n = x n := by
  induction n with
  | zero => exact PaperLib.Optimization.spanFirstOrderIter_zero _ _ _
  | succ n ih =>
    rw [PaperLib.Optimization.spanFirstOrderIter_succ_of_stepSeq (gradient f) (h := γ)
      (fun _ _ _ ↦ rfl), ih, hx.succ]

/-- A gradient descent sequence with constant step size `γ n = h` coincides with
`Optimization.gradDescentIter`. -/
theorem IsGradientDescentSeq.const_step_eq_gradDescentIter {f : E → ℝ} {γ : ℕ → ℝ} {x : ℕ → E}
    (hx : IsGradientDescentSeq f γ x) {h : ℝ} (hγ : ∀ n, γ n = h) (n : ℕ) :
    x n = gradDescentIter (gradient f) h (x 0) n := by
  induction n with
  | zero => exact (gradDescentIter_zero _ _ _).symm
  | succ n ih =>
    rw [hx.succ, hγ, ih, gradDescentIter_succ, gradDescentStep_apply]

end GradientDescentSeq

/-! ### Real `limsup` and series convergence lemmas -/

section SeriesConvergence

/-- Pure real-valued `limsup` characterization of convergence to `0` for an eventually
nonnegative function along a nontrivial filter. -/
theorem tendsto_zero_iff_isBoundedUnder_le_and_limsup_eq_zero {α : Type*} {l : Filter α}
    [NeBot l] {f : α → ℝ} (hf : 0 ≤ᶠ[l] f) :
    Tendsto f l (𝓝 0) ↔ IsBoundedUnder (· ≤ ·) l f ∧ Filter.limsup f l = 0 := by
  refine ⟨fun ht ↦ ⟨ht.isBoundedUnder_le, ht.limsup_eq⟩, fun ⟨hbdd_le, hlim⟩ ↦ ?_⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) l f := ⟨0, hf⟩
  have hliminf_ge : 0 ≤ Filter.liminf f l := le_liminf_of_le hbdd_le.isCoboundedUnder_ge hf
  have hliminf_le : Filter.liminf f l ≤ 0 := hlim ▸ liminf_le_limsup hbdd_le hbdd_ge
  have hliminf_eq : Filter.liminf f l = 0 := le_antisymm hliminf_le hliminf_ge
  exact tendsto_of_liminf_eq_limsup hliminf_eq hlim hbdd_le hbdd_ge

/-- A nonnegative sequence `a : ℕ → ℝ` fails to be summable if and only if its partial sums
diverge to `+∞`. -/
theorem not_summable_iff_tendsto_sum_range_atTop {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    ¬ Summable a ↔ Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i) atTop atTop := by
  rw [summable_iff_not_tendsto_nat_atTop_of_nonneg ha, not_not]

/-- When `f : ℕ → ℝ` tends to `0` and is eventually nonnegative, restricting `f` by its
preimage of `Set.Ioo 0 δ` (`0 < δ`) preserves summability. -/
theorem summable_indicator_Ioo_iff {f : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf0 : ∀ᶠ n in atTop, 0 ≤ f n) (hft : Tendsto f atTop (𝓝 0)) :
    Summable ((f ⁻¹' Set.Ioo 0 δ).indicator f) ↔ Summable f := by
  have hev : (f ⁻¹' Set.Ioo 0 δ).indicator f =ᶠ[atTop] f := by
    filter_upwards [hf0, hft.eventually (gt_mem_nhds hδ)] with n hn0 hnδ
    rcases eq_or_lt_of_le hn0 with h0 | hpos
    · simp [← h0]
    · exact Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_Ioo.mpr ⟨hpos, hnδ⟩)) f
  rw [← Nat.cofinite_eq_atTop] at hev
  exact summable_congr_cofinite hev

/-- An antitone function on `Set.Ici a` bounded below on `Set.Ici a` has a finite limit as
`t → +∞`. -/
theorem exists_tendsto_of_antitoneOn_Ici_bddBelow {u : ℝ → ℝ} {a : ℝ}
    (hu : AntitoneOn u (Set.Ici a)) (hbdd : BddBelow (u '' Set.Ici a)) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := Real.exists_isGLB (s := u '' Set.Ici a) ⟨u a, ⟨a, le_rfl, rfl⟩⟩ hbdd
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hnot : ¬ ∀ y ∈ u '' Set.Ici a, L + ε ≤ y := fun hall ↦ by linarith [hL.2 hall]
  push Not at hnot
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := hnot
  refine ⟨t₀, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hlo : L ≤ u t := hL.1 ⟨t, ht₀.trans ht, rfl⟩
  have hhi : u t < L + ε := (hu ht₀ (ht₀.trans ht) ht).trans_lt hlt
  exact ⟨by linarith, by linarith⟩

/-- A sequence `v : ℕ → ℝ` bounded below with increments bounded above by a summable sequence
converges and has summable absolute increments. -/
theorem exists_tendsto_and_summable_abs_sub_of_sub_le {v e : ℕ → ℝ}
    (hbdd : BddBelow (Set.range v)) (he : Summable e) (hstep : ∀ n, v (n + 1) - v n ≤ e n) :
    (∃ L : ℝ, Tendsto v atTop (𝓝 L)) ∧ Summable (fun n ↦ |v (n + 1) - v n|) := by
  let s : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, |e i|
  let w : ℕ → ℝ := fun n ↦ v n - s n
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun n ↦ by
    have hs : s (n + 1) = s n + |e n| := Finset.sum_range_succ _ n
    have he_le : e n ≤ |e n| := le_abs_self (e n)
    dsimp only [w]; linarith [hstep n]
  obtain ⟨B, hB⟩ := hbdd
  have hw_bdd : BddBelow (Set.range w) := ⟨B - ∑' i, |e i|, by
    rintro _ ⟨n, rfl⟩
    have hv : B ≤ v n := hB ⟨n, rfl⟩
    have hs : s n ≤ ∑' i, |e i| := he.abs.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
    dsimp only [w]; linarith⟩
  set Lw : ℝ := ⨅ n, w n
  have hLw : Tendsto w atTop (𝓝 Lw) := tendsto_atTop_ciInf hw_anti hw_bdd
  have hs_tendsto : Tendsto s atTop (𝓝 (∑' i, |e i|)) := he.abs.hasSum.tendsto_sum_nat
  refine ⟨⟨Lw + ∑' i, |e i|, by simpa only [w, sub_add_cancel] using hLw.add hs_tendsto⟩, ?_⟩
  have hdiff : Summable (fun n ↦ w n - w (n + 1)) := by
    have ht : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (w n - w (n + 1))) atTop (𝓝 (w 0 - Lw)) := by
      simpa only [Finset.sum_range_sub'] using tendsto_const_nhds.sub hLw
    exact ⟨w 0 - Lw, (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (hw_anti n.le_succ))
      _).mpr ht⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (hdiff.add he.abs)
  have hs : s (n + 1) = s n + |e n| := Finset.sum_range_succ _ n
  have hid : v (n + 1) - v n = |e n| - (w n - w (n + 1)) := by dsimp only [w]; linarith
  have h1 : |v (n + 1) - v n| ≤ |e n| + |w n - w (n + 1)| := by
    rw [hid]; exact (abs_sub _ _).trans_eq (by rw [abs_abs])
  have h2 : |w n - w (n + 1)| = w n - w (n + 1) :=
    abs_of_nonneg (sub_nonneg.mpr (hw_anti n.le_succ))
  linarith

/-- If a nonnegative sequence `a : ℕ → ℝ` has partial sums `S_N` satisfying
`S_N - A * S_N ^ θ ≤ B` for some `θ < 1`, then `a` is summable. -/
theorem summable_of_partial_sum_sub_pow_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {A B θ : ℝ} (hθ1 : θ < 1)
    (hbound : ∀ N : ℕ, (∑ n ∈ Finset.range N, a n) - A * (∑ n ∈ Finset.range N, a n) ^ θ ≤ B) :
    Summable a := by
  let M : ℝ := max 1 (max (2 * B) ((2 * max A 0) ^ (1 / (1 - θ))))
  refine summable_of_sum_range_le ha (c := M) fun N ↦ ?_
  by_contra! hgt
  set S : ℝ := ∑ n ∈ Finset.range N, a n
  have hS0 : 0 < S := zero_lt_one.trans ((le_max_left _ _).trans_lt hgt)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hpow_le : 2 * max A 0 ≤ S ^ (1 - θ) := by
    have hM3 : (2 * max A 0) ^ (1 / (1 - θ)) ≤ S :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hgt.le
    calc 2 * max A 0
      _ = ((2 * max A 0) ^ (1 / (1 - θ))) ^ (1 - θ) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ.ne', Real.rpow_one]
      _ ≤ S ^ (1 - θ) := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hM3 h1θ.le
  have hSθ_pos : 0 < S ^ θ := Real.rpow_pos_of_pos hS0 θ
  have hAS : A * S ^ θ ≤ S / 2 := by
    have h1 : A * S ^ θ ≤ max A 0 * S ^ θ := mul_le_mul_of_nonneg_right (le_max_left A 0) hSθ_pos.le
    have h2 : (2 * max A 0) * S ^ θ ≤ S ^ (1 - θ) * S ^ θ :=
      mul_le_mul_of_nonneg_right hpow_le hSθ_pos.le
    have h3 : S ^ (1 - θ) * S ^ θ = S := by rw [← Real.rpow_add hS0, sub_add_cancel, Real.rpow_one]
    linarith
  have h2B : 2 * B < S := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hgt
  linarith [hbound N]

/-- Young-coupled summability: if `γ n * u n ^ 2` and `γ n ^ ((1 + ν) / (1 - ν))` are summable
for `0 ≤ ν < 1`, then `γ n ^ (1 + ν) * u n ^ (1 + ν)` is summable. -/
theorem summable_rpow_mul_of_summable_sq {γ u : ℕ → ℝ} {ν : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hγ : ∀ n, 0 ≤ γ n) (hu : ∀ n, 0 ≤ u n)
    (h1 : Summable (fun n ↦ γ n * u n ^ 2))
    (h2 : Summable (fun n ↦ γ n ^ ((1 + ν) / (1 - ν)))) :
    Summable (fun n ↦ γ n ^ (1 + ν) * u n ^ (1 + ν)) := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  set p : ℝ := (1 + ν) / 2; set q : ℝ := (1 - ν) / 2
  have hp : 0 ≤ p := by positivity
  have hq : 0 ≤ q := by positivity
  have hpq : p + q = 1 := by dsimp [p, q]; ring
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (hγ n) _) (Real.rpow_nonneg (hu n) _))
    (fun n ↦ ?_) ((h1.mul_left p).add (h2.mul_left q))
  have hexp : 1 + ν = p + ((1 + ν) / (1 - ν)) * q := by
    dsimp [p, q]; field_simp [h1ν.ne']; ring
  have hγ_split : γ n ^ (1 + ν) = γ n ^ p * (γ n ^ ((1 + ν) / (1 - ν))) ^ q := by
    rw [← Real.rpow_mul (hγ n), ← Real.rpow_add_of_nonneg (hγ n) hp (mul_nonneg (by positivity) hq),
      ← hexp]
  have hu_split : u n ^ (1 + ν) = (u n ^ 2) ^ p := by
    rw [← Real.rpow_two (u n), ← Real.rpow_mul (hu n)]; congr 1; dsimp [p]; ring
  calc γ n ^ (1 + ν) * u n ^ (1 + ν)
    _ = (γ n * u n ^ 2) ^ p * (γ n ^ ((1 + ν) / (1 - ν))) ^ q := by
      rw [hγ_split, hu_split, Real.mul_rpow (hγ n) (sq_nonneg (u n))]; ring
    _ ≤ p * (γ n * u n ^ 2) + q * γ n ^ ((1 + ν) / (1 - ν)) :=
      Real.geom_mean_le_arith_mean2_weighted hp hq
        (mul_nonneg (hγ n) (sq_nonneg (u n))) (Real.rpow_nonneg (hγ n) _) hpq

end SeriesConvergence

end Optimization
