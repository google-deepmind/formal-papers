module

public import PaperLib.Analysis.PDE.NonlocalPropagation.Kernel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Viscosity Solutions for One-Dimensional Nonlocal Dispersal Equations

Barles--Imbert viscosity subsolutions, supersolutions, and global viscosity solutions for
one-dimensional nonlocal reaction-dispersal equations
$\partial_t u - \mathcal{D}_J[u] - \tilde{f}(u) = 0$
with symmetric nonnegative Lévy dispersal kernel $J$ and clamped reaction extension
$\tilde{f}(s) = f(\max(0, \min(1, s)))$.

## Main declarations

* `NonlocalPropagation.reactionExt`: clamped reaction extension $s \mapsto f(\max(0, \min(1, s)))$,
  preserving continuity, Lipschitz constants, and uniform bounds from $[0, 1]$.
* `NonlocalPropagation.IsViscosityTestFn`: $C^{1,2}$ parabolic test functions on
  $[0, T] \times \mathbb{R}$ with algebraic, time-weight, translation, reparametrization, and
  smooth closure properties.
* `NonlocalPropagation.IsNonlocalViscositySubsolOn`,
  `NonlocalPropagation.IsNonlocalViscositySupersolOn`,
  `NonlocalPropagation.IsNonlocalViscositySubsol`,
  `NonlocalPropagation.IsNonlocalViscositySupersol`,
  `NonlocalPropagation.IsGlobalNonlocalViscositySol`,
  `NonlocalPropagation.isNonlocalViscositySupersolOn_iff_subsol_one_sub`: open-domain,
  whole-space, and global viscosity solutions and the $1 - v$ subsolution-supersolution duality.
* `NonlocalPropagation.isNonlocalViscositySubsolOn_of_classical`,
  `NonlocalPropagation.isNonlocalViscositySupersolOn_of_classical`: classical-to-viscosity
  bridges for upper- and lower-semicontinuous functions that are locally $C^{1,2}$ on $\Omega$.
* `NonlocalPropagation.IsNonlocalViscositySubsolOn.sup`,
  `NonlocalPropagation.IsNonlocalViscositySupersolOn.inf`,
  `NonlocalPropagation.IsNonlocalViscositySubsol.max_zero`,
  `NonlocalPropagation.IsNonlocalViscositySupersol.min_one`,
  `NonlocalPropagation.IsNonlocalViscositySubsol.shift_time`,
  `NonlocalPropagation.IsNonlocalViscositySupersol.shift_time`,
  `NonlocalPropagation.IsNonlocalViscositySubsolOn.mono_time_of_subset_Ioo`,
  `NonlocalPropagation.IsNonlocalViscositySupersolOn.mono_time_of_subset_Ioo`,
  `NonlocalPropagation.IsNonlocalViscositySubsolOn.sub_exp_mul`,
  `NonlocalPropagation.IsNonlocalViscositySupersolOn.add_exp_mul`: lattice, clipping,
  translation, time-shift, time-restriction, reaction-monotonicity, and exponential-perturbation
  stability.

## References

* Emeric Bouin, Jérôme Coville, Xi Zhang, *Acceleration or finite speed propagation in
  integro-differential equations with logarithmic Allee effect*, arXiv:2412.06505 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPropagation

open Filter _root_.MeasureTheory Set
open scoped ContDiff NNReal Topology

/-! ### Private calculus and smooth time-extension helpers -/

private lemma deriv_nonneg_of_isMaxOn_Icc {g : ℝ → ℝ} {T t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (hd : DifferentiableAt ℝ g t₀)
    (hmax : ∀ s ∈ Set.Icc 0 T, g s ≤ g t₀) : 0 ≤ deriv g t₀ := by
  have hts := (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).1
  refine ge_of_tendsto hts ?_
  filter_upwards [Ioo_mem_nhdsLT ht₀.1] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax s ⟨hs.1.le, hs.2.le.trans ht₀.2⟩))
    (sub_neg.mpr hs.2).le

private lemma nonlocalInnerOp_add_const (J : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (c x : ℝ) :
    nonlocalInnerOp J r (fun z ↦ u z + c) x = nonlocalInnerOp J r u x := by
  simp only [nonlocalInnerOp_def]; congr 2; ext y; ring

private lemma nonlocalOuterOp_add_const (J : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (c x : ℝ) :
    nonlocalOuterOp J r (fun z ↦ u z + c) x = nonlocalOuterOp J r u x := by
  simp only [nonlocalOuterOp_def]; congr 1; ext y; ring

private lemma nonlocalInnerOp_const_sub (J : ℝ → ℝ) (r c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalInnerOp J r (fun z ↦ c - u z) x = -nonlocalInnerOp J r u x := by
  simp only [nonlocalInnerOp_def]
  have heq : (fun y ↦ (c - u (x + y) + (c - u (x - y)) - 2 * (c - u x)) * J y) =
      fun y ↦ -((u (x + y) + u (x - y) - 2 * u x) * J y) := by ext y; ring
  rw [heq, integral_neg]; ring

private lemma nonlocalOuterOp_const_sub (J : ℝ → ℝ) (r c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalOuterOp J r (fun z ↦ c - u z) x = -nonlocalOuterOp J r u x := by
  simp only [nonlocalOuterOp_def]
  have heq : (fun y ↦ (c - u (x - y) - (c - u x)) * J y) =
      fun y ↦ -((u (x - y) - u x) * J y) := by ext y; ring
  rw [heq, integral_neg]

private lemma nonlocalPVOp_const_sub (J : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalPVOp J (fun z ↦ c - u z) x = -nonlocalPVOp J u x := by
  rw [nonlocalPVOp_def, nonlocalInnerOp_const_sub, nonlocalOuterOp_const_sub, nonlocalPVOp_def]
  ring

private lemma clamp_one_sub (s : ℝ) : max (0 : ℝ) (min 1 (1 - s)) = 1 - max 0 (min 1 s) := by
  rcases le_total s 0 with h0 | h0
  · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0,
      min_eq_left (by linarith : (1 : ℝ) ≤ 1 - s), max_eq_right zero_le_one]; ring
  · rcases le_total s 1 with h1 | h1
    · rw [min_eq_right h1, max_eq_right h0,
        min_eq_right (by linarith : 1 - s ≤ 1), max_eq_right (by linarith : (0 : ℝ) ≤ 1 - s)]
    · rw [min_eq_left h1, max_eq_right zero_le_one,
        min_eq_right (by linarith : 1 - s ≤ 1), max_eq_left (by linarith : 1 - s ≤ 0)]; ring

private lemma exists_smooth_time_ext_left {T τ t₀ M : ℝ}
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (hM : 0 ≤ M) :
    ∃ γ θ : ℝ → ℝ, ContDiff ℝ 1 γ ∧ ContDiff ℝ 1 θ ∧
      (∀ s ∈ Set.Icc 0 (T + τ), γ s ∈ Set.Ioc 0 T) ∧ (∀ s, 0 ≤ θ s) ∧
      (∀ s, τ + t₀ / 2 ≤ s → γ s = s - τ) ∧ (∀ s, s ≤ τ + t₀ / 2 → θ s = 2 * M + 1) ∧
      (∀ᶠ s in 𝓝 (t₀ + τ), γ s = s - τ ∧ θ s = 0) := by
  let δ : ℝ := t₀ / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith [ht₀.1]
  let α₁ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - (τ + δ)) / δ)
  let α₂ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - (τ + 2 * δ)) / δ)
  let γ : ℝ → ℝ := fun s ↦ (1 - α₁ s) * δ + α₁ s * (s - τ)
  let θ : ℝ → ℝ := fun s ↦ (2 * M + 1) * (1 - α₂ s)
  have hα₁_cd : ContDiff ℝ 1 α₁ :=
    (Real.smoothTransition.contDiff (n := 1)).comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hα₂_cd : ContDiff ℝ 1 α₂ :=
    (Real.smoothTransition.contDiff (n := 1)).comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hγ_eq : ∀ s, τ + t₀ / 2 ≤ s → γ s = s - τ := fun s hs ↦ by
    have h1 : 1 ≤ (s - (τ + δ)) / δ := by rw [le_div_iff₀ hδ]; dsimp [δ]; linarith
    dsimp [γ, α₁]; rw [Real.smoothTransition.one_of_one_le h1]; ring
  have hθ_hi : ∀ s, s ≤ τ + t₀ / 2 → θ s = 2 * M + 1 := fun s hs ↦ by
    have h0 : (s - (τ + 2 * δ)) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by dsimp [δ]; linarith) hδ.le
    dsimp [θ, α₂]; rw [Real.smoothTransition.zero_of_nonpos h0]; ring
  refine ⟨γ, θ, ((contDiff_const.sub hα₁_cd).mul contDiff_const).add
      (hα₁_cd.mul (contDiff_id.sub contDiff_const)),
    contDiff_const.mul (contDiff_const.sub hα₂_cd), fun s hs ↦ ?_,
    fun s ↦ mul_nonneg (by linarith) (sub_nonneg.mpr (Real.smoothTransition.le_one _)),
    hγ_eq, hθ_hi, ?_⟩
  · rcases le_or_gt s (τ + δ) with h1 | h1
    · have hval : γ s = δ := by
        dsimp [γ, α₁]
        rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]; ring
      rw [hval]; exact ⟨hδ, by dsimp [δ]; linarith [ht₀.1, ht₀.2]⟩
    · rcases le_or_gt (τ + t₀ / 2) s with h2 | h2
      · rw [hγ_eq s h2]; exact ⟨by linarith [ht₀.1], by linarith [hs.2]⟩
      · have hα0 : 0 ≤ α₁ s := Real.smoothTransition.nonneg _
        have hα1 : α₁ s ≤ 1 := Real.smoothTransition.le_one _
        exact ⟨lt_of_lt_of_le hδ (by dsimp [γ]; nlinarith),
          (by dsimp [γ, δ] at *; nlinarith : γ s ≤ t₀ / 2).trans (by linarith [ht₀.1, ht₀.2])⟩
  · filter_upwards [isOpen_Ioi.mem_nhds (show τ + 3 * δ < t₀ + τ by dsimp [δ]; linarith [ht₀.1])]
      with s (hs : τ + 3 * δ < s)
    refine ⟨hγ_eq s (by dsimp [δ] at *; linarith), ?_⟩
    have h1 : 1 ≤ (s - (τ + 2 * δ)) / δ := by rw [le_div_iff₀ hδ]; linarith
    dsimp [θ, α₂]; rw [Real.smoothTransition.one_of_one_le h1]; ring

private lemma exists_smooth_time_ext_right {T' T t₀ M : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo 0 T') (hM : 0 ≤ M) :
    ∃ γ θ : ℝ → ℝ, ContDiff ℝ 1 γ ∧ ContDiff ℝ 1 θ ∧
      (∀ s ∈ Set.Icc 0 T, γ s ∈ Set.Icc 0 T') ∧ (∀ s ∈ Set.Ioc 0 T, γ s ∈ Set.Ioc 0 T') ∧
      (∀ s, 0 ≤ θ s) ∧ (∀ s, s ≤ t₀ + (T' - t₀) / 2 → γ s = s) ∧
      (∀ s, t₀ + (T' - t₀) / 2 ≤ s → θ s = 2 * M + 1) ∧ (∀ᶠ s in 𝓝 t₀, γ s = s ∧ θ s = 0) := by
  let δ : ℝ := (T' - t₀) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith [ht₀.2]
  let α₁ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - (t₀ + 2 * δ)) / δ)
  let α₂ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - (t₀ + δ)) / δ)
  let γ : ℝ → ℝ := fun s ↦ (1 - α₁ s) * s + α₁ s * (t₀ + 3 * δ)
  let θ : ℝ → ℝ := fun s ↦ (2 * M + 1) * α₂ s
  have hα₁_cd : ContDiff ℝ 1 α₁ :=
    (Real.smoothTransition.contDiff (n := 1)).comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hα₂_cd : ContDiff ℝ 1 α₂ :=
    (Real.smoothTransition.contDiff (n := 1)).comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hγ_eq : ∀ s, s ≤ t₀ + (T' - t₀) / 2 → γ s = s := fun s hs ↦ by
    have h0 : (s - (t₀ + 2 * δ)) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by dsimp [δ]; linarith) hδ.le
    dsimp [γ, α₁]; rw [Real.smoothTransition.zero_of_nonpos h0]; ring
  have hθ_hi : ∀ s, t₀ + (T' - t₀) / 2 ≤ s → θ s = 2 * M + 1 := fun s hs ↦ by
    have h1 : 1 ≤ (s - (t₀ + δ)) / δ := by rw [le_div_iff₀ hδ]; dsimp [δ]; linarith
    dsimp [θ, α₂]; rw [Real.smoothTransition.one_of_one_le h1]; ring
  have hγ_bnd : ∀ s, 0 ≤ s → γ s ∈ Set.Icc 0 T' := fun s hs0 ↦ by
    rcases le_or_gt s (t₀ + (T' - t₀) / 2) with h1 | h1
    · rw [hγ_eq s h1]; exact ⟨hs0, by linarith [ht₀.2]⟩
    · rcases le_or_gt (t₀ + 3 * δ) s with h2 | h2
      · have h1' : 1 ≤ (s - (t₀ + 2 * δ)) / δ := by rw [le_div_iff₀ hδ]; linarith
        have hval : γ s = t₀ + 3 * δ := by
          dsimp [γ, α₁]; rw [Real.smoothTransition.one_of_one_le h1']; ring
        rw [hval]; exact ⟨by linarith [ht₀.1], by dsimp [δ]; linarith [ht₀.2]⟩
      · have hα0 : 0 ≤ α₁ s := Real.smoothTransition.nonneg _
        have hα1 : α₁ s ≤ 1 := Real.smoothTransition.le_one _
        exact ⟨by dsimp [γ]; nlinarith [ht₀.1], by dsimp [γ, δ] at *; nlinarith [ht₀.2]⟩
  refine ⟨γ, θ, ((contDiff_const.sub hα₁_cd).mul contDiff_id).add (hα₁_cd.mul contDiff_const),
    contDiff_const.mul hα₂_cd, fun s hs ↦ hγ_bnd s hs.1, fun s hs ↦ ?_,
    fun s ↦ mul_nonneg (by linarith) (Real.smoothTransition.nonneg _), hγ_eq, hθ_hi, ?_⟩
  · rcases le_or_gt s (t₀ + (T' - t₀) / 2) with h1 | h1
    · rw [hγ_eq s h1]; exact ⟨hs.1, by linarith [ht₀.2]⟩
    · refine ⟨?_, (hγ_bnd s hs.1.le).2⟩
      have hα0 : 0 ≤ α₁ s := Real.smoothTransition.nonneg _
      have hα1 : α₁ s ≤ 1 := Real.smoothTransition.le_one _
      have hs_pos : t₀ < s := by linarith [ht₀.2]
      have h3_pos : t₀ < t₀ + 3 * δ := by linarith
      dsimp [γ]; nlinarith [ht₀.1]
  · filter_upwards [isOpen_Iio.mem_nhds (show t₀ < t₀ + δ by linarith)] with s (hs : s < t₀ + δ)
    refine ⟨hγ_eq s (by dsimp [δ] at *; linarith), ?_⟩
    have h0 : (s - (t₀ + δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    dsimp [θ, α₂]; rw [Real.smoothTransition.zero_of_nonpos h0, mul_zero]

/-! ### Clamped reaction extension -/

/-- Clamped reaction extension $\tilde{f}(s) = f(\max(0, \min(1, s)))$ extending a reaction term
from $[0, 1]$ to $\mathbb{R}$ constantly outside $[0, 1]$. -/
def reactionExt (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  f (max 0 (min 1 s))

theorem reactionExt_def (f : ℝ → ℝ) (s : ℝ) :
    reactionExt f s = f (max 0 (min 1 s)) := by rfl

@[simp, grind =] theorem reactionExt_apply (f : ℝ → ℝ) (s : ℝ) :
    reactionExt f s = f (max 0 (min 1 s)) := by rfl

/-- On $[0, 1]$, `reactionExt f` agrees with `f`. -/
theorem reactionExt_of_mem_Icc (f : ℝ → ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    reactionExt f s = f s := by
  simp only [reactionExt_apply, min_eq_right hs.2, max_eq_right hs.1]

/-- If $f(0) = 0$, then `reactionExt f s = 0` for all $s \le 0$. -/
theorem reactionExt_of_nonpos {f : ℝ → ℝ} (hf0 : f 0 = 0) {s : ℝ} (hs : s ≤ 0) :
    reactionExt f s = 0 := by
  simp only [reactionExt_apply, min_eq_right (hs.trans zero_le_one), max_eq_left hs, hf0]

/-- If $f(1) = 0$, then `reactionExt f s = 0` for all $1 \le s$. -/
theorem reactionExt_of_one_le {f : ℝ → ℝ} (hf1 : f 1 = 0) {s : ℝ} (hs : 1 ≤ s) :
    reactionExt f s = 0 := by
  simp only [reactionExt_apply, min_eq_left hs, max_eq_right zero_le_one, hf1]

/-- Nonnegativity of `reactionExt f` from nonnegativity of `f` on $[0, 1]$. -/
theorem reactionExt_nonneg {f : ℝ → ℝ} (hf : ∀ s ∈ Set.Icc 0 1, 0 ≤ f s) (s : ℝ) :
    0 ≤ reactionExt f s := by
  rw [reactionExt_apply]; exact hf _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Pointwise order preservation for `reactionExt` from order on $[0, 1]$. -/
theorem reactionExt_le_of_le_on_Icc {f₁ f₂ : ℝ → ℝ} (h : ∀ s ∈ Set.Icc 0 1, f₁ s ≤ f₂ s)
    (s : ℝ) : reactionExt f₁ s ≤ reactionExt f₂ s := by
  rw [reactionExt_apply, reactionExt_apply]
  exact h _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Global continuity of `reactionExt f` from continuity of `f` on $[0, 1]$. -/
theorem continuous_reactionExt {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Continuous (reactionExt f) := by
  have hclamp : Continuous (fun s : ℝ ↦ max (0 : ℝ) (min 1 s)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact hf.comp_continuous hclamp fun s ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Global $L$-Lipschitz continuity of `reactionExt f` from `LipschitzOnWith L f (Set.Icc 0 1)`. -/
theorem lipschitzWith_reactionExt {f : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L f (Set.Icc 0 1)) : LipschitzWith L (reactionExt f) := by
  intro s₁ s₂
  have hmem : ∀ s : ℝ, max (0 : ℝ) (min 1 s) ∈ Set.Icc 0 1 := fun s ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h1 : |max (0 : ℝ) (min 1 s₁) - max 0 (min 1 s₂)| ≤ |min 1 s₁ - min 1 s₂| := by
    rw [abs_le]; constructor <;> linarith [
      show max (0 : ℝ) (min 1 s₁) ≤ max 0 (min 1 s₂) + |min 1 s₁ - min 1 s₂| from
        max_le (by linarith [le_max_left (0 : ℝ) (min 1 s₂), abs_nonneg (min 1 s₁ - min 1 s₂)])
          (by linarith [le_max_right (0 : ℝ) (min 1 s₂), le_abs_self (min 1 s₁ - min 1 s₂)]),
      show max (0 : ℝ) (min 1 s₂) ≤ max 0 (min 1 s₁) + |min 1 s₁ - min 1 s₂| from
        max_le (by linarith [le_max_left (0 : ℝ) (min 1 s₁), abs_nonneg (min 1 s₁ - min 1 s₂)])
          (by linarith [le_max_right (0 : ℝ) (min 1 s₁), neg_le_abs (min 1 s₁ - min 1 s₂)])]
  have h2 : |min (1 : ℝ) s₁ - min 1 s₂| ≤ |s₁ - s₂| := by
    rw [abs_le]; constructor
    · linarith [le_min (by linarith [min_le_left (1 : ℝ) s₂, abs_nonneg (s₁ - s₂)] :
        min (1 : ℝ) s₂ - |s₁ - s₂| ≤ 1)
        (by linarith [min_le_right (1 : ℝ) s₂, neg_le_abs (s₁ - s₂)] :
        min (1 : ℝ) s₂ - |s₁ - s₂| ≤ s₁)]
    · linarith [le_min (by linarith [min_le_left (1 : ℝ) s₁, abs_nonneg (s₁ - s₂)] :
        min (1 : ℝ) s₁ - |s₁ - s₂| ≤ 1)
        (by linarith [min_le_right (1 : ℝ) s₁, le_abs_self (s₁ - s₂)] :
        min (1 : ℝ) s₁ - |s₁ - s₂| ≤ s₂)]
  have hed : edist (max (0 : ℝ) (min 1 s₁)) (max 0 (min 1 s₂)) ≤ edist s₁ s₂ := by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h1.trans h2)
  exact (hL (hmem s₁) (hmem s₂)).trans (by gcongr)

/-- Real-valued Lipschitz estimate for `reactionExt f`. -/
theorem abs_reactionExt_sub_le {f : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L f (Set.Icc 0 1)) (s₁ s₂ : ℝ) :
    |reactionExt f s₁ - reactionExt f s₂| ≤ (L : ℝ) * |s₁ - s₂| := by
  simpa only [Real.dist_eq] using (lipschitzWith_reactionExt hL).dist_le_mul s₁ s₂

/-- Global uniform bound for `reactionExt f` from continuity of `f` on $[0, 1]$. -/
theorem exists_bound_reactionExt {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ M, ∀ s, |reactionExt f s| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨M, fun s ↦
    Real.norm_eq_abs _ ▸ hM _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

/-! ### Viscosity test functions -/

/-- Parabolic $C^{1,2}$ viscosity test function on $[0, T] \times \mathbb{R}$: jointly continuous
on $[0, T] \times \mathbb{R}$, $C^1$ in time and $C^2$ in space on $(0, T] \times \mathbb{R}$,
with jointly continuous $\partial_t \varphi$ and $\partial_{xx} \varphi$ on
$(0, T] \times \mathbb{R}$. -/
def IsViscosityTestFn (T : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry φ) (Set.Icc 0 T ×ˢ Set.univ) ∧
  (∀ t ∈ Set.Ioc 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ φ s x) t) ∧
  (∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (φ t)) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) (Set.Ioc 0 T ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (φ p.1)) p.2) (Set.Ioc 0 T ×ˢ Set.univ)

theorem isViscosityTestFn_def (T : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsViscosityTestFn T φ =
      (ContinuousOn (Function.uncurry φ) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ φ s x) t) ∧
      (∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (φ t)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) (Set.Ioc 0 T ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (φ p.1)) p.2) (Set.Ioc 0 T ×ˢ Set.univ)) := by
  rfl

@[grind =] theorem isViscosityTestFn_iff {T : ℝ} {φ : ℝ → ℝ → ℝ} :
    IsViscosityTestFn T φ ↔
      ContinuousOn (Function.uncurry φ) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ φ s x) t) ∧
      (∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (φ t)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) (Set.Ioc 0 T ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (φ p.1)) p.2) (Set.Ioc 0 T ×ˢ Set.univ) := by
  rfl

/-- Restricting a viscosity test function to a shorter time horizon $T' \le T$. -/
theorem IsViscosityTestFn.mono_time {T' T : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsViscosityTestFn T φ) (hT : T' ≤ T) : IsViscosityTestFn T' φ := by
  exact ⟨hφ.1.mono (Set.prod_mono (Set.Icc_subset_Icc_right hT) subset_rfl),
    fun t ht x ↦ hφ.2.1 t ⟨ht.1, ht.2.trans hT⟩ x,
    fun t ht ↦ hφ.2.2.1 t ⟨ht.1, ht.2.trans hT⟩,
    hφ.2.2.2.1.mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hT) subset_rfl),
    hφ.2.2.2.2.mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hT) subset_rfl)⟩

/-- Any constant function is a viscosity test function. -/
theorem isViscosityTestFn_const (T c : ℝ) : IsViscosityTestFn T (fun _ _ ↦ c) := by
  refine ⟨continuousOn_const, fun _ _ _ ↦ differentiableAt_const c, fun _ _ ↦ contDiff_const, ?_,
    ?_⟩
  · have h0 : (fun p : ℝ × ℝ ↦ deriv (fun _ : ℝ ↦ c) p.1) = fun _ ↦ 0 := by
      ext; exact deriv_const _ _
    rw [h0]; exact continuousOn_const
  · have h0 : (fun p : ℝ × ℝ ↦ deriv (deriv (fun _ : ℝ ↦ c)) p.2) = fun _ ↦ 0 := by
      ext; simp [deriv_const]
    rw [h0]; exact continuousOn_const

/-- Any $C^1$ purely time-dependent function is a viscosity test function. -/
theorem isViscosityTestFn_of_time (T : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    IsViscosityTestFn T (fun t _ ↦ g t) := by
  refine ⟨(hg.continuous.comp continuous_fst).continuousOn,
    fun t _ _ ↦ hg.differentiable (by simp) t, fun _ _ ↦ contDiff_const,
    ((hg.continuous_deriv (by simp)).comp continuous_fst).continuousOn, ?_⟩
  have h0 : (fun p : ℝ × ℝ ↦ deriv (deriv (fun _ : ℝ ↦ g p.1)) p.2) = fun _ ↦ 0 := by
    ext; simp [deriv_const]
  rw [h0]; exact continuousOn_const

/-- Any $C^2$ purely space-dependent function is a viscosity test function. -/
theorem isViscosityTestFn_of_space (T : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    IsViscosityTestFn T (fun _ x ↦ h x) := by
  have hd2 : Continuous (deriv (deriv h)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hh).2.2.continuous_deriv (by simp)
  refine ⟨(hh.continuous.comp continuous_snd).continuousOn,
    fun _ _ _ ↦ differentiableAt_const _, fun _ _ ↦ hh, ?_, (hd2.comp continuous_snd).continuousOn⟩
  have h0 : (fun p : ℝ × ℝ ↦ deriv (fun _ : ℝ ↦ h p.2) p.1) = fun _ ↦ 0 := by
    ext; exact deriv_const _ _
  rw [h0]; exact continuousOn_const

/-- Sum of two viscosity test functions. -/
theorem IsViscosityTestFn.add {T : ℝ} {φ₁ φ₂ : ℝ → ℝ → ℝ}
    (h₁ : IsViscosityTestFn T φ₁) (h₂ : IsViscosityTestFn T φ₂) :
    IsViscosityTestFn T (fun t x ↦ φ₁ t x + φ₂ t x) := by
  refine ⟨h₁.1.add h₂.1, fun t ht x ↦ (h₁.2.1 t ht x).add (h₂.2.1 t ht x),
    fun t ht ↦ (h₁.2.2.1 t ht).add (h₂.2.2.1 t ht), ?_, ?_⟩
  · refine (h₁.2.2.2.1.add h₂.2.2.2.1).congr fun p hp ↦
      deriv_add (h₁.2.1 p.1 hp.1 p.2) (h₂.2.1 p.1 hp.1 p.2)
  · refine (h₁.2.2.2.2.add h₂.2.2.2.2).congr fun p hp ↦ ?_
    have hd1 : Differentiable ℝ (φ₁ p.1) := (h₁.2.2.1 p.1 hp.1).differentiable (by norm_num)
    have hd2 : Differentiable ℝ (φ₂ p.1) := (h₂.2.2.1 p.1 hp.1).differentiable (by norm_num)
    have hdd1 : Differentiable ℝ (deriv (φ₁ p.1)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp (h₁.2.2.1 p.1 hp.1)).2.2.differentiable (by simp)
    have hdd2 : Differentiable ℝ (deriv (φ₂ p.1)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp (h₂.2.2.1 p.1 hp.1)).2.2.differentiable (by simp)
    dsimp only [Pi.add_apply]
    have heq : deriv (fun x ↦ φ₁ p.1 x + φ₂ p.1 x) =
        fun x ↦ deriv (φ₁ p.1) x + deriv (φ₂ p.1) x := funext fun x ↦ deriv_add (hd1 x) (hd2 x)
    rw [heq, deriv_fun_add (hdd1 p.2) (hdd2 p.2)]

/-- Negation of a viscosity test function. -/
theorem IsViscosityTestFn.neg {T : ℝ} {φ : ℝ → ℝ → ℝ} (hφ : IsViscosityTestFn T φ) :
    IsViscosityTestFn T (fun t x ↦ -φ t x) := by
  refine ⟨hφ.1.neg, fun t ht x ↦ (hφ.2.1 t ht x).neg, fun t ht ↦ (hφ.2.2.1 t ht).neg, ?_, ?_⟩
  · refine hφ.2.2.2.1.neg.congr fun p _ ↦ by dsimp only [Pi.neg_apply]; exact deriv.fun_neg
  · refine hφ.2.2.2.2.neg.congr fun p _ ↦ ?_
    dsimp only [Pi.neg_apply]
    have heq : deriv (fun x ↦ -φ p.1 x) = fun x ↦ -deriv (φ p.1) x := funext fun _ ↦ deriv.fun_neg
    rw [heq]; exact deriv.fun_neg

/-- Difference of two viscosity test functions. -/
theorem IsViscosityTestFn.sub {T : ℝ} {φ₁ φ₂ : ℝ → ℝ → ℝ}
    (h₁ : IsViscosityTestFn T φ₁) (h₂ : IsViscosityTestFn T φ₂) :
    IsViscosityTestFn T (fun t x ↦ φ₁ t x - φ₂ t x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant scalar multiple of a viscosity test function. -/
theorem IsViscosityTestFn.const_mul {T : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsViscosityTestFn T φ) (c : ℝ) : IsViscosityTestFn T (fun t x ↦ c * φ t x) := by
  refine ⟨continuousOn_const.mul hφ.1, fun t ht x ↦ (hφ.2.1 t ht x).const_mul c,
    fun t ht ↦ contDiff_const.mul (hφ.2.2.1 t ht), ?_, ?_⟩
  · refine ((continuousOn_const (c := c)).mul hφ.2.2.2.1).congr fun p _ ↦ deriv_const_mul_field c
  · refine ((continuousOn_const (c := c)).mul hφ.2.2.2.2).congr fun p _ ↦ ?_
    dsimp only [Pi.mul_apply]
    have heq : deriv (fun x ↦ c * φ p.1 x) = fun x ↦ c * deriv (φ p.1) x :=
      funext fun _ ↦ deriv_const_mul_field c
    rw [heq, deriv_const_mul_field c]

/-- Multiplying a viscosity test function by a $C^1$ time weight $a(t)$ preserves admissibility. -/
theorem IsViscosityTestFn.mul_time {T : ℝ} {a : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hφ : IsViscosityTestFn T φ) :
    IsViscosityTestFn T (fun t x ↦ a t * φ t x) := by
  refine ⟨(ha.continuous.comp continuous_fst).continuousOn.mul hφ.1,
    fun t ht x ↦ (ha.differentiable (by simp) t).mul (hφ.2.1 t ht x),
    fun t ht ↦ contDiff_const.mul (hφ.2.2.1 t ht), ?_, ?_⟩
  · have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        deriv a p.1 * φ p.1 p.2 + a p.1 * deriv (fun s ↦ φ s p.2) p.1)
        (Set.Ioc 0 T ×ˢ Set.univ) :=
      (((ha.continuous_deriv (by simp)).comp continuous_fst).continuousOn.mul
        (hφ.1.mono (Set.prod_mono Set.Ioc_subset_Icc_self subset_rfl))).add
        ((ha.continuous.comp continuous_fst).continuousOn.mul hφ.2.2.2.1)
    refine hcont.congr fun p hp ↦
      deriv_fun_mul (ha.differentiable (by simp) p.1) (hφ.2.1 p.1 hp.1 p.2)
  · refine ((ha.continuous.comp continuous_fst).continuousOn.mul hφ.2.2.2.2).congr fun p _ ↦ ?_
    dsimp only [Pi.mul_apply]
    have heq : deriv (fun x ↦ a p.1 * φ p.1 x) = fun x ↦ a p.1 * deriv (φ p.1) x :=
      funext fun _ ↦ deriv_const_mul_field (a p.1)
    rw [heq, deriv_const_mul_field (a p.1)]; rfl

/-- Spatial translation preserves viscosity test functions. -/
theorem IsViscosityTestFn.translate_space {T : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsViscosityTestFn T φ) (h : ℝ) : IsViscosityTestFn T (fun t x ↦ φ t (x + h)) := by
  let shift : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + h)
  have hshift_cont : Continuous shift := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hmaps_ioc : Set.MapsTo shift (Set.Ioc 0 T ×ˢ Set.univ) (Set.Ioc 0 T ×ˢ Set.univ) :=
    fun _ hp ↦ ⟨hp.1, trivial⟩
  refine ⟨hφ.1.comp hshift_cont.continuousOn fun _ hp ↦ ⟨hp.1, trivial⟩,
    fun t ht x ↦ hφ.2.1 t ht (x + h),
    fun t ht ↦ (hφ.2.2.1 t ht).comp (contDiff_id.add contDiff_const),
    hφ.2.2.2.1.comp hshift_cont.continuousOn hmaps_ioc, ?_⟩
  refine (hφ.2.2.2.2.comp hshift_cont.continuousOn hmaps_ioc).congr fun p _ ↦ ?_
  dsimp only [Function.comp_def, shift]
  have heq : deriv (fun x ↦ φ p.1 (x + h)) = fun x ↦ deriv (φ p.1) (x + h) :=
    funext fun x ↦ deriv_comp_add_const (φ p.1) h x
  rw [heq, deriv_comp_add_const (deriv (φ p.1)) h p.2]

/-- Smooth time reparametrization preserves viscosity test functions. -/
theorem IsViscosityTestFn.comp_time {T T' : ℝ} {φ : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hφ : IsViscosityTestFn T φ) (hγ : ContDiff ℝ 1 γ)
    (hγ_Icc : ∀ s ∈ Set.Icc 0 T', γ s ∈ Set.Icc 0 T)
    (hγ_Ioc : ∀ s ∈ Set.Ioc 0 T', γ s ∈ Set.Ioc 0 T) :
    IsViscosityTestFn T' (fun s x ↦ φ (γ s) x) := by
  let map : ℝ × ℝ → ℝ × ℝ := fun p ↦ (γ p.1, p.2)
  have hmap_cont : Continuous map := (hγ.continuous.comp continuous_fst).prodMk continuous_snd
  have hmaps_ioc : Set.MapsTo map (Set.Ioc 0 T' ×ˢ Set.univ) (Set.Ioc 0 T ×ˢ Set.univ) :=
    fun p hp ↦ ⟨hγ_Ioc p.1 hp.1, trivial⟩
  refine ⟨hφ.1.comp hmap_cont.continuousOn fun p hp ↦ ⟨hγ_Icc p.1 hp.1, trivial⟩,
    fun s hs x ↦ (hφ.2.1 (γ s) (hγ_Ioc s hs) x).comp s (hγ.differentiable (by simp) s),
    fun s hs ↦ hφ.2.2.1 (γ s) (hγ_Ioc s hs), ?_,
    hφ.2.2.2.2.comp hmap_cont.continuousOn hmaps_ioc⟩
  refine ((hφ.2.2.2.1.comp hmap_cont.continuousOn hmaps_ioc).mul
    ((hγ.continuous_deriv (by simp)).comp continuous_fst).continuousOn).congr fun p hp ↦
      deriv_comp p.1 (hφ.2.1 (γ p.1) (hγ_Ioc p.1 hp.1) p.2) (hγ.differentiable (by simp) p.1)

/-- Jointly $C^2$ functions on $\mathbb{R} \times \mathbb{R}$ are viscosity test functions. -/
theorem isViscosityTestFn_of_contDiff (T : ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) : IsViscosityTestFn T φ := by
  let F : ℝ × ℝ → ℝ := Function.uncurry φ
  have hdt : ∀ p : ℝ × ℝ, HasDerivAt (fun s ↦ φ s p.2) (fderiv ℝ F p (1, 0)) p.1 := fun p ↦ by
    have h1 : HasFDerivAt F (fderiv ℝ F p) p := (hφ.differentiable (by norm_num) p).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    simpa [F, Function.comp_def] using h1.comp_hasDerivAt p.1 h2
  have hdx : ∀ p : ℝ × ℝ, HasDerivAt (φ p.1) (fderiv ℝ F p (0, 1)) p.2 := fun p ↦ by
    have h1 : HasFDerivAt F (fderiv ℝ F p) p := (hφ.differentiable (by norm_num) p).hasFDerivAt
    have h2 : HasDerivAt (fun z : ℝ ↦ (p.1, z)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    simpa [F, Function.comp_def] using h1.comp_hasDerivAt p.2 h2
  let G : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (0, 1)
  have hG : ContDiff ℝ 1 G :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hφ.fderiv_right (m := 1) (by norm_num))
  have hdxx : ∀ p : ℝ × ℝ, HasDerivAt (deriv (φ p.1)) (fderiv ℝ G p (0, 1)) p.2 := fun p ↦ by
    rw [show deriv (φ p.1) = fun z ↦ G (p.1, z) from funext fun z ↦ (hdx (p.1, z)).deriv]
    have h1 : HasFDerivAt G (fderiv ℝ G p) p := (hG.differentiable (by simp) p).hasFDerivAt
    have h2 : HasDerivAt (fun z : ℝ ↦ (p.1, z)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    simpa [Function.comp_def] using h1.comp_hasDerivAt p.2 h2
  refine ⟨hφ.continuous.continuousOn, fun t _ x ↦ (hdt (t, x)).differentiableAt,
    fun t _ ↦ hφ.comp (contDiff_const.prodMk contDiff_id), ?_, ?_⟩
  · have hct : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ F p (1, 0)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp
        (hφ.continuous_fderiv (by norm_num))
    exact hct.continuousOn.congr fun p _ ↦ (hdt p).deriv
  · have hcx : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous).comp
        (hG.continuous_fderiv (by simp))
    exact hcx.continuousOn.congr fun p _ ↦ (hdxx p).deriv

/-! ### Viscosity subsolutions, supersolutions, global solutions, and duality -/

/-- Barles--Imbert viscosity subsolution of $\partial_t u - \mathcal{D}_J[u] - \tilde{f}(u) \le 0$
on a domain $\Omega \subseteq (0, T] \times \mathbb{R}$. -/
def IsNonlocalViscositySubsolOn (J f : ℝ → ℝ) (T : ℝ) (Ω : Set (ℝ × ℝ))
    (u : ℝ → ℝ → ℝ) : Prop :=
  UpperSemicontinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
  (∃ M, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M) ∧
  (∀ t ∈ Set.Ioc 0 T, AEStronglyMeasurable (u t) volume) ∧
  ∀ (φ : ℝ → ℝ → ℝ), IsViscosityTestFn T φ → ∀ t₀ x₀, (t₀, x₀) ∈ Ω →
    (∀ t ∈ Set.Icc 0 T, ∀ x, u t x - φ t x ≤ u t₀ x₀ - φ t₀ x₀) →
    ∀ r > 0, deriv (fun s ↦ φ s x₀) t₀ - nonlocalInnerOp J r (φ t₀) x₀ -
      nonlocalOuterOp J r (u t₀) x₀ - reactionExt f (u t₀ x₀) ≤ 0

theorem isNonlocalViscositySubsolOn_def (J f : ℝ → ℝ) (T : ℝ) (Ω : Set (ℝ × ℝ))
    (u : ℝ → ℝ → ℝ) :
    IsNonlocalViscositySubsolOn J f T Ω u =
      (UpperSemicontinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∃ M, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M) ∧
      (∀ t ∈ Set.Ioc 0 T, AEStronglyMeasurable (u t) volume) ∧
      ∀ (φ : ℝ → ℝ → ℝ), IsViscosityTestFn T φ → ∀ t₀ x₀, (t₀, x₀) ∈ Ω →
        (∀ t ∈ Set.Icc 0 T, ∀ x, u t x - φ t x ≤ u t₀ x₀ - φ t₀ x₀) →
        ∀ r > 0, deriv (fun s ↦ φ s x₀) t₀ - nonlocalInnerOp J r (φ t₀) x₀ -
          nonlocalOuterOp J r (u t₀) x₀ - reactionExt f (u t₀ x₀) ≤ 0) := by rfl

@[grind =] theorem isNonlocalViscositySubsolOn_iff {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)}
    {u : ℝ → ℝ → ℝ} :
    IsNonlocalViscositySubsolOn J f T Ω u ↔
      UpperSemicontinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∃ M, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M) ∧
      (∀ t ∈ Set.Ioc 0 T, AEStronglyMeasurable (u t) volume) ∧
      ∀ (φ : ℝ → ℝ → ℝ), IsViscosityTestFn T φ → ∀ t₀ x₀, (t₀, x₀) ∈ Ω →
        (∀ t ∈ Set.Icc 0 T, ∀ x, u t x - φ t x ≤ u t₀ x₀ - φ t₀ x₀) →
        ∀ r > 0, deriv (fun s ↦ φ s x₀) t₀ - nonlocalInnerOp J r (φ t₀) x₀ -
          nonlocalOuterOp J r (u t₀) x₀ - reactionExt f (u t₀ x₀) ≤ 0 := by rfl

/-- Barles--Imbert viscosity supersolution of $\partial_t v - \mathcal{D}_J[v] - \tilde{f}(v) \ge 0$
on a domain $\Omega \subseteq (0, T] \times \mathbb{R}$. -/
def IsNonlocalViscositySupersolOn (J f : ℝ → ℝ) (T : ℝ) (Ω : Set (ℝ × ℝ))
    (v : ℝ → ℝ → ℝ) : Prop :=
  LowerSemicontinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ) ∧
  (∃ M, ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ M) ∧
  (∀ t ∈ Set.Ioc 0 T, AEStronglyMeasurable (v t) volume) ∧
  ∀ (φ : ℝ → ℝ → ℝ), IsViscosityTestFn T φ → ∀ t₀ x₀, (t₀, x₀) ∈ Ω →
    (∀ t ∈ Set.Icc 0 T, ∀ x, v t₀ x₀ - φ t₀ x₀ ≤ v t x - φ t x) →
    ∀ r > 0, 0 ≤ deriv (fun s ↦ φ s x₀) t₀ - nonlocalInnerOp J r (φ t₀) x₀ -
      nonlocalOuterOp J r (v t₀) x₀ - reactionExt f (v t₀ x₀)

theorem isNonlocalViscositySupersolOn_def (J f : ℝ → ℝ) (T : ℝ) (Ω : Set (ℝ × ℝ))
    (v : ℝ → ℝ → ℝ) :
    IsNonlocalViscositySupersolOn J f T Ω v =
      (LowerSemicontinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∃ M, ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ M) ∧
      (∀ t ∈ Set.Ioc 0 T, AEStronglyMeasurable (v t) volume) ∧
      ∀ (φ : ℝ → ℝ → ℝ), IsViscosityTestFn T φ → ∀ t₀ x₀, (t₀, x₀) ∈ Ω →
        (∀ t ∈ Set.Icc 0 T, ∀ x, v t₀ x₀ - φ t₀ x₀ ≤ v t x - φ t x) →
        ∀ r > 0, 0 ≤ deriv (fun s ↦ φ s x₀) t₀ - nonlocalInnerOp J r (φ t₀) x₀ -
          nonlocalOuterOp J r (v t₀) x₀ - reactionExt f (v t₀ x₀)) := by rfl

@[grind =] theorem isNonlocalViscositySupersolOn_iff {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)}
    {v : ℝ → ℝ → ℝ} :
    IsNonlocalViscositySupersolOn J f T Ω v ↔
      LowerSemicontinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∃ M, ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ M) ∧
      (∀ t ∈ Set.Ioc 0 T, AEStronglyMeasurable (v t) volume) ∧
      ∀ (φ : ℝ → ℝ → ℝ), IsViscosityTestFn T φ → ∀ t₀ x₀, (t₀, x₀) ∈ Ω →
        (∀ t ∈ Set.Icc 0 T, ∀ x, v t₀ x₀ - φ t₀ x₀ ≤ v t x - φ t x) →
        ∀ r > 0, 0 ≤ deriv (fun s ↦ φ s x₀) t₀ - nonlocalInnerOp J r (φ t₀) x₀ -
          nonlocalOuterOp J r (v t₀) x₀ - reactionExt f (v t₀ x₀) := by rfl

/-- Whole-space viscosity subsolution on $(0, T] \times \mathbb{R}$. -/
def IsNonlocalViscositySubsol (J f : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsNonlocalViscositySubsolOn J f T (Set.Ioc 0 T ×ˢ Set.univ) u

theorem isNonlocalViscositySubsol_def (J f : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsNonlocalViscositySubsol J f T u =
      IsNonlocalViscositySubsolOn J f T (Set.Ioc 0 T ×ˢ Set.univ) u := by rfl

@[simp, grind =] theorem isNonlocalViscositySubsol_iff {J f : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsNonlocalViscositySubsol J f T u ↔
      IsNonlocalViscositySubsolOn J f T (Set.Ioc 0 T ×ˢ Set.univ) u := by rfl

/-- Whole-space viscosity supersolution on $(0, T] \times \mathbb{R}$. -/
def IsNonlocalViscositySupersol (J f : ℝ → ℝ) (T : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  IsNonlocalViscositySupersolOn J f T (Set.Ioc 0 T ×ˢ Set.univ) v

theorem isNonlocalViscositySupersol_def (J f : ℝ → ℝ) (T : ℝ) (v : ℝ → ℝ → ℝ) :
    IsNonlocalViscositySupersol J f T v =
      IsNonlocalViscositySupersolOn J f T (Set.Ioc 0 T ×ˢ Set.univ) v := by rfl

@[simp, grind =] theorem isNonlocalViscositySupersol_iff {J f : ℝ → ℝ} {T : ℝ} {v : ℝ → ℝ → ℝ} :
    IsNonlocalViscositySupersol J f T v ↔
      IsNonlocalViscositySupersolOn J f T (Set.Ioc 0 T ×ˢ Set.univ) v := by rfl

/-- Global continuous viscosity solution on $[0, \infty) \times \mathbb{R}$ with initial datum
$u_0$. -/
def IsGlobalNonlocalViscositySol (J f : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ) ∧
  (∀ T > 0, ∃ M, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M) ∧
  (∀ x, u 0 x = u₀ x) ∧
  (∀ T > 0, IsNonlocalViscositySubsol J f T u ∧ IsNonlocalViscositySupersol J f T u)

theorem isGlobalNonlocalViscositySol_def (J f : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsGlobalNonlocalViscositySol J f u₀ u =
      (ContinuousOn (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ T > 0, ∃ M, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M) ∧
      (∀ x, u 0 x = u₀ x) ∧
      (∀ T > 0, IsNonlocalViscositySubsol J f T u ∧ IsNonlocalViscositySupersol J f T u)) := by rfl

@[grind =] theorem isGlobalNonlocalViscositySol_iff {J f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsGlobalNonlocalViscositySol J f u₀ u ↔
      ContinuousOn (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ T > 0, ∃ M, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M) ∧
      (∀ x, u 0 x = u₀ x) ∧
      (∀ T > 0, IsNonlocalViscositySubsol J f T u ∧ IsNonlocalViscositySupersol J f T u) := by rfl

/-- Involution duality between viscosity supersolutions for $f$ and viscosity subsolutions of
$1 - v$ for the reflected reaction $s \mapsto -f(1 - s)$. -/
theorem isNonlocalViscositySupersolOn_iff_subsol_one_sub {J f : ℝ → ℝ} {T : ℝ}
    {Ω : Set (ℝ × ℝ)} {v : ℝ → ℝ → ℝ} :
    IsNonlocalViscositySupersolOn J f T Ω v ↔
      IsNonlocalViscositySubsolOn J (fun s ↦ -f (1 - s)) T Ω (fun t x ↦ 1 - v t x) := by
  have hreac : ∀ s : ℝ, reactionExt (fun r ↦ -f (1 - r)) (1 - s) = -reactionExt f s := fun s ↦ by
    simp only [reactionExt_apply, clamp_one_sub, sub_sub_cancel]
  constructor
  · intro hv
    have husc : UpperSemicontinuousOn (Function.uncurry fun t x ↦ 1 - v t x)
        (Set.Icc 0 T ×ˢ Set.univ) := by
      convert (upperSemicontinuousOn_const (z := (1 : ℝ))).add hv.1.neg using 1
      ext ⟨t, x⟩; simp [Function.uncurry, sub_eq_add_neg]
    obtain ⟨M, hM⟩ := hv.2.1
    refine ⟨husc, ⟨1 + M, fun t ht x ↦ (abs_sub (1 : ℝ) (v t x)).trans
        (by rw [abs_one]; linarith [hM t ht x])⟩,
      fun t ht ↦ aestronglyMeasurable_const.sub (hv.2.2.1 t ht),
      fun φ hφ t₀ x₀ hmem hmax r hr ↦ ?_⟩
    let ψ : ℝ → ℝ → ℝ := fun t x ↦ 1 - φ t x
    have hψ : IsViscosityTestFn T ψ := (isViscosityTestFn_const T 1).sub hφ
    have hmin : ∀ t ∈ Set.Icc 0 T, ∀ x, v t₀ x₀ - ψ t₀ x₀ ≤ v t x - ψ t x := fun t ht x ↦ by
      have h := hmax t ht x; dsimp [ψ]; linarith
    have hineq := hv.2.2.2 ψ hψ t₀ x₀ hmem hmin r hr
    have hdt : deriv (fun s ↦ ψ s x₀) t₀ = -deriv (fun s ↦ φ s x₀) t₀ := deriv_const_sub _
    have hin : nonlocalInnerOp J r (ψ t₀) x₀ = -nonlocalInnerOp J r (φ t₀) x₀ :=
      nonlocalInnerOp_const_sub J r 1 (φ t₀) x₀
    have hout : nonlocalOuterOp J r (fun z ↦ 1 - v t₀ z) x₀ = -nonlocalOuterOp J r (v t₀) x₀ :=
      nonlocalOuterOp_const_sub J r 1 (v t₀) x₀
    rw [hdt, hin] at hineq; rw [hout, hreac]; linarith
  · intro hu
    have hlsc : LowerSemicontinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ) := by
      convert (lowerSemicontinuousOn_const (z := (1 : ℝ))).add hu.1.neg using 1
      ext ⟨t, x⟩; simp [Function.uncurry]
    obtain ⟨M, hM⟩ := hu.2.1
    have hbdd : ∃ M', ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ M' :=
      ⟨1 + M, fun t ht x ↦ by
        rw [show v t x = 1 - (1 - v t x) by ring]
        exact (abs_sub (1 : ℝ) _).trans (by rw [abs_one]; linarith [hM t ht x])⟩
    have hmeas : ∀ t ∈ Set.Ioc 0 T, AEStronglyMeasurable (v t) volume := fun t ht ↦ by
      have hv_eq : v t = fun x ↦ 1 - (1 - v t x) := by ext x; ring
      rw [hv_eq]
      exact aestronglyMeasurable_const.sub (hu.2.2.1 t ht)
    refine ⟨hlsc, hbdd, hmeas, fun φ hφ t₀ x₀ hmem hmin r hr ↦ ?_⟩
    let ψ : ℝ → ℝ → ℝ := fun t x ↦ 1 - φ t x
    have hψ : IsViscosityTestFn T ψ := (isViscosityTestFn_const T 1).sub hφ
    have hmax : ∀ t ∈ Set.Icc 0 T, ∀ x,
        (1 - v t x) - ψ t x ≤ (1 - v t₀ x₀) - ψ t₀ x₀ := fun t ht x ↦ by
      have h := hmin t ht x; dsimp [ψ]; linarith
    have hineq := hu.2.2.2 ψ hψ t₀ x₀ hmem hmax r hr
    have hdt : deriv (fun s ↦ ψ s x₀) t₀ = -deriv (fun s ↦ φ s x₀) t₀ := deriv_const_sub _
    have hin : nonlocalInnerOp J r (ψ t₀) x₀ = -nonlocalInnerOp J r (φ t₀) x₀ :=
      nonlocalInnerOp_const_sub J r 1 (φ t₀) x₀
    have hout : nonlocalOuterOp J r (fun z ↦ 1 - v t₀ z) x₀ = -nonlocalOuterOp J r (v t₀) x₀ :=
      nonlocalOuterOp_const_sub J r 1 (v t₀) x₀
    rw [hdt, hin, hout, hreac] at hineq; linarith

/-- Restriction of a viscosity subsolution to a smaller domain $\Omega' \subseteq \Omega$. -/
theorem IsNonlocalViscositySubsolOn.mono_domain {J f : ℝ → ℝ} {T : ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalViscositySubsolOn J f T Ω u) (hsub : Ω' ⊆ Ω) :
    IsNonlocalViscositySubsolOn J f T Ω' u := by
  exact ⟨hu.1, hu.2.1, hu.2.2.1, fun φ hφ t₀ x₀ hmem hmax r hr ↦
    hu.2.2.2 φ hφ t₀ x₀ (hsub hmem) hmax r hr⟩

/-- Restriction of a viscosity supersolution to a smaller domain $\Omega' \subseteq \Omega$. -/
theorem IsNonlocalViscositySupersolOn.mono_domain {J f : ℝ → ℝ} {T : ℝ}
    {Ω Ω' : Set (ℝ × ℝ)} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalViscositySupersolOn J f T Ω v) (hsub : Ω' ⊆ Ω) :
    IsNonlocalViscositySupersolOn J f T Ω' v := by
  rw [isNonlocalViscositySupersolOn_iff_subsol_one_sub] at hv ⊢
  exact hv.mono_domain hsub

/-! ### Classical-to-viscosity bridges and constant solutions -/

/-- Classical-to-viscosity bridge for subsolutions: a bounded, upper-semicontinuous function on
$[0, T] \times \mathbb{R}$ that is a.e.-measurable in space on $(0, T]$ and satisfies
$\partial_t u - \mathcal{D}_J[u] - \tilde{f}(u) \le 0$ classically at every point of
$\Omega \subseteq (0, T] \times \mathbb{R}$ (with local $C^{1,2}$ regularity) is a viscosity
subsolution on $\Omega$. -/
theorem isNonlocalViscositySubsolOn_of_classical {J f : ℝ → ℝ} {T : ℝ}
    {Ω : Set (ℝ × ℝ)} {u : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (husc : UpperSemicontinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hbdd : ∃ M, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M)
    (hmeas : ∀ t ∈ Set.Ioc 0 T, AEStronglyMeasurable (u t) volume)
    (hdiff : ∀ t₀ x₀, (t₀, x₀) ∈ Ω → DifferentiableAt ℝ (fun s ↦ u s x₀) t₀)
    (hc2 : ∀ t₀ x₀, (t₀, x₀) ∈ Ω → ∃ η > 0, ContDiffOn ℝ 2 (u t₀) (Set.Icc (x₀ - η) (x₀ + η)))
    (hpde : ∀ t₀ x₀, (t₀, x₀) ∈ Ω →
      deriv (fun s ↦ u s x₀) t₀ - nonlocalPVOp J (u t₀) x₀ - reactionExt f (u t₀ x₀) ≤ 0) :
    IsNonlocalViscositySubsolOn J f T Ω u := by
  refine ⟨husc, hbdd, hmeas, fun φ hφ t₀ x₀ hmem hmax r hr ↦ ?_⟩
  have ht₀ : t₀ ∈ Set.Ioc 0 T := (hΩ hmem).1
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht₀
  have hdt : deriv (fun s ↦ φ s x₀) t₀ ≤ deriv (fun s ↦ u s x₀) t₀ := by
    have hnn := deriv_nonneg_of_isMaxOn_Icc ht₀ ((hdiff t₀ x₀ hmem).sub (hφ.2.1 t₀ ht₀ x₀))
      fun s hs ↦ hmax s hs x₀
    rw [deriv_sub (hdiff t₀ x₀ hmem) (hφ.2.1 t₀ ht₀ x₀)] at hnn; linarith
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨η, hη, hu_c2⟩ := hc2 t₀ x₀ hmem
  have hsplit := hJ.nonlocalPVOp_eq_add_scale hr hη (hmeas t₀ ht₀) ⟨M, hM t₀ ht₀_Icc⟩ hu_c2
  let c : ℝ := u t₀ x₀ - φ t₀ x₀
  have hinner_le : nonlocalInnerOp J r (u t₀) x₀ ≤ nonlocalInnerOp J r (φ t₀) x₀ := by
    rw [← nonlocalInnerOp_add_const J r (φ t₀) c x₀]
    refine nonlocalInnerOp_mono_of_contact hJ.nonneg
      (hJ.integrableOn_inner hr hη (hmeas t₀ ht₀) ⟨M, hM t₀ ht₀_Icc⟩ hu_c2)
      (hJ.integrableOn_inner_of_contDiffOn_Icc hr ((hφ.2.2.1 t₀ ht₀).add contDiff_const).contDiffOn)
      (fun y _ ↦ ⟨by linarith [hmax t₀ ht₀_Icc (x₀ + y)], by linarith [hmax t₀ ht₀_Icc (x₀ - y)]⟩)
      (by dsimp [c]; ring)
  linarith [hpde t₀ x₀ hmem]

/-- Classical-to-viscosity bridge for supersolutions: a bounded, lower-semicontinuous function on
$[0, T] \times \mathbb{R}$ that is a.e.-measurable in space on $(0, T]$ and satisfies
$\partial_t v - \mathcal{D}_J[v] - \tilde{f}(v) \ge 0$ classically at every point of
$\Omega \subseteq (0, T] \times \mathbb{R}$ (with local $C^{1,2}$ regularity) is a viscosity
supersolution on $\Omega$. -/
theorem isNonlocalViscositySupersolOn_of_classical {J f : ℝ → ℝ} {T : ℝ}
    {Ω : Set (ℝ × ℝ)} {v : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (hlsc : LowerSemicontinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hbdd : ∃ M, ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ M)
    (hmeas : ∀ t ∈ Set.Ioc 0 T, AEStronglyMeasurable (v t) volume)
    (hdiff : ∀ t₀ x₀, (t₀, x₀) ∈ Ω → DifferentiableAt ℝ (fun s ↦ v s x₀) t₀)
    (hc2 : ∀ t₀ x₀, (t₀, x₀) ∈ Ω → ∃ η > 0, ContDiffOn ℝ 2 (v t₀) (Set.Icc (x₀ - η) (x₀ + η)))
    (hpde : ∀ t₀ x₀, (t₀, x₀) ∈ Ω →
      0 ≤ deriv (fun s ↦ v s x₀) t₀ - nonlocalPVOp J (v t₀) x₀ - reactionExt f (v t₀ x₀)) :
    IsNonlocalViscositySupersolOn J f T Ω v := by
  rw [isNonlocalViscositySupersolOn_iff_subsol_one_sub]
  have husc : UpperSemicontinuousOn (Function.uncurry fun t x ↦ 1 - v t x)
      (Set.Icc 0 T ×ˢ Set.univ) := by
    convert (upperSemicontinuousOn_const (z := (1 : ℝ))).add hlsc.neg using 1
    ext ⟨t, x⟩; simp [Function.uncurry, sub_eq_add_neg]
  obtain ⟨M, hM⟩ := hbdd
  refine isNonlocalViscositySubsolOn_of_classical hJ hΩ husc
    ⟨1 + M, fun t ht x ↦ (abs_sub (1 : ℝ) (v t x)).trans (by rw [abs_one]; linarith [hM t ht x])⟩
    (fun t ht ↦ aestronglyMeasurable_const.sub (hmeas t ht))
    (fun t₀ x₀ hmem ↦ (differentiableAt_const 1).sub (hdiff t₀ x₀ hmem))
    (fun t₀ x₀ hmem ↦ let ⟨η, hη, hc⟩ := hc2 t₀ x₀ hmem; ⟨η, hη, contDiffOn_const.sub hc⟩)
    fun t₀ x₀ hmem ↦ ?_
  have hdt : deriv (fun s ↦ 1 - v s x₀) t₀ = -deriv (fun s ↦ v s x₀) t₀ := deriv_const_sub _
  have hpv : nonlocalPVOp J (fun z ↦ 1 - v t₀ z) x₀ = -nonlocalPVOp J (v t₀) x₀ :=
    nonlocalPVOp_const_sub J 1 (v t₀) x₀
  have hre : reactionExt (fun r ↦ -f (1 - r)) (1 - v t₀ x₀) = -reactionExt f (v t₀ x₀) := by
    simp only [reactionExt_apply, clamp_one_sub, sub_sub_cancel]
  rw [hdt, hpv, hre]; linarith [hpde t₀ x₀ hmem]

/-- A constant $c$ is a viscosity subsolution on $\Omega \subseteq (0, T] \times \mathbb{R}$
whenever $\tilde{f}(c) \ge 0$. -/
theorem isNonlocalViscositySubsolOn_const {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)} {c : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (hc : 0 ≤ reactionExt f c) :
    IsNonlocalViscositySubsolOn J f T Ω (fun _ _ ↦ c) :=
  isNonlocalViscositySubsolOn_of_classical hJ hΩ upperSemicontinuousOn_const
    ⟨|c|, fun _ _ _ ↦ le_rfl⟩ (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ _ ↦ differentiableAt_const c) (fun _ _ _ ↦ ⟨1, zero_lt_one, contDiffOn_const⟩)
    fun _ _ _ ↦ by rw [deriv_const, nonlocalPVOp_const]; linarith

/-- A constant $c$ is a viscosity supersolution on $\Omega \subseteq (0, T] \times \mathbb{R}$
whenever $\tilde{f}(c) \le 0$. -/
theorem isNonlocalViscositySupersolOn_const {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)} {c : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (hc : reactionExt f c ≤ 0) :
    IsNonlocalViscositySupersolOn J f T Ω (fun _ _ ↦ c) :=
  isNonlocalViscositySupersolOn_of_classical hJ hΩ lowerSemicontinuousOn_const
    ⟨|c|, fun _ _ _ ↦ le_rfl⟩ (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ _ _ ↦ differentiableAt_const c) (fun _ _ _ ↦ ⟨1, zero_lt_one, contDiffOn_const⟩)
    fun _ _ _ ↦ by rw [deriv_const, nonlocalPVOp_const]; linarith

/-- When $f(0) = 0$, the constant zero function is a global viscosity solution. -/
theorem isGlobalNonlocalViscositySol_const_zero {J f : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hf0 : f 0 = 0) :
    IsGlobalNonlocalViscositySol J f (fun _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨continuousOn_const, fun _ _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩, fun _ ↦ rfl, fun _ _ ↦
    ⟨isNonlocalViscositySubsolOn_const hJ subset_rfl (by rw [reactionExt_of_nonpos hf0 le_rfl]),
      isNonlocalViscositySupersolOn_const hJ subset_rfl
        (by rw [reactionExt_of_nonpos hf0 le_rfl])⟩⟩

/-- When $f(1) = 0$, the constant one function is a global viscosity solution. -/
theorem isGlobalNonlocalViscositySol_const_one {J f : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hf1 : f 1 = 0) :
    IsGlobalNonlocalViscositySol J f (fun _ ↦ 1) (fun _ _ ↦ 1) :=
  ⟨continuousOn_const, fun _ _ ↦ ⟨1, fun _ _ _ ↦ by simp⟩, fun _ ↦ rfl, fun _ _ ↦
    ⟨isNonlocalViscositySubsolOn_const hJ subset_rfl (by rw [reactionExt_of_one_le hf1 le_rfl]),
      isNonlocalViscositySupersolOn_const hJ subset_rfl
        (by rw [reactionExt_of_one_le hf1 le_rfl])⟩⟩

/-! ### Lattice, clipping, reaction, symmetry, time-shift, and exponential stability -/

/-- Pointwise maximum of two viscosity subsolutions is a viscosity subsolution. -/
theorem IsNonlocalViscositySubsolOn.sup {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)}
    {u₁ u₂ : ℝ → ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (hu₁ : IsNonlocalViscositySubsolOn J f T Ω u₁)
    (hu₂ : IsNonlocalViscositySubsolOn J f T Ω u₂) :
    IsNonlocalViscositySubsolOn J f T Ω (fun t x ↦ max (u₁ t x) (u₂ t x)) := by
  obtain ⟨M₁, hM₁⟩ := hu₁.2.1
  obtain ⟨M₂, hM₂⟩ := hu₂.2.1
  have hbdd : ∀ t ∈ Set.Icc 0 T, ∀ x, |max (u₁ t x) (u₂ t x)| ≤ max M₁ M₂ := fun t ht x ↦ by
    rcases le_total (u₁ t x) (u₂ t x) with h | h
    · rw [max_eq_right h]; exact (hM₂ t ht x).trans (le_max_right _ _)
    · rw [max_eq_left h]; exact (hM₁ t ht x).trans (le_max_left _ _)
  have hmeas : ∀ t ∈ Set.Ioc 0 T, AEStronglyMeasurable (fun x ↦ max (u₁ t x) (u₂ t x)) volume :=
    fun t ht ↦ continuous_sup.comp_aestronglyMeasurable ((hu₁.2.2.1 t ht).prodMk (hu₂.2.2.1 t ht))
  refine ⟨hu₁.1.sup hu₂.1, ⟨max M₁ M₂, hbdd⟩, hmeas, fun φ hφ t₀ x₀ hmem hmax r hr ↦ ?_⟩
  have ht₀ : t₀ ∈ Set.Ioc 0 T := (hΩ hmem).1
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht₀
  rcases le_total (u₂ t₀ x₀) (u₁ t₀ x₀) with h | h
  · have heq : max (u₁ t₀ x₀) (u₂ t₀ x₀) = u₁ t₀ x₀ := max_eq_left h
    have hmax₁ : ∀ t ∈ Set.Icc 0 T, ∀ x, u₁ t x - φ t x ≤ u₁ t₀ x₀ - φ t₀ x₀ := fun t ht x ↦
      (sub_le_sub_right (le_max_left _ _) _).trans
        ((hmax t ht x).trans_eq (by dsimp only; rw [heq]))
    have hout := nonlocalOuterOp_mono_of_contact hJ.nonneg
      (hJ.integrableOn_outer_diff x₀ hr (hu₁.2.2.1 t₀ ht₀) ⟨M₁, hM₁ t₀ ht₀_Icc⟩)
      (hJ.integrableOn_outer_diff x₀ hr (hmeas t₀ ht₀) ⟨max M₁ M₂, hbdd t₀ ht₀_Icc⟩)
      (fun y ↦ le_max_left (u₁ t₀ y) (u₂ t₀ y)) heq.symm
    dsimp only; rw [heq]; linarith [hu₁.2.2.2 φ hφ t₀ x₀ hmem hmax₁ r hr]
  · have heq : max (u₁ t₀ x₀) (u₂ t₀ x₀) = u₂ t₀ x₀ := max_eq_right h
    have hmax₂ : ∀ t ∈ Set.Icc 0 T, ∀ x, u₂ t x - φ t x ≤ u₂ t₀ x₀ - φ t₀ x₀ := fun t ht x ↦
      (sub_le_sub_right (le_max_right _ _) _).trans
        ((hmax t ht x).trans_eq (by dsimp only; rw [heq]))
    have hout := nonlocalOuterOp_mono_of_contact hJ.nonneg
      (hJ.integrableOn_outer_diff x₀ hr (hu₂.2.2.1 t₀ ht₀) ⟨M₂, hM₂ t₀ ht₀_Icc⟩)
      (hJ.integrableOn_outer_diff x₀ hr (hmeas t₀ ht₀) ⟨max M₁ M₂, hbdd t₀ ht₀_Icc⟩)
      (fun y ↦ le_max_right (u₁ t₀ y) (u₂ t₀ y)) heq.symm
    dsimp only; rw [heq]; linarith [hu₂.2.2.2 φ hφ t₀ x₀ hmem hmax₂ r hr]

/-- Pointwise minimum of two viscosity supersolutions is a viscosity supersolution. -/
theorem IsNonlocalViscositySupersolOn.inf {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)}
    {v₁ v₂ : ℝ → ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (hv₁ : IsNonlocalViscositySupersolOn J f T Ω v₁)
    (hv₂ : IsNonlocalViscositySupersolOn J f T Ω v₂) :
    IsNonlocalViscositySupersolOn J f T Ω (fun t x ↦ min (v₁ t x) (v₂ t x)) := by
  rw [isNonlocalViscositySupersolOn_iff_subsol_one_sub] at hv₁ hv₂ ⊢
  have heq : (fun t x ↦ 1 - min (v₁ t x) (v₂ t x)) = fun t x ↦ max (1 - v₁ t x) (1 - v₂ t x) := by
    ext t x; rw [min_def, max_def]; split_ifs <;> linarith
  rw [heq]; exact hv₁.sup hJ hΩ hv₂

/-- Clipping a viscosity subsolution from below at $0$ preserves the subsolution property when
$f(0) = 0$. -/
theorem IsNonlocalViscositySubsolOn.max_zero {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)}
    {u : ℝ → ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) (hf0 : f 0 = 0)
    (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ) (hu : IsNonlocalViscositySubsolOn J f T Ω u) :
    IsNonlocalViscositySubsolOn J f T Ω (fun t x ↦ max (u t x) 0) :=
  hu.sup hJ hΩ (isNonlocalViscositySubsolOn_const hJ hΩ (by rw [reactionExt_of_nonpos hf0 le_rfl]))

/-- Clipping a whole-space viscosity subsolution from below at $0$ when $f(0) = 0$. -/
theorem IsNonlocalViscositySubsol.max_zero {J f : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hf0 : f 0 = 0) (hu : IsNonlocalViscositySubsol J f T u) :
    IsNonlocalViscositySubsol J f T (fun t x ↦ max (u t x) 0) :=
  IsNonlocalViscositySubsolOn.max_zero hJ hf0 subset_rfl hu

/-- Clipping a viscosity supersolution from above at $1$ preserves the supersolution property when
$f(1) = 0$. -/
theorem IsNonlocalViscositySupersolOn.min_one {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)}
    {v : ℝ → ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) (hf1 : f 1 = 0)
    (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ) (hv : IsNonlocalViscositySupersolOn J f T Ω v) :
    IsNonlocalViscositySupersolOn J f T Ω (fun t x ↦ min (v t x) 1) :=
  hv.inf hJ hΩ
    (isNonlocalViscositySupersolOn_const hJ hΩ (by rw [reactionExt_of_one_le hf1 le_rfl]))

/-- Clipping a whole-space viscosity supersolution from above at $1$ when $f(1) = 0$. -/
theorem IsNonlocalViscositySupersol.min_one {J f : ℝ → ℝ} {T : ℝ} {v : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hf1 : f 1 = 0) (hv : IsNonlocalViscositySupersol J f T v) :
    IsNonlocalViscositySupersol J f T (fun t x ↦ min (v t x) 1) :=
  IsNonlocalViscositySupersolOn.min_one hJ hf1 subset_rfl hv

/-- Monotonicity of viscosity subsolutions with respect to the reaction term on $[0, 1]$. -/
theorem IsNonlocalViscositySubsolOn.of_le_reaction {J f₁ f₂ : ℝ → ℝ} {T : ℝ}
    {Ω : Set (ℝ × ℝ)} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalViscositySubsolOn J f₁ T Ω u) (hle : ∀ s ∈ Set.Icc 0 1, f₁ s ≤ f₂ s) :
    IsNonlocalViscositySubsolOn J f₂ T Ω u :=
  ⟨hu.1, hu.2.1, hu.2.2.1, fun φ hφ t₀ x₀ hmem hmax r hr ↦ by
    linarith [hu.2.2.2 φ hφ t₀ x₀ hmem hmax r hr, reactionExt_le_of_le_on_Icc hle (u t₀ x₀)]⟩

/-- Monotonicity of whole-space viscosity subsolutions with respect to the reaction on $[0, 1]$. -/
theorem IsNonlocalViscositySubsol.of_le_reaction {J f₁ f₂ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalViscositySubsol J f₁ T u) (hle : ∀ s ∈ Set.Icc 0 1, f₁ s ≤ f₂ s) :
    IsNonlocalViscositySubsol J f₂ T u :=
  IsNonlocalViscositySubsolOn.of_le_reaction hu hle

/-- Antitonicity of viscosity supersolutions with respect to the reaction term on $[0, 1]$. -/
theorem IsNonlocalViscositySupersolOn.of_le_reaction {J f₁ f₂ : ℝ → ℝ} {T : ℝ}
    {Ω : Set (ℝ × ℝ)} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalViscositySupersolOn J f₂ T Ω v) (hle : ∀ s ∈ Set.Icc 0 1, f₁ s ≤ f₂ s) :
    IsNonlocalViscositySupersolOn J f₁ T Ω v := by
  rw [isNonlocalViscositySupersolOn_iff_subsol_one_sub] at hv ⊢
  exact hv.of_le_reaction fun s hs ↦
    neg_le_neg (hle (1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩)

/-- Antitonicity of whole-space viscosity supersolutions with respect to the reaction on
$[0, 1]$. -/
theorem IsNonlocalViscositySupersol.of_le_reaction {J f₁ f₂ : ℝ → ℝ} {T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalViscositySupersol J f₂ T v) (hle : ∀ s ∈ Set.Icc 0 1, f₁ s ≤ f₂ s) :
    IsNonlocalViscositySupersol J f₁ T v :=
  IsNonlocalViscositySupersolOn.of_le_reaction hv hle

/-- Spatial translation equivariance of viscosity subsolutions on shifted domains. -/
theorem IsNonlocalViscositySubsolOn.translate_space {J f : ℝ → ℝ} {T : ℝ}
    {Ω : Set (ℝ × ℝ)} {u : ℝ → ℝ → ℝ} (hu : IsNonlocalViscositySubsolOn J f T Ω u) (h : ℝ) :
    IsNonlocalViscositySubsolOn J f T {p | (p.1, p.2 + h) ∈ Ω} (fun t x ↦ u t (x + h)) := by
  let shift : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + h)
  have hshift_cont : Continuous shift := continuous_fst.prodMk (continuous_snd.add continuous_const)
  refine ⟨hu.1.comp hshift_cont.continuousOn fun p hp ↦ ⟨hp.1, trivial⟩,
    hu.2.1.imp fun M hM t ht x ↦ hM t ht (x + h),
    fun t ht ↦ (hu.2.2.1 t ht).comp_measurePreserving (measurePreserving_add_right volume h),
    fun φ hφ t₀ x₀ hmem hmax r hr ↦ ?_⟩
  let ψ : ℝ → ℝ → ℝ := fun t x ↦ φ t (x + (-h))
  have hψ : IsViscosityTestFn T ψ := hφ.translate_space (-h)
  have hmax' : ∀ t ∈ Set.Icc 0 T, ∀ x, u t x - ψ t x ≤ u t₀ (x₀ + h) - ψ t₀ (x₀ + h) := by
    intro t ht x
    have h1 := hmax t ht (x - h)
    dsimp only at h1; rw [sub_add_cancel] at h1
    simpa only [ψ, ← sub_eq_add_neg, add_sub_cancel_right] using h1
  have hineq := hu.2.2.2 ψ hψ t₀ (x₀ + h) hmem hmax' r hr
  have hdt : deriv (fun s ↦ ψ s (x₀ + h)) t₀ = deriv (fun s ↦ φ s x₀) t₀ := by simp [ψ]
  have hin : nonlocalInnerOp J r (ψ t₀) (x₀ + h) = nonlocalInnerOp J r (φ t₀) x₀ := by
    simpa [ψ] using nonlocalInnerOp_translate J r (φ t₀) (-h) (x₀ + h)
  have hout : nonlocalOuterOp J r (fun z ↦ u t₀ (z + h)) x₀ =
      nonlocalOuterOp J r (u t₀) (x₀ + h) := nonlocalOuterOp_translate J r (u t₀) h x₀
  rw [hdt, hin, ← hout] at hineq; exact hineq

/-- Spatial translation equivariance of whole-space viscosity subsolutions. -/
theorem IsNonlocalViscositySubsol.translate_space {J f : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalViscositySubsol J f T u) (h : ℝ) :
    IsNonlocalViscositySubsol J f T (fun t x ↦ u t (x + h)) :=
  (IsNonlocalViscositySubsolOn.translate_space hu h).mono_domain fun _ hp ↦ ⟨hp.1, trivial⟩

/-- Spatial translation equivariance of viscosity supersolutions on shifted domains. -/
theorem IsNonlocalViscositySupersolOn.translate_space {J f : ℝ → ℝ} {T : ℝ}
    {Ω : Set (ℝ × ℝ)} {v : ℝ → ℝ → ℝ} (hv : IsNonlocalViscositySupersolOn J f T Ω v) (h : ℝ) :
    IsNonlocalViscositySupersolOn J f T {p | (p.1, p.2 + h) ∈ Ω} (fun t x ↦ v t (x + h)) := by
  rw [isNonlocalViscositySupersolOn_iff_subsol_one_sub] at hv ⊢
  exact hv.translate_space h

/-- Spatial translation equivariance of whole-space viscosity supersolutions. -/
theorem IsNonlocalViscositySupersol.translate_space {J f : ℝ → ℝ} {T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalViscositySupersol J f T v) (h : ℝ) :
    IsNonlocalViscositySupersol J f T (fun t x ↦ v t (x + h)) :=
  (IsNonlocalViscositySupersolOn.translate_space hv h).mono_domain fun _ hp ↦ ⟨hp.1, trivial⟩

/-- Forward time shift of a whole-space viscosity subsolution. -/
theorem IsNonlocalViscositySubsol.shift_time {J f : ℝ → ℝ} {T τ : ℝ} {u : ℝ → ℝ → ℝ}
    (hτ : 0 ≤ τ) (hu : IsNonlocalViscositySubsol J f (T + τ) u) :
    IsNonlocalViscositySubsol J f T (fun t x ↦ u (t + τ) x) := by
  let shift : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + τ, p.2)
  have hshift_cont : Continuous shift := (continuous_fst.add continuous_const).prodMk continuous_snd
  obtain ⟨M, hM⟩ := hu.2.1
  let M' : ℝ := max M 0
  have hM' : ∀ t ∈ Set.Icc 0 (T + τ), ∀ x, |u t x| ≤ M' := fun t ht x ↦
    (hM t ht x).trans (le_max_left _ _)
  refine ⟨hu.1.comp hshift_cont.continuousOn fun p hp ↦
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩,
    ⟨M', fun t ht x ↦ hM' (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x⟩,
    fun t ht ↦ hu.2.2.1 (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun φ hφ t₀ x₀ hmem hmax r hr ↦ ?_⟩
  obtain ⟨γ, θ, hγ_cd, hθ_cd, hγ_mem, hθ_nn, hγ_eq, hθ_hi, hev⟩ :=
    exists_smooth_time_ext_left hmem.1 (le_max_right M 0)
  let ψ : ℝ → ℝ → ℝ := fun s x ↦ φ (γ s) x + θ s
  have hψ : IsViscosityTestFn (T + τ) ψ :=
    (hφ.comp_time hγ_cd (fun s hs ↦ Set.Ioc_subset_Icc_self (hγ_mem s hs))
      (fun s hs ↦ hγ_mem s (Set.Ioc_subset_Icc_self hs))).add (isViscosityTestFn_of_time _ hθ_cd)
  have hev_self := hev.self_of_nhds
  have hψ_at : ∀ x, ψ (t₀ + τ) x = φ t₀ x := fun x ↦ by
    dsimp [ψ]; rw [hev_self.1, hev_self.2]; simp
  have hmax' : ∀ s ∈ Set.Icc 0 (T + τ), ∀ x,
      u s x - ψ s x ≤ u (t₀ + τ) x₀ - ψ (t₀ + τ) x₀ := fun s hs x ↦ by
    rw [hψ_at x₀]
    rcases le_or_gt (τ + t₀ / 2) s with hge | hlt
    · have hst : s - τ ∈ Set.Icc 0 T := ⟨by linarith [hmem.1.1], by linarith [hs.2]⟩
      have h1 := hmax (s - τ) hst x
      dsimp only at h1; rw [sub_add_cancel] at h1
      dsimp [ψ]; rw [hγ_eq s hge]; linarith [hθ_nn s]
    · have hγs := Set.Ioc_subset_Icc_self (hγ_mem s hs)
      have hb1 := hM' s hs x
      have hb2 := hM' (γ s + τ) ⟨by linarith [hγs.1], by linarith [hγs.2]⟩ x
      dsimp [ψ]; rw [hθ_hi s hlt.le]
      linarith [hmax (γ s) hγs x, le_abs_self (u s x), neg_le_abs (u (γ s + τ) x)]
  have hineq := hu.2.2.2 ψ hψ (t₀ + τ) x₀
    ⟨⟨by linarith [hmem.1.1], by linarith [hmem.1.2]⟩, trivial⟩ hmax' r hr
  have hdt : deriv (fun s ↦ ψ s x₀) (t₀ + τ) = deriv (fun s ↦ φ s x₀) t₀ := by
    have hev_fn : (fun s ↦ ψ s x₀) =ᶠ[𝓝 (t₀ + τ)] fun s ↦ φ (s - τ) x₀ := by
      filter_upwards [hev] with s hs; dsimp [ψ]; rw [hs.1, hs.2, add_zero]
    rw [hev_fn.deriv_eq, deriv_comp_sub_const (fun s ↦ φ s x₀) τ (t₀ + τ), add_sub_cancel_right]
  have hin : nonlocalInnerOp J r (ψ (t₀ + τ)) x₀ = nonlocalInnerOp J r (φ t₀) x₀ := by
    rw [show ψ (t₀ + τ) = φ t₀ from funext hψ_at]
  rwa [hdt, hin] at hineq

/-- Forward time shift of a whole-space viscosity supersolution. -/
theorem IsNonlocalViscositySupersol.shift_time {J f : ℝ → ℝ} {T τ : ℝ} {v : ℝ → ℝ → ℝ}
    (hτ : 0 ≤ τ) (hv : IsNonlocalViscositySupersol J f (T + τ) v) :
    IsNonlocalViscositySupersol J f T (fun t x ↦ v (t + τ) x) := by
  rw [isNonlocalViscositySupersol_iff, isNonlocalViscositySupersolOn_iff_subsol_one_sub] at hv ⊢
  exact isNonlocalViscositySubsol_iff.mp
    (IsNonlocalViscositySubsol.shift_time hτ (isNonlocalViscositySubsol_iff.mpr hv))

/-- Restricting a viscosity subsolution to a shorter horizon $T' \le T$ on any domain strictly
before $T'$, i.e. $\Omega \subseteq (0, T') \times \mathbb{R}$. -/
theorem IsNonlocalViscositySubsolOn.mono_time_of_subset_Ioo {J f : ℝ → ℝ} {T' T : ℝ}
    {Ω : Set (ℝ × ℝ)} {u : ℝ → ℝ → ℝ} (hT : T' ≤ T) (hΩ : Ω ⊆ Set.Ioo 0 T' ×ˢ Set.univ)
    (hu : IsNonlocalViscositySubsolOn J f T Ω u) :
    IsNonlocalViscositySubsolOn J f T' Ω u := by
  obtain ⟨M, hM⟩ := hu.2.1
  let M' : ℝ := max M 0
  have hM' : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M' := fun t ht x ↦
    (hM t ht x).trans (le_max_left _ _)
  refine ⟨hu.1.mono (Set.prod_mono (Set.Icc_subset_Icc_right hT) subset_rfl),
    ⟨M', fun t ht x ↦ hM' t ⟨ht.1, ht.2.trans hT⟩ x⟩,
    fun t ht ↦ hu.2.2.1 t ⟨ht.1, ht.2.trans hT⟩, fun φ hφ t₀ x₀ hmem hmax r hr ↦ ?_⟩
  obtain ⟨γ, θ, hγ_cd, hθ_cd, hγ_Icc, hγ_Ioc, hθ_nn, hγ_eq, hθ_hi, hev⟩ :=
    exists_smooth_time_ext_right (T := T) (hΩ hmem).1 (le_max_right M 0)
  let ψ : ℝ → ℝ → ℝ := fun s x ↦ φ (γ s) x + θ s
  have hψ : IsViscosityTestFn T ψ :=
    (hφ.comp_time hγ_cd hγ_Icc hγ_Ioc).add (isViscosityTestFn_of_time T hθ_cd)
  have hev_self := hev.self_of_nhds
  have hψ_at : ∀ x, ψ t₀ x = φ t₀ x := fun x ↦ by dsimp [ψ]; rw [hev_self.1, hev_self.2, add_zero]
  have hmax' : ∀ s ∈ Set.Icc 0 T, ∀ x, u s x - ψ s x ≤ u t₀ x₀ - ψ t₀ x₀ := fun s hs x ↦ by
    rw [hψ_at x₀]
    rcases le_or_gt s (t₀ + (T' - t₀) / 2) with hle | hgt
    · have hs' : s ∈ Set.Icc 0 T' := ⟨hs.1, by linarith [(hΩ hmem).1.2]⟩
      dsimp [ψ]; rw [hγ_eq s hle]; linarith [hmax s hs' x, hθ_nn s]
    · have hγs := hγ_Icc s hs
      have hb1 := hM' s hs x
      have hb2 := hM' (γ s) ⟨hγs.1, hγs.2.trans hT⟩ x
      dsimp [ψ]; rw [hθ_hi s hgt.le]
      linarith [hmax (γ s) hγs x, le_abs_self (u s x), neg_le_abs (u (γ s) x)]
  have hineq := hu.2.2.2 ψ hψ t₀ x₀ hmem hmax' r hr
  have hdt : deriv (fun s ↦ ψ s x₀) t₀ = deriv (fun s ↦ φ s x₀) t₀ := by
    have hev_fn : (fun s ↦ ψ s x₀) =ᶠ[𝓝 t₀] fun s ↦ φ s x₀ := by
      filter_upwards [hev] with s hs; dsimp [ψ]; rw [hs.1, hs.2, add_zero]
    exact hev_fn.deriv_eq
  have hin : nonlocalInnerOp J r (ψ t₀) x₀ = nonlocalInnerOp J r (φ t₀) x₀ := by
    rw [show ψ t₀ = φ t₀ from funext hψ_at]
  rwa [hdt, hin] at hineq

/-- Restricting a viscosity supersolution to a shorter horizon $T' \le T$ on any domain strictly
before $T'$, i.e. $\Omega \subseteq (0, T') \times \mathbb{R}$. -/
theorem IsNonlocalViscositySupersolOn.mono_time_of_subset_Ioo {J f : ℝ → ℝ} {T' T : ℝ}
    {Ω : Set (ℝ × ℝ)} {v : ℝ → ℝ → ℝ} (hT : T' ≤ T) (hΩ : Ω ⊆ Set.Ioo 0 T' ×ˢ Set.univ)
    (hv : IsNonlocalViscositySupersolOn J f T Ω v) :
    IsNonlocalViscositySupersolOn J f T' Ω v := by
  rw [isNonlocalViscositySupersolOn_iff_subsol_one_sub] at hv ⊢
  exact hv.mono_time_of_subset_Ioo hT hΩ

/-- Additive exponential-Lipschitz perturbation of a viscosity subsolution: if $f$ is
$L_f$-Lipschitz on $[0, 1]$ and $\varepsilon \ge 0$, then $u(t, x) - e^{L_f t} \varepsilon$ is a
viscosity subsolution on $\Omega \subseteq (0, T] \times \mathbb{R}$. -/
theorem IsNonlocalViscositySubsolOn.sub_exp_mul {J f : ℝ → ℝ} {Lf : ℝ≥0} {T : ℝ}
    {Ω : Set (ℝ × ℝ)} {u : ℝ → ℝ → ℝ} {ε : ℝ}
    (hLf : LipschitzOnWith Lf f (Set.Icc 0 1)) (hε : 0 ≤ ε)
    (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ) (hu : IsNonlocalViscositySubsolOn J f T Ω u) :
    IsNonlocalViscositySubsolOn J f T Ω (fun t x ↦ u t x - Real.exp ((Lf : ℝ) * t) * ε) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp ((Lf : ℝ) * t) * ε
  have hg_cd : ContDiff ℝ 1 g :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
  have hg_deriv : ∀ t, HasDerivAt g ((Lf : ℝ) * g t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).const_mul (Lf : ℝ)).exp.mul_const ε
    simpa [g, mul_comm, mul_left_comm, mul_assoc] using h1
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ mul_nonneg (Real.exp_pos _).le hε
  obtain ⟨M, hM⟩ := hu.2.1
  have hbdd : ∃ M', ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x - g t| ≤ M' := by
    refine ⟨M + Real.exp ((Lf : ℝ) * max T 0) * ε, fun t ht x ↦ ?_⟩
    have hg_le : g t ≤ Real.exp ((Lf : ℝ) * max T 0) * ε :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left T 0)) Lf.coe_nonneg)) hε
    exact (abs_sub _ _).trans (add_le_add (hM t ht x) (by rwa [abs_of_nonneg (hg_nn t)]))
  have husc : UpperSemicontinuousOn (Function.uncurry fun t x ↦ u t x - g t)
      (Set.Icc 0 T ×ˢ Set.univ) := by
    convert hu.1.add (hg_cd.continuous.comp continuous_fst).neg.continuousOn.upperSemicontinuousOn
      using 1
    ext ⟨t, x⟩; simp [Function.uncurry, sub_eq_add_neg]
  refine ⟨husc, hbdd, fun t ht ↦ (hu.2.2.1 t ht).sub aestronglyMeasurable_const,
    fun φ hφ t₀ x₀ hmem hmax r hr ↦ ?_⟩
  let ψ : ℝ → ℝ → ℝ := fun t x ↦ φ t x + g t
  have hψ : IsViscosityTestFn T ψ := hφ.add (isViscosityTestFn_of_time T hg_cd)
  have hmax' : ∀ t ∈ Set.Icc 0 T, ∀ x, u t x - ψ t x ≤ u t₀ x₀ - ψ t₀ x₀ := fun t ht x ↦ by
    have h := hmax t ht x; dsimp [ψ]; linarith
  have hineq := hu.2.2.2 ψ hψ t₀ x₀ hmem hmax' r hr
  have hdt : deriv (fun s ↦ ψ s x₀) t₀ = deriv (fun s ↦ φ s x₀) t₀ + (Lf : ℝ) * g t₀ := by
    dsimp only [ψ]
    rw [deriv_fun_add (hφ.2.1 t₀ (hΩ hmem).1 x₀) (hg_deriv t₀).differentiableAt,
      (hg_deriv t₀).deriv]
  have hin : nonlocalInnerOp J r (ψ t₀) x₀ = nonlocalInnerOp J r (φ t₀) x₀ :=
    nonlocalInnerOp_add_const J r (φ t₀) (g t₀) x₀
  have hout : nonlocalOuterOp J r (fun z ↦ u t₀ z - g t₀) x₀ = nonlocalOuterOp J r (u t₀) x₀ := by
    simpa [sub_eq_add_neg] using nonlocalOuterOp_add_const J r (u t₀) (-g t₀) x₀
  have hlip : reactionExt f (u t₀ x₀) - reactionExt f (u t₀ x₀ - g t₀) ≤ (Lf : ℝ) * g t₀ := by
    have h1 := (le_abs_self _).trans (abs_reactionExt_sub_le hLf (u t₀ x₀) (u t₀ x₀ - g t₀))
    simpa [sub_sub_cancel, abs_of_nonneg (hg_nn t₀)] using h1
  rw [hdt, hin] at hineq; rw [hout]; linarith

/-- Additive exponential-Lipschitz perturbation of a whole-space viscosity subsolution. -/
theorem IsNonlocalViscositySubsol.sub_exp_mul {J f : ℝ → ℝ} {Lf : ℝ≥0} {T : ℝ}
    {u : ℝ → ℝ → ℝ} {ε : ℝ} (hLf : LipschitzOnWith Lf f (Set.Icc 0 1)) (hε : 0 ≤ ε)
    (hu : IsNonlocalViscositySubsol J f T u) :
    IsNonlocalViscositySubsol J f T (fun t x ↦ u t x - Real.exp ((Lf : ℝ) * t) * ε) :=
  IsNonlocalViscositySubsolOn.sub_exp_mul hLf hε subset_rfl hu

/-- Additive exponential-Lipschitz perturbation of a viscosity supersolution: if $f$ is
$L_f$-Lipschitz on $[0, 1]$ and $\varepsilon \ge 0$, then $v(t, x) + e^{L_f t} \varepsilon$ is a
viscosity supersolution on $\Omega \subseteq (0, T] \times \mathbb{R}$. -/
theorem IsNonlocalViscositySupersolOn.add_exp_mul {J f : ℝ → ℝ} {Lf : ℝ≥0} {T : ℝ}
    {Ω : Set (ℝ × ℝ)} {v : ℝ → ℝ → ℝ} {ε : ℝ}
    (hLf : LipschitzOnWith Lf f (Set.Icc 0 1)) (hε : 0 ≤ ε)
    (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ) (hv : IsNonlocalViscositySupersolOn J f T Ω v) :
    IsNonlocalViscositySupersolOn J f T Ω (fun t x ↦ v t x + Real.exp ((Lf : ℝ) * t) * ε) := by
  rw [isNonlocalViscositySupersolOn_iff_subsol_one_sub] at hv ⊢
  have hLf' : LipschitzOnWith Lf (fun s ↦ -f (1 - s)) (Set.Icc 0 1) := by
    intro s₁ hs₁ s₂ hs₂
    have h1 := hLf ⟨sub_nonneg.mpr hs₁.2, sub_le_self 1 hs₁.1⟩
      ⟨sub_nonneg.mpr hs₂.2, sub_le_self 1 hs₂.1⟩
    rw [edist_neg_neg]
    simpa only [edist_dist, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm] using h1
  have heq : (fun t x ↦ 1 - (v t x + Real.exp ((Lf : ℝ) * t) * ε)) =
      fun t x ↦ (1 - v t x) - Real.exp ((Lf : ℝ) * t) * ε := by ext t x; ring
  rw [heq]; exact hv.sub_exp_mul hLf' hε hΩ

/-- Additive exponential-Lipschitz perturbation of a whole-space viscosity supersolution. -/
theorem IsNonlocalViscositySupersol.add_exp_mul {J f : ℝ → ℝ} {Lf : ℝ≥0} {T : ℝ}
    {v : ℝ → ℝ → ℝ} {ε : ℝ} (hLf : LipschitzOnWith Lf f (Set.Icc 0 1)) (hε : 0 ≤ ε)
    (hv : IsNonlocalViscositySupersol J f T v) :
    IsNonlocalViscositySupersol J f T (fun t x ↦ v t x + Real.exp ((Lf : ℝ) * t) * ε) :=
  IsNonlocalViscositySupersolOn.add_exp_mul hLf hε subset_rfl hv

end NonlocalPropagation
