module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
public import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
public import TauCeti.Analysis.Convex.Subdifferential.MaxFormula
public import TauCeti.Analysis.Convex.Subdifferential.Nonempty
public import TauCeti.Analysis.Convex.Subdifferential.Quadratic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Liminf
import TauCeti.Analysis.LocallyConvex.WeakSpace.Norm
import TauCeti.Analysis.LocallyConvex.WeakSpace.RestrictScalars

/-!
# Strongly Convex Extended-Real Functionals on Banach Spaces

This module develops the theory of $c_0$-strongly convex extended-real functionals
$f : X \to (-\infty, +\infty]$ on real seminormed, normed, and Banach spaces $X$, without any
reflexivity or Hilbert-space assumption on $X$.

## Main declarations

* `ConvexAnalysis.IsBanachStronglyConvexWith`: $c_0$-strong convexity of an extended-real functional
  $f : X \to \overline{\mathbb{R}}$, combining exclusion of $\bot$, convexity of the real epigraph,
  and the segment inequality
  $f(\gamma x + (1 - \gamma) x') + c_0 \gamma (1 - \gamma) \|x - x'\|^2 \le
  \gamma f(x) + (1 - \gamma) f(x')$ on the effective domain $\{x \mid f(x) \ne \top\}$.
* `ConvexAnalysis.IsBanachStronglyConvexWith.strongConvexOn_toReal`,
  `ConvexAnalysis.isBanachStronglyConvexWith_iff_strongConvexOn`,
  `ConvexAnalysis.isBanachStronglyConvexWith_coe_iff`: bridges between `IsBanachStronglyConvexWith
  c₀` and
  `StrongConvexOn _ (2 * c₀)`.
* `ConvexAnalysis.IsBanachStronglyConvexWith.mono`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.of_convex_epigraph`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.add`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.add_of_convex_epigraph`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.const_mul`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.add_dual`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.sub_dual`: algebraic stability under parameter
  decrease, sum,
  positive scaling, and continuous linear tilts in `StrongDual ℝ X`.
* `ConvexAnalysis.dualBregmanDiv`, `ConvexAnalysis.dualBregmanDivReal`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.norm_sub_sq_le_dualBregmanDivReal`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.coe_mul_norm_sub_sq_le_dualBregmanDiv`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.two_mul_norm_sub_sq_le_sub_apply`: dual-paired Bregman
  divergence, quadratic Bregman lower bound, and $(2 c_0)$-strong monotonicity of
  `subdifferential (topDualPairing ℝ X).flip f`.
* `ConvexAnalysis.IsBanachStronglyConvexWith.exists_quadratic_lower_bound`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.exists_forall_coe_le`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.mul_norm_sub_sq_le_of_isMinOn`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.existsUnique_isMinOn`: global quadratic coercivity,
  finite
  lower bound, quadratic growth at constrained minimizers, and existence and uniqueness of
  constrained minimizers on arbitrary real Banach spaces via Cauchy minimizing sequences.
* `ConvexAnalysis.IsBanachStronglyConvexWith.tendsto_of_tendsto_weak_of_tendsto`,
  `ConvexAnalysis.IsBanachStronglyConvexWith.tendsto_of_tendsto_weak_of_tendsto_toReal`,
  `ConvexAnalysis.tendsto_apply_of_isCompact_toWeakSpace_sublevel`,
  `ConvexAnalysis.tendsto_toReal_apply_of_isCompact_toWeakSpace_sublevel`: the functional Kadec
  property
  converting weak convergence plus value convergence into norm convergence, and variational value
  convergence under weakly compact sublevel sets.
* `ConvexAnalysis.isBanachStronglyConvexWith_half_norm_sq`,
  `ConvexAnalysis.isBanachStronglyConvexWith_zero_exp_real`,
  `ConvexAnalysis.not_exists_isMinOn_exp_real`: concrete positive witness on inner product spaces
  and
  sharpness counterexample showing $c_0 > 0$ is indispensable for minimizer attainment.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

open TauCeti

namespace ConvexAnalysis

/-! ### Extended-real strong convexity and algebraic stability -/

section DefsAndCalculus

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- An extended-real functional `f : X → EReal` on a real seminormed space `X` is `c₀`-strongly
convex if `f` never takes the value `⊥`, its real epigraph `{p : X × ℝ | f p.1 ≤ p.2}` is convex,
and `f (γ • x + (1 - γ) • x') + c₀ * γ * (1 - γ) * ‖x - x'‖ ^ 2 ≤ γ * (f x).toReal +
(1 - γ) * (f x').toReal` holds for all `x, x'` in `{x | f x ≠ ⊤}` and all `γ ∈ [0, 1]`. -/
def IsBanachStronglyConvexWith (c₀ : ℝ) (f : X → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} ∧
    ∀ ⦃x x' : X⦄, f x ≠ ⊤ → f x' ≠ ⊤ → ∀ ⦃γ : ℝ⦄, 0 ≤ γ → γ ≤ 1 →
      f (γ • x + (1 - γ) • x') + ((c₀ * γ * (1 - γ) * ‖x - x'‖ ^ 2 : ℝ) : EReal) ≤
        ((γ * (f x).toReal + (1 - γ) * (f x').toReal : ℝ) : EReal)

/-- Defining formula for `ConvexAnalysis.IsBanachStronglyConvexWith`. -/
theorem isBanachStronglyConvexWith_def (c₀ : ℝ) (f : X → EReal) :
    IsBanachStronglyConvexWith c₀ f =
      ((∀ x, f x ≠ ⊥) ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} ∧
        ∀ ⦃x x' : X⦄, f x ≠ ⊤ → f x' ≠ ⊤ → ∀ ⦃γ : ℝ⦄, 0 ≤ γ → γ ≤ 1 →
          f (γ • x + (1 - γ) • x') + ((c₀ * γ * (1 - γ) * ‖x - x'‖ ^ 2 : ℝ) : EReal) ≤
            ((γ * (f x).toReal + (1 - γ) * (f x').toReal : ℝ) : EReal)) :=
  rfl

@[simp, grind =]
theorem isBanachStronglyConvexWith_iff {c₀ : ℝ} {f : X → EReal} :
    IsBanachStronglyConvexWith c₀ f ↔
      (∀ x, f x ≠ ⊥) ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} ∧
        ∀ ⦃x x' : X⦄, f x ≠ ⊤ → f x' ≠ ⊤ → ∀ ⦃γ : ℝ⦄, 0 ≤ γ → γ ≤ 1 →
          f (γ • x + (1 - γ) • x') + ((c₀ * γ * (1 - γ) * ‖x - x'‖ ^ 2 : ℝ) : EReal) ≤
            ((γ * (f x).toReal + (1 - γ) * (f x').toReal : ℝ) : EReal) :=
  Iff.rfl

/-- A `c₀`-strongly convex extended-real functional never takes the value `⊥`. -/
theorem IsBanachStronglyConvexWith.ne_bot {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) (x : X) : f x ≠ ⊥ :=
  hf.1 x

/-- A `c₀`-strongly convex extended-real functional has convex real epigraph. -/
theorem IsBanachStronglyConvexWith.convex_epigraph {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} :=
  hf.2.1

/-- The effective domain `{x : X | f x ≠ ⊤}` of a `c₀`-strongly convex functional is convex. -/
theorem IsBanachStronglyConvexWith.convex_dom {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) : Convex ℝ {x : X | f x ≠ ⊤} :=
  convex_setOf_ne_top hf.convex_epigraph

/-- The real representative `x ↦ (f x).toReal` of a `c₀`-strongly convex functional is convex on
the effective domain `{x : X | f x ≠ ⊤}`. -/
theorem IsBanachStronglyConvexWith.convexOn_toReal {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) :
    ConvexOn ℝ {x : X | f x ≠ ⊤} (fun x ↦ (f x).toReal) :=
  TauCeti.convexOn_toReal hf.convex_epigraph hf.ne_bot

/-- Real-representative form of the `c₀`-strong convexity inequality on `{x : X | f x ≠ ⊤}`. -/
theorem IsBanachStronglyConvexWith.toReal_combo_add_le {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) {x x' : X} (hx : f x ≠ ⊤) (hx' : f x' ≠ ⊤)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (f (γ • x + (1 - γ) • x')).toReal + c₀ * γ * (1 - γ) * ‖x - x'‖ ^ 2 ≤
      γ * (f x).toReal + (1 - γ) * (f x').toReal := by
  have hz : f (γ • x + (1 - γ) • x') ≠ ⊤ :=
    hf.convex_dom hx hx' hγ0 (sub_nonneg.2 hγ1) (add_sub_cancel γ 1)
  have hle := hf.2.2 hx hx' hγ0 hγ1
  rw [← EReal.coe_toReal hz (hf.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Midpoint `c₀`-strong convexity inequality in real-representative form:
`(f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x')).toReal + (c₀ / 4) * ‖x - x'‖ ^ 2 ≤
(1 / 2) * (f x).toReal + (1 / 2) * (f x').toReal`. -/
theorem IsBanachStronglyConvexWith.toReal_midpoint_add_le {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) {x x' : X} (hx : f x ≠ ⊤) (hx' : f x' ≠ ⊤) :
    (f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x')).toReal + (c₀ / 4) * ‖x - x'‖ ^ 2 ≤
      (1 / 2) * (f x).toReal + (1 / 2) * (f x').toReal := by
  have hseg := hf.toReal_combo_add_le hx hx' (γ := 1 / 2) (by norm_num) (by norm_num)
  have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hquarter : c₀ * (1 / 2) * (1 / 2) * ‖x - x'‖ ^ 2 = (c₀ / 4) * ‖x - x'‖ ^ 2 := by ring
  rw [h12] at hseg
  rw [hquarter] at hseg
  exact hseg

/-- Monotonicity of `IsBanachStronglyConvexWith` in the strong-convexity modulus. -/
theorem IsBanachStronglyConvexWith.mono {c₁ c₂ : ℝ} {f : X → EReal} (hc : c₁ ≤ c₂)
    (hf : IsBanachStronglyConvexWith c₂ f) : IsBanachStronglyConvexWith c₁ f := by
  refine ⟨hf.ne_bot, hf.convex_epigraph, fun x x' hx hx' γ hγ0 hγ1 ↦ ?_⟩
  have h1 : 0 ≤ 1 - γ := sub_nonneg.2 hγ1
  have hmod : c₁ * γ * (1 - γ) * ‖x - x'‖ ^ 2 ≤ c₂ * γ * (1 - γ) * ‖x - x'‖ ^ 2 := by
    gcongr
  exact (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hmod)).trans (hf.2.2 hx hx' hγ0 hγ1)

/-- Every extended-real functional `f : X → EReal` avoiding `⊥` with convex real epigraph is
`0`-strongly convex. -/
theorem IsBanachStronglyConvexWith.of_convex_epigraph {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2}) :
    IsBanachStronglyConvexWith 0 f := by
  refine ⟨hbot, hconv, fun x x' hx hx' γ hγ0 hγ1 ↦ ?_⟩
  simpa using le_coe_of_convex_epigraph hconv hx hx' hγ0 (sub_nonneg.2 hγ1) (add_sub_cancel γ 1)

private lemma add_ne_top_iff_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hat, hbt⟩ ↦ EReal.add_ne_top hat hbt⟩
  · rintro rfl
    exact h (EReal.top_add_of_ne_bot hb)
  · rintro rfl
    exact h (EReal.add_top_of_ne_bot ha)

/-- Adding a `c₁`-strongly convex and a `c₂`-strongly convex extended-real functional yields a
`(c₁ + c₂)`-strongly convex functional. -/
theorem IsBanachStronglyConvexWith.add {c₁ c₂ : ℝ} {f₁ f₂ : X → EReal}
    (hf₁ : IsBanachStronglyConvexWith c₁ f₁) (hf₂ : IsBanachStronglyConvexWith c₂ f₂) :
    IsBanachStronglyConvexWith (c₁ + c₂) (fun x ↦ f₁ x + f₂ x) := by
  have hbot : ∀ x, f₁ x + f₂ x ≠ ⊥ := fun x ↦
    (EReal.add_ne_bot_iff.2 ⟨hf₁.ne_bot x, hf₂.ne_bot x⟩)
  have hepi : Convex ℝ {p : X × ℝ | f₁ p.1 + f₂ p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
    have htop₁ : f₁ p₁.1 + f₂ p₁.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₁
    have htop₂ : f₁ p₂.1 + f₂ p₂.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₂
    obtain ⟨h11, h12⟩ := (add_ne_top_iff_of_ne_bot (hf₁.ne_bot _) (hf₂.ne_bot _)).1 htop₁
    obtain ⟨h21, h22⟩ := (add_ne_top_iff_of_ne_bot (hf₁.ne_bot _) (hf₂.ne_bot _)).1 htop₂
    have hr₁ : (f₁ p₁.1).toReal + (f₂ p₁.1).toReal ≤ p₁.2 := by
      rwa [← EReal.coe_toReal h11 (hf₁.ne_bot _), ← EReal.coe_toReal h12 (hf₂.ne_bot _),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁
    have hr₂ : (f₁ p₂.1).toReal + (f₂ p₂.1).toReal ≤ p₂.2 := by
      rwa [← EReal.coe_toReal h21 (hf₁.ne_bot _), ← EReal.coe_toReal h22 (hf₂.ne_bot _),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₂
    have hc₁ := le_coe_of_convex_epigraph hf₁.convex_epigraph h11 h21 ha hb hab
    have hc₂ := le_coe_of_convex_epigraph hf₂.convex_epigraph h12 h22 ha hb hab
    refine (add_le_add hc₁ hc₂).trans ?_
    rw [← EReal.coe_add]
    exact EReal.coe_le_coe_iff.2 (by dsimp; nlinarith)
  refine ⟨hbot, hepi, fun x x' hx hx' γ hγ0 hγ1 ↦ ?_⟩
  obtain ⟨hx1, hx2⟩ := (add_ne_top_iff_of_ne_bot (hf₁.ne_bot x) (hf₂.ne_bot x)).1 hx
  obtain ⟨hx'1, hx'2⟩ := (add_ne_top_iff_of_ne_bot (hf₁.ne_bot x') (hf₂.ne_bot x')).1 hx'
  have hz1 : f₁ (γ • x + (1 - γ) • x') ≠ ⊤ :=
    hf₁.convex_dom hx1 hx'1 hγ0 (sub_nonneg.2 hγ1) (add_sub_cancel γ 1)
  have hz2 : f₂ (γ • x + (1 - γ) • x') ≠ ⊤ :=
    hf₂.convex_dom hx2 hx'2 hγ0 (sub_nonneg.2 hγ1) (add_sub_cancel γ 1)
  have htr_x : (f₁ x + f₂ x).toReal = (f₁ x).toReal + (f₂ x).toReal :=
    EReal.toReal_add hx1 (hf₁.ne_bot x) hx2 (hf₂.ne_bot x)
  have htr_x' : (f₁ x' + f₂ x').toReal = (f₁ x').toReal + (f₂ x').toReal :=
    EReal.toReal_add hx'1 (hf₁.ne_bot x') hx'2 (hf₂.ne_bot x')
  have e₁ := hf₁.toReal_combo_add_le hx1 hx'1 hγ0 hγ1
  have e₂ := hf₂.toReal_combo_add_le hx2 hx'2 hγ0 hγ1
  dsimp only
  rw [← EReal.coe_toReal hz1 (hf₁.ne_bot _), ← EReal.coe_toReal hz2 (hf₂.ne_bot _),
    ← EReal.coe_add, ← EReal.coe_add, htr_x, htr_x', EReal.coe_le_coe_iff]
  linarith

/-- Adding an extended-real functional `g` avoiding `⊥` with convex real epigraph preserves
`c₀`-strong convexity. -/
theorem IsBanachStronglyConvexWith.add_of_convex_epigraph {c₀ : ℝ} {f g : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) (hg_bot : ∀ x, g x ≠ ⊥)
    (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) :
    IsBanachStronglyConvexWith c₀ (fun x ↦ f x + g x) := by
  simpa using hf.add (of_convex_epigraph hg_bot hg_conv)

/-- Scaling a `c₀`-strongly convex functional by `α > 0` produces an `(α * c₀)`-strongly convex
functional. -/
theorem IsBanachStronglyConvexWith.const_mul {c₀ α : ℝ} (hα : 0 < α) {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) :
    IsBanachStronglyConvexWith (α * c₀) (fun x ↦ (α : EReal) * f x) := by
  have hbot : ∀ x, (α : EReal) * f x ≠ ⊥ := fun x ↦
    (EReal.mul_ne_bot (α : EReal) (f x)).2
      ⟨.inl (EReal.coe_ne_bot α), .inr (hf.ne_bot x), .inl (EReal.coe_ne_top α),
        .inl (EReal.coe_nonneg.2 hα.le)⟩
  have hepi : Convex ℝ {p : X × ℝ | (α : EReal) * f p.1 ≤ p.2} :=
    (convex_epigraph_coe_mul_iff hα f).2 hf.convex_epigraph
  refine ⟨hbot, hepi, fun x x' hx hx' γ hγ0 hγ1 ↦ ?_⟩
  have hfx : f x ≠ ⊤ := EReal.ne_top_of_coe_mul_ne_top hα hx
  have hfx' : f x' ≠ ⊤ := EReal.ne_top_of_coe_mul_ne_top hα hx'
  have hfz : f (γ • x + (1 - γ) • x') ≠ ⊤ :=
    hf.convex_dom hfx hfx' hγ0 (sub_nonneg.2 hγ1) (add_sub_cancel γ 1)
  have htr (z : X) (hz : f z ≠ ⊤) : ((α : EReal) * f z).toReal = α * (f z).toReal := by
    conv_lhs => rw [← EReal.coe_toReal hz (hf.ne_bot z), ← EReal.coe_mul, EReal.toReal_coe]
  have hcoe_z : (α : EReal) * f (γ • x + (1 - γ) • x') =
      ((α * (f (γ • x + (1 - γ) • x')).toReal : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hfz (hf.ne_bot _), ← EReal.coe_mul]
  dsimp only
  rw [hcoe_z, htr x hfx, htr x' hfx', ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hseg := mul_le_mul_of_nonneg_left (hf.toReal_combo_add_le hfx hfx' hγ0 hγ1) hα.le
  linarith

/-- Adding a continuous linear functional `ℓ : StrongDual ℝ X` preserves `c₀`-strong convexity. -/
theorem IsBanachStronglyConvexWith.add_dual {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) (ℓ : StrongDual ℝ X) :
    IsBanachStronglyConvexWith c₀ (fun x ↦ f x + (ℓ x : EReal)) := by
  refine hf.add_of_convex_epigraph (fun _ ↦ EReal.coe_ne_bot _) ?_
  have hlin : ConvexOn ℝ Set.univ (fun x : X ↦ ℓ x) := ℓ.toLinearMap.convexOn convex_univ
  rw [convexOn_iff_convex_epigraph] at hlin
  convert hlin using 1
  ext p
  simp

/-- Subtracting a continuous linear functional `ℓ : StrongDual ℝ X` preserves `c₀`-strong
convexity. -/
theorem IsBanachStronglyConvexWith.sub_dual {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) (ℓ : StrongDual ℝ X) :
    IsBanachStronglyConvexWith c₀ (fun x ↦ f x - (ℓ x : EReal)) := by
  have hfun : (fun x : X ↦ f x - (ℓ x : EReal)) = fun x ↦ f x + (((-ℓ) x : ℝ) : EReal) := by
    ext x
    change f x - (ℓ x : EReal) = f x + ((-(ℓ x) : ℝ) : EReal)
    rw [EReal.coe_neg, sub_eq_add_neg]
  rw [hfun]
  exact hf.add_dual (-ℓ)

end DefsAndCalculus

/-! ### Bridge to Mathlib `StrongConvexOn` -/

section StrongConvexOnBridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The real representative `x ↦ (f x).toReal` of a `c₀`-strongly convex extended-real functional
satisfies `StrongConvexOn {x : X | f x ≠ ⊤} (2 * c₀)`. -/
theorem IsBanachStronglyConvexWith.strongConvexOn_toReal {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) :
    StrongConvexOn {x : X | f x ≠ ⊤} (2 * c₀) (fun x ↦ (f x).toReal) := by
  refine ⟨hf.convex_dom, fun x hx x' hx' a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  have ha1 : a ≤ 1 := by linarith
  have hseg := hf.toReal_combo_add_le hx hx' ha ha1
  simp only [smul_eq_mul]
  linarith

/-- For `0 ≤ c₀` and an extended-real functional `f : X → EReal` that never takes the value `⊥`,
`IsBanachStronglyConvexWith c₀ f` is equivalent to `(2 * c₀)`-strong convexity of `x ↦ (f x).toReal`
on the effective domain `{x : X | f x ≠ ⊤}`. -/
theorem isBanachStronglyConvexWith_iff_strongConvexOn {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) :
    IsBanachStronglyConvexWith c₀ f ↔
      StrongConvexOn {x : X | f x ≠ ⊤} (2 * c₀) (fun x ↦ (f x).toReal) := by
  refine ⟨IsBanachStronglyConvexWith.strongConvexOn_toReal, fun hsc ↦ ?_⟩
  have hconvOn : ConvexOn ℝ {x : X | f x ≠ ⊤} (fun x ↦ (f x).toReal) :=
    hsc.convexOn fun r ↦ by positivity
  have hepi : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} := by
    classical
    have hite := (convexOn_iff_convex_epigraph_ite (Ω := {x : X | f x ≠ ⊤})
      (u := fun x ↦ (f x).toReal)).1 hconvOn
    convert hite using 1
    ext ⟨x, r⟩
    by_cases hx : f x = ⊤
    · simp [hx]
    · simp [hx, EReal.coe_toReal hx (hbot x)]
  refine ⟨hbot, hepi, fun x x' hx hx' γ hγ0 hγ1 ↦ ?_⟩
  have h1 : 0 ≤ 1 - γ := sub_nonneg.2 hγ1
  have hz : f (γ • x + (1 - γ) • x') ≠ ⊤ := hsc.1 hx hx' hγ0 h1 (add_sub_cancel γ 1)
  have hseg := hsc.2 hx hx' hγ0 h1 (add_sub_cancel γ 1)
  simp only [smul_eq_mul] at hseg
  rw [← EReal.coe_toReal hz (hbot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- For `0 ≤ c₀` and a real-valued function `g : X → ℝ`, `IsBanachStronglyConvexWith c₀` for the
coerced functional `x ↦ (g x : EReal)` is equivalent to `StrongConvexOn Set.univ (2 * c₀) g`. -/
theorem isBanachStronglyConvexWith_coe_iff {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {g : X → ℝ} :
    IsBanachStronglyConvexWith c₀ (fun x : X ↦ (g x : EReal)) ↔
      StrongConvexOn Set.univ (2 * c₀) g := by
  rw [isBanachStronglyConvexWith_iff_strongConvexOn hc₀ (fun _ ↦ EReal.coe_ne_bot _)]
  simp

end StrongConvexOnBridge

/-! ### Dual-paired Bregman divergence and subdifferential inequalities -/

section DualBregmanAndSubdifferential

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The extended-real Bregman divergence `f x' - f x - ξ (x' - x)` induced by `f : X → EReal` at
`x` in the dual direction `ξ : StrongDual ℝ X`. -/
def dualBregmanDiv (f : X → EReal) (ξ : StrongDual ℝ X) (x' x : X) : EReal :=
  f x' - f x - (ξ (x' - x) : EReal)

/-- Defining formula for `ConvexAnalysis.dualBregmanDiv`. -/
theorem dualBregmanDiv_def (f : X → EReal) (ξ : StrongDual ℝ X) (x' x : X) :
    dualBregmanDiv f ξ x' x = f x' - f x - (ξ (x' - x) : EReal) :=
  rfl

/-- At a point where `f x` is finite, `dualBregmanDiv f ξ x x = 0`. -/
theorem dualBregmanDiv_self {f : X → EReal} (ξ : StrongDual ℝ X) {x : X}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) : dualBregmanDiv f ξ x x = 0 := by
  rw [dualBregmanDiv_def, ← EReal.coe_toReal htop hbot, sub_self, map_zero, ← EReal.coe_sub,
    ← EReal.coe_sub]
  simp

/-- The real-valued Bregman divergence `(f x').toReal - (f x).toReal - ξ (x' - x)` associated with
`f : X → EReal` and `ξ : StrongDual ℝ X`. -/
def dualBregmanDivReal (f : X → EReal) (ξ : StrongDual ℝ X) (x' x : X) : ℝ :=
  (f x').toReal - (f x).toReal - ξ (x' - x)

/-- Defining formula for `ConvexAnalysis.dualBregmanDivReal`. -/
theorem dualBregmanDivReal_def (f : X → EReal) (ξ : StrongDual ℝ X) (x' x : X) :
    dualBregmanDivReal f ξ x' x = (f x').toReal - (f x).toReal - ξ (x' - x) :=
  rfl

@[simp, grind =]
theorem dualBregmanDivReal_self (f : X → EReal) (ξ : StrongDual ℝ X) (x : X) :
    dualBregmanDivReal f ξ x x = 0 := by
  simp [dualBregmanDivReal_def]

/-- On the effective domain of a functional avoiding `⊥`, `dualBregmanDiv` coincides with the
coercion of `dualBregmanDivReal`. -/
theorem dualBregmanDiv_eq_coe {f : X → EReal} (hbot : ∀ z, f z ≠ ⊥) (ξ : StrongDual ℝ X)
    {x' x : X} (hx' : f x' ≠ ⊤) (hx : f x ≠ ⊤) :
    dualBregmanDiv f ξ x' x = (dualBregmanDivReal f ξ x' x : EReal) := by
  conv_lhs =>
    rw [dualBregmanDiv_def, ← EReal.coe_toReal hx' (hbot x'), ← EReal.coe_toReal hx (hbot x),
      ← EReal.coe_sub, ← EReal.coe_sub]
  rfl

/-- On the effective domain of a functional avoiding `⊥`, `(dualBregmanDiv f ξ x' x).toReal`
equals `dualBregmanDivReal f ξ x' x`. -/
theorem toReal_dualBregmanDiv {f : X → EReal} (hbot : ∀ z, f z ≠ ⊥) (ξ : StrongDual ℝ X)
    {x' x : X} (hx' : f x' ≠ ⊤) (hx : f x ≠ ⊤) :
    (dualBregmanDiv f ξ x' x).toReal = dualBregmanDivReal f ξ x' x := by
  rw [dualBregmanDiv_eq_coe hbot ξ hx' hx, EReal.toReal_coe]

private lemma le_of_forall_mul_one_sub_le {a b : ℝ}
    (h : ∀ γ : ℝ, 0 < γ → γ < 1 → a * (1 - γ) ≤ b) : a ≤ b := by
  rcases le_or_gt a 0 with ha | ha
  · have hhalf := h (1 / 2) (by norm_num) (by norm_num)
    linarith
  · by_contra! hlt
    set γ : ℝ := min (1 / 2) ((a - b) / (2 * a))
    have hγ0 : 0 < γ := lt_min (by norm_num) (div_pos (sub_pos.2 hlt) (by positivity))
    have hγ1 : γ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hγ_le : γ ≤ (a - b) / (2 * a) := min_le_right _ _
    have haγ : a * γ ≤ (a - b) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hγ_le ha.le
      have heq : a * ((a - b) / (2 * a)) = (a - b) / 2 := by
        field_simp [ha.ne']
      linarith
    linarith [h γ hγ0 hγ1]

/-- **Quadratic Bregman lower bound** (real representative form): if `f` is `c₀`-strongly convex,
`ξ ∈ subdifferential (topDualPairing ℝ X).flip f x`, and `f x' ≠ ⊤`, then
`c₀ * ‖x' - x‖ ^ 2 ≤ dualBregmanDivReal f ξ x' x`. -/
theorem IsBanachStronglyConvexWith.norm_sub_sq_le_dualBregmanDivReal {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) {x x' : X} {ξ : StrongDual ℝ X}
    (hξ : ξ ∈ subdifferential (topDualPairing ℝ X).flip f x) (hx' : f x' ≠ ⊤) :
    c₀ * ‖x' - x‖ ^ 2 ≤ dualBregmanDivReal f ξ x' x := by
  have hx : f x ≠ ⊤ := ne_top_of_mem_subdifferential (topDualPairing ℝ X).flip hξ
  refine le_of_forall_mul_one_sub_le fun γ hγ0 hγ1 ↦ ?_
  set z : X := γ • x' + (1 - γ) • x
  have hzx : z - x = γ • (x' - x) := by
    calc
      γ • x' + (1 - γ) • x - x = γ • x' + (1 - γ) • x - (1 : ℝ) • x := by rw [one_smul]
      _ = γ • (x' - x) := by rw [sub_smul, smul_sub]; abel
  have hfz : f z ≠ ⊤ := hf.convex_dom hx' hx hγ0.le (sub_nonneg.2 hγ1.le) (add_sub_cancel γ 1)
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (topDualPairing ℝ X).flip hξ hfz
  change (f x).toReal + ξ (z - x) ≤ (f z).toReal at hsub
  rw [hzx, map_smul, smul_eq_mul] at hsub
  have hseg : (f z).toReal + c₀ * γ * (1 - γ) * ‖x' - x‖ ^ 2 ≤
      γ * (f x').toReal + (1 - γ) * (f x).toReal :=
    hf.toReal_combo_add_le hx' hx hγ0.le hγ1.le
  rw [dualBregmanDivReal_def]
  have hmul : γ * (c₀ * ‖x' - x‖ ^ 2 * (1 - γ)) ≤
      γ * ((f x').toReal - (f x).toReal - ξ (x' - x)) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul hγ0

/-- **Quadratic Bregman lower bound** (extended-real form): if `f` is `c₀`-strongly convex and
`ξ ∈ subdifferential (topDualPairing ℝ X).flip f x`, then
`((c₀ * ‖x' - x‖ ^ 2 : ℝ) : EReal) ≤ dualBregmanDiv f ξ x' x` for every `x' : X`. -/
theorem IsBanachStronglyConvexWith.coe_mul_norm_sub_sq_le_dualBregmanDiv {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) {x : X} {ξ : StrongDual ℝ X}
    (hξ : ξ ∈ subdifferential (topDualPairing ℝ X).flip f x) (x' : X) :
    ((c₀ * ‖x' - x‖ ^ 2 : ℝ) : EReal) ≤ dualBregmanDiv f ξ x' x := by
  have hx : f x ≠ ⊤ := ne_top_of_mem_subdifferential (topDualPairing ℝ X).flip hξ
  rcases eq_or_ne (f x') ⊤ with hx' | hx'
  · rw [dualBregmanDiv_def, hx', ← EReal.coe_toReal hx (hf.ne_bot x), EReal.top_sub_coe,
      EReal.top_sub_coe]
    exact le_top
  · rw [dualBregmanDiv_eq_coe hf.ne_bot ξ hx' hx, EReal.coe_le_coe_iff]
    exact hf.norm_sub_sq_le_dualBregmanDivReal hξ hx'

/-- **Strong monotonicity of the subdifferential**: if `f` is `c₀`-strongly convex,
`ξ' ∈ subdifferential (topDualPairing ℝ X).flip f x'`, and
`ξ ∈ subdifferential (topDualPairing ℝ X).flip f x`, then
`2 * c₀ * ‖x' - x‖ ^ 2 ≤ (ξ' - ξ) (x' - x)`. -/
theorem IsBanachStronglyConvexWith.two_mul_norm_sub_sq_le_sub_apply {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) {x' x : X} {ξ' ξ : StrongDual ℝ X}
    (hξ' : ξ' ∈ subdifferential (topDualPairing ℝ X).flip f x')
    (hξ : ξ ∈ subdifferential (topDualPairing ℝ X).flip f x) :
    2 * c₀ * ‖x' - x‖ ^ 2 ≤ (ξ' - ξ) (x' - x) := by
  have hx' : f x' ≠ ⊤ := ne_top_of_mem_subdifferential (topDualPairing ℝ X).flip hξ'
  have hx : f x ≠ ⊤ := ne_top_of_mem_subdifferential (topDualPairing ℝ X).flip hξ
  have e₁ := hf.norm_sub_sq_le_dualBregmanDivReal hξ hx'
  have e₂ := hf.norm_sub_sq_le_dualBregmanDivReal hξ' hx
  rw [dualBregmanDivReal_def] at e₁ e₂
  rw [norm_sub_rev x x', ← neg_sub x' x, map_neg] at e₂
  change 2 * c₀ * ‖x' - x‖ ^ 2 ≤ ξ' (x' - x) - ξ (x' - x)
  linarith

end DualBregmanAndSubdifferential

/-! ### Global lower bound and unique constrained minimizer on Banach spaces -/

section CoercivityAndMinimization

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Global quadratic coercivity lower bound**: if `f : X → EReal` is lower semicontinuous and
`c₀`-strongly convex with `0 < c₀`, and `f x₀ ≠ ⊤`, then there exists `C₀ : ℝ` such that
`(((c₀ / 4) * ‖x - x₀‖ ^ 2 + C₀ : ℝ) : EReal) ≤ f x` for every `x : X`. -/
theorem IsBanachStronglyConvexWith.exists_quadratic_lower_bound {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    {x₀ : X} (hx₀ : f x₀ ≠ ⊤) :
    ∃ C₀ : ℝ, ∀ x : X, (((c₀ / 4) * ‖x - x₀‖ ^ 2 + C₀ : ℝ) : EReal) ≤ f x := by
  have ht : (((f x₀).toReal - 1 : ℝ) : EReal) < f x₀ := by
    conv_rhs => rw [← EReal.coe_toReal hx₀ (hf.ne_bot x₀)]
    exact EReal.coe_lt_coe_iff.2 (sub_one_lt _)
  obtain ⟨ℓ, b, hmin, -⟩ := exists_affine_le_of_lt hf.convex_epigraph hlsc hf.ne_bot ht
  refine ⟨2 * (ℓ x₀ + b) - (f x₀).toReal - ‖ℓ‖ ^ 2 / c₀, fun x ↦ ?_⟩
  rcases eq_or_ne (f x) ⊤ with hx | hx
  · rw [hx]
    exact le_top
  set m : X := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x₀
  have hfm : f m ≠ ⊤ := hf.convex_dom hx hx₀ (by norm_num) (by norm_num) (by ring)
  have hm_eq : m = x₀ + (1 / 2 : ℝ) • (x - x₀) := by
    simp only [m]
    rw [smul_sub]
    module
  have haff : ℓ m + b ≤ (f m).toReal := by
    have h := hmin m
    rwa [← EReal.coe_toReal hfm (hf.ne_bot m), EReal.coe_le_coe_iff] at h
  have hℓm : ℓ x₀ - (1 / 2 : ℝ) * (‖ℓ‖ * ‖x - x₀‖) ≤ ℓ m := by
    rw [hm_eq, map_add, map_smul, smul_eq_mul]
    have hop : -ℓ (x - x₀) ≤ ‖ℓ‖ * ‖x - x₀‖ :=
      (neg_le_abs _).trans (ℓ.le_opNorm (x - x₀))
    linarith
  have hseg : (f m).toReal + (c₀ / 4) * ‖x - x₀‖ ^ 2 ≤
      (1 / 2) * (f x).toReal + (1 / 2) * (f x₀).toReal :=
    hf.toReal_midpoint_add_le hx hx₀
  have hyoung : 0 ≤ (c₀ / 4) * (‖x - x₀‖ - 2 * ‖ℓ‖ / c₀) ^ 2 := by positivity
  have hyoung' : ‖ℓ‖ * ‖x - x₀‖ ≤ (c₀ / 4) * ‖x - x₀‖ ^ 2 + ‖ℓ‖ ^ 2 / c₀ := by
    have hexp : (c₀ / 4) * (‖x - x₀‖ - 2 * ‖ℓ‖ / c₀) ^ 2 =
        (c₀ / 4) * ‖x - x₀‖ ^ 2 - ‖ℓ‖ * ‖x - x₀‖ + ‖ℓ‖ ^ 2 / c₀ := by
      field_simp [hc₀.ne']
      ring
    linarith
  conv_rhs => rw [← EReal.coe_toReal hx (hf.ne_bot x)]
  rw [EReal.coe_le_coe_iff]
  linarith

/-- **Global constant lower bound**: every proper, lower semicontinuous, `c₀`-strongly convex
functional (`0 < c₀`) is bounded below on `X` by a finite real constant. -/
theorem IsBanachStronglyConvexWith.exists_forall_coe_le {c₀ : ℝ} (hc₀ : 0 < c₀) {f : X → EReal}
    (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    (hdom : ∃ x₀, f x₀ ≠ ⊤) :
    ∃ M : ℝ, ∀ x : X, (M : EReal) ≤ f x := by
  obtain ⟨x₀, hx₀⟩ := hdom
  obtain ⟨C₀, hC₀⟩ := hf.exists_quadratic_lower_bound hc₀ hlsc hx₀
  refine ⟨C₀, fun x ↦ le_trans (EReal.coe_le_coe_iff.2 ?_) (hC₀ x)⟩
  have hnn : 0 ≤ (c₀ / 4) * ‖x - x₀‖ ^ 2 := by positivity
  linarith

/-- **Quadratic growth at constrained minimizers**: if `S` is convex and `xStar ∈ S` with
`f xStar ≠ ⊤` minimizes a `c₀`-strongly convex functional `f` over `S`, then
`c₀ * ‖x - xStar‖ ^ 2 ≤ (f x).toReal - (f xStar).toReal` for all `x ∈ S` with `f x ≠ ⊤`. -/
theorem IsBanachStronglyConvexWith.mul_norm_sub_sq_le_of_isMinOn {c₀ : ℝ} {f : X → EReal}
    (hf : IsBanachStronglyConvexWith c₀ f) {S : Set X} (hS : Convex ℝ S)
    {xStar : X} (hxStar_mem : xStar ∈ S) (hxStar_top : f xStar ≠ ⊤)
    (hmin : ∀ z ∈ S, f xStar ≤ f z) {x : X} (hx_mem : x ∈ S) (hx_top : f x ≠ ⊤) :
    c₀ * ‖x - xStar‖ ^ 2 ≤ (f x).toReal - (f xStar).toReal := by
  refine le_of_forall_mul_one_sub_le fun γ hγ0 hγ1 ↦ ?_
  set z : X := γ • x + (1 - γ) • xStar
  have hzS : z ∈ S := hS hx_mem hxStar_mem hγ0.le (sub_nonneg.2 hγ1.le) (add_sub_cancel γ 1)
  have hfz : f z ≠ ⊤ := hf.convex_dom hx_top hxStar_top hγ0.le (sub_nonneg.2 hγ1.le)
    (add_sub_cancel γ 1)
  have hz_le : (f xStar).toReal ≤ (f z).toReal :=
    EReal.toReal_le_toReal (hmin z hzS) (hf.ne_bot xStar) hfz
  have hseg := hf.toReal_combo_add_le hx_top hxStar_top hγ0.le hγ1.le
  have hmul : γ * (c₀ * ‖x - xStar‖ ^ 2 * (1 - γ)) ≤ γ * ((f x).toReal - (f xStar).toReal) := by
    linarith
  exact le_of_mul_le_mul_left hmul hγ0

end Seminormed

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Existence and uniqueness of constrained minimizers on general Banach spaces**: if `0 < c₀`,
`f : X → EReal` is lower semicontinuous and `c₀`-strongly convex on a real Banach space `X`, and
`S : Set X` is closed and convex with `∃ x₀ ∈ S, f x₀ ≠ ⊤`, then `f` admits a unique minimizer
`xStar ∈ S` with `f xStar ≠ ⊤`. -/
theorem IsBanachStronglyConvexWith.existsUnique_isMinOn {c₀ : ℝ} (hc₀ : 0 < c₀) {f : X → EReal}
    (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    {S : Set X} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_dom : ∃ x₀ ∈ S, f x₀ ≠ ⊤) :
    ∃! xStar : X, xStar ∈ S ∧ f xStar ≠ ⊤ ∧ ∀ x ∈ S, f xStar ≤ f x := by
  obtain ⟨x₀, hx₀S, hx₀T⟩ := hS_dom
  obtain ⟨M, hM⟩ := hf.exists_forall_coe_le hc₀ hlsc ⟨x₀, hx₀T⟩
  set D : Set X := {x : X | x ∈ S ∧ f x ≠ ⊤}
  set V : Set ℝ := (fun x ↦ (f x).toReal) '' D
  have hD_ne : D.Nonempty := ⟨x₀, hx₀S, hx₀T⟩
  have hV_ne : V.Nonempty := hD_ne.image _
  have hV_bdd : BddBelow V := ⟨M, by
    rintro _ ⟨x, ⟨-, hxT⟩, rfl⟩
    have h := hM x
    rwa [← EReal.coe_toReal hxT (hf.ne_bot x), EReal.coe_le_coe_iff] at h⟩
  set vStar : ℝ := sInf V
  have hvStar_le : ∀ x ∈ D, vStar ≤ (f x).toReal := fun x hx ↦ csInf_le hV_bdd ⟨x, hx, rfl⟩
  have hex_seq : ∀ n : ℕ, ∃ u ∈ D, (f u).toReal < vStar + 1 / (n + 1 : ℝ) := fun n ↦ by
    have hlt : vStar < vStar + 1 / (n + 1 : ℝ) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨r, ⟨u, huD, rfl⟩, hur⟩ := exists_lt_of_csInf_lt hV_ne hlt
    exact ⟨u, huD, hur⟩
  choose u huD hu_lt using hex_seq
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / (c₀ * ε ^ 2))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    set z : X := (1 / 2 : ℝ) • u m + (1 / 2 : ℝ) • u n
    have hzD : z ∈ D := ⟨hS_conv (huD m).1 (huD n).1 (by norm_num) (by norm_num) (by ring),
      hf.convex_dom (huD m).2 (huD n).2 (by norm_num) (by norm_num) (by ring)⟩
    have hz_inf : vStar ≤ (f z).toReal := hvStar_le z hzD
    have hseg : (f z).toReal + (c₀ / 4) * ‖u m - u n‖ ^ 2 ≤
        (1 / 2) * (f (u m)).toReal + (1 / 2) * (f (u n)).toReal :=
      hf.toReal_midpoint_add_le (huD m).2 (huD n).2
    have hm_pos : 0 < c₀ * ε ^ 2 / 4 := by positivity
    have hm_bound : 1 / (m + 1 : ℝ) < c₀ * ε ^ 2 / 4 := by
      rw [one_div_lt (by positivity) hm_pos, one_div_div]
      exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
    have hn_bound : 1 / (n + 1 : ℝ) < c₀ * ε ^ 2 / 4 := by
      rw [one_div_lt (by positivity) hm_pos, one_div_div]
      exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    have hum := hu_lt m
    have hun := hu_lt n
    have hsq_c : (c₀ / 4) * ‖u m - u n‖ ^ 2 < c₀ * ε ^ 2 / 4 := by linarith
    have hsq : ‖u m - u n‖ ^ 2 < ε ^ 2 := by
      have hc4 : 0 < c₀ / 4 := by positivity
      have hrhs : c₀ * ε ^ 2 / 4 = (c₀ / 4) * ε ^ 2 := by ring
      rw [hrhs] at hsq_c
      exact lt_of_mul_lt_mul_left hsq_c hc4.le
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (u m - u n)]
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStarS : xStar ∈ S :=
    hS_closed.mem_of_tendsto hxStar_lim (Eventually.of_forall fun n ↦ (huD n).1)
  have hxStar_le_r : ∀ r : ℝ, vStar < r → f xStar ≤ (r : EReal) := fun r hr ↦ by
    have hsub_closed : IsClosed {x : X | f x ≤ (r : EReal)} := hlsc.isClosed_preimage r
    refine hsub_closed.mem_of_tendsto hxStar_lim ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r - vStar))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hpos : 0 < r - vStar := sub_pos.2 hr
    have hn_le : 1 / (n + 1 : ℝ) < r - vStar := by
      rw [one_div_lt (by positivity) hpos]
      exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    change f (u n) ≤ (r : EReal)
    rw [← EReal.coe_toReal (huD n).2 (hf.ne_bot _), EReal.coe_le_coe_iff]
    linarith [hu_lt n]
  have hxStarT : f xStar ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (vStar + 1))
      (hxStar_le_r (vStar + 1) (lt_add_one vStar))
  have hxStar_le_vStar : (f xStar).toReal ≤ vStar := by
    by_contra! hgt
    have hmid := hxStar_le_r (((f xStar).toReal + vStar) / 2) (by linarith)
    conv_lhs at hmid => rw [← EReal.coe_toReal hxStarT (hf.ne_bot xStar)]
    rw [EReal.coe_le_coe_iff] at hmid
    linarith
  have hxStar_min : ∀ x ∈ S, f xStar ≤ f x := fun x hxS ↦ by
    rcases eq_or_ne (f x) ⊤ with hxT | hxT
    · rw [hxT]
      exact le_top
    · rw [← EReal.coe_toReal hxStarT (hf.ne_bot xStar), ← EReal.coe_toReal hxT (hf.ne_bot x),
        EReal.coe_le_coe_iff]
      exact hxStar_le_vStar.trans (hvStar_le x ⟨hxS, hxT⟩)
  refine ⟨xStar, ⟨hxStarS, hxStarT, hxStar_min⟩, fun yStar ⟨hyS, hyT, hy_min⟩ ↦ ?_⟩
  have hqg := hf.mul_norm_sub_sq_le_of_isMinOn hS_conv hxStarS hxStarT hxStar_min hyS hyT
  have hy_le : (f yStar).toReal ≤ (f xStar).toReal :=
    EReal.toReal_le_toReal (hy_min xStar hxStarS) (hf.ne_bot yStar) hxStarT
  have hsq_nonpos : ‖yStar - xStar‖ ^ 2 ≤ 0 := by
    nlinarith
  have hnorm_zero : ‖yStar - xStar‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (yStar - xStar)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm_zero)

end Banach

end CoercivityAndMinimization

/-! ### Functional Kadec property and weakly compact sublevel convergence -/

section KadecAndWeakCompactSublevels

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma quasiconvexOn_of_convex_epigraph {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2}) :
    QuasiconvexOn ℝ Set.univ f := by
  intro r
  induction r with
  | bot =>
    have hempty : {x ∈ (Set.univ : Set X) | f x ≤ ⊥} = ∅ := by
      ext x
      simp [le_bot_iff, hbot x]
    rw [hempty]
    exact convex_empty
  | coe c =>
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy ⊢
    have hepi := hconv (x := (x, c)) (y := (y, c)) hx hy ha hb hab
    have hac : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    simpa [hac] using hepi
  | top =>
    have huniv : {x ∈ (Set.univ : Set X) | f x ≤ ⊤} = Set.univ := by
      ext x
      simp
    rw [huniv]
    exact convex_univ

private lemma lowerSemicontinuous_comp_toWeakSpace_symm {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) :
    LowerSemicontinuous (fun w : WeakSpace ℝ X ↦ f ((toWeakSpace ℝ X).symm w)) :=
  (quasiconvexOn_of_convex_epigraph hbot hconv).lowerSemicontinuous_comp_toWeakSpace_symm hlsc

/-- **Functional Kadec property** (Jin--Zhong): if `f : X → EReal` is lower semicontinuous and
`c₀`-strongly convex with `0 < c₀` on a real normed space `X`, `f xStar ≠ ⊤`, `u` converges weakly
to `xStar`, and `f (u i)` tends to `f xStar`, then `u` converges to `xStar` in norm. -/
theorem IsBanachStronglyConvexWith.tendsto_of_tendsto_weak_of_tendsto {c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : X → EReal} (hlsc : LowerSemicontinuous f) (hf : IsBanachStronglyConvexWith c₀ f)
    {xStar : X} (hxStar : f xStar ≠ ⊤) {ι : Type*} {l : Filter ι} {u : ι → X}
    (hw : Tendsto (fun i ↦ toWeakSpace ℝ X (u i)) l (𝓝 (toWeakSpace ℝ X xStar)))
    (hf_lim : Tendsto (fun i ↦ f (u i)) l (𝓝 (f xStar))) :
    Tendsto u l (𝓝 xStar) := by
  set r : ℝ := (f xStar).toReal
  have hr : f xStar = (r : EReal) := (EReal.coe_toReal hxStar (hf.ne_bot xStar)).symm
  have hlsc_w := lowerSemicontinuous_comp_toWeakSpace_symm hf.ne_bot hf.convex_epigraph hlsc
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := c₀ * ε ^ 2 / 8
  have hδ : 0 < δ := by positivity
  have h_up : ∀ᶠ i in l, f (u i) < ((r + δ : ℝ) : EReal) := by
    rw [hr] at hf_lim
    have hmem : Set.Iio ((r + δ : ℝ) : EReal) ∈ 𝓝 (r : EReal) :=
      Iio_mem_nhds (EReal.coe_lt_coe_iff.2 (by linarith))
    exact hf_lim.eventually hmem
  have hw_mid : Tendsto (fun i ↦ toWeakSpace ℝ X ((1 / 2 : ℝ) • u i + (1 / 2 : ℝ) • xStar)) l
      (𝓝 (toWeakSpace ℝ X xStar)) := by
    have hcont : Continuous (fun w : WeakSpace ℝ X ↦
        (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • toWeakSpace ℝ X xStar) :=
      (continuous_id.const_smul (1 / 2 : ℝ)).add continuous_const
    have htarget : (1 / 2 : ℝ) • toWeakSpace ℝ X xStar +
        (1 / 2 : ℝ) • toWeakSpace ℝ X xStar = toWeakSpace ℝ X xStar := by
      rw [← add_smul]
      norm_num
    have hlim := (hcont.tendsto (toWeakSpace ℝ X xStar)).comp hw
    rw [htarget] at hlim
    refine hlim.congr fun i ↦ ?_
    simp [map_add, map_smul]
  have h_mid_low : ∀ᶠ i in l,
      ((r - δ : ℝ) : EReal) < f ((1 / 2 : ℝ) • u i + (1 / 2 : ℝ) • xStar) := by
    have hlt : ((r - δ : ℝ) : EReal) <
        f ((toWeakSpace ℝ X).symm (toWeakSpace ℝ X xStar)) := by
      rw [LinearEquiv.symm_apply_apply, hr]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    have hopen : IsOpen {w : WeakSpace ℝ X |
        ((r - δ : ℝ) : EReal) < f ((toWeakSpace ℝ X).symm w)} :=
      lowerSemicontinuous_iff_isOpen_preimage.1 hlsc_w ((r - δ : ℝ) : EReal)
    have hmem : {w : WeakSpace ℝ X |
        ((r - δ : ℝ) : EReal) < f ((toWeakSpace ℝ X).symm w)} ∈ 𝓝 (toWeakSpace ℝ X xStar) :=
      hopen.mem_nhds hlt
    filter_upwards [hw_mid.eventually hmem] with i hi
    simpa only [Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hi
  filter_upwards [h_up, h_mid_low] with i hi_up hi_low
  have hui_top : f (u i) ≠ ⊤ := ne_top_of_lt hi_up
  have hui_tr : (f (u i)).toReal < r + δ := by
    rwa [← EReal.coe_toReal hui_top (hf.ne_bot _), EReal.coe_lt_coe_iff] at hi_up
  set m : X := (1 / 2 : ℝ) • u i + (1 / 2 : ℝ) • xStar
  have hfm_top : f m ≠ ⊤ := hf.convex_dom hui_top hxStar (by norm_num) (by norm_num) (by ring)
  have hm_tr : r - δ < (f m).toReal := by
    rwa [← EReal.coe_toReal hfm_top (hf.ne_bot m), EReal.coe_lt_coe_iff] at hi_low
  have hseg : (f m).toReal + (c₀ / 4) * ‖u i - xStar‖ ^ 2 ≤
      (1 / 2) * (f (u i)).toReal + (1 / 2) * r :=
    hf.toReal_midpoint_add_le hui_top hxStar
  have hδ_eq : 3 * δ / 2 < (c₀ / 4) * ε ^ 2 := by
    dsimp only [δ]
    nlinarith [mul_pos hc₀ (sq_pos_of_pos hε)]
  have hsq_c : (c₀ / 4) * ‖u i - xStar‖ ^ 2 < (c₀ / 4) * ε ^ 2 := by linarith
  have hsq : ‖u i - xStar‖ ^ 2 < ε ^ 2 := by
    have hc4 : 0 < c₀ / 4 := by positivity
    exact lt_of_mul_lt_mul_left hsq_c hc4.le
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (u i - xStar)]

/-- Real-representative variant of the **functional Kadec property**: when `f (u i) ≠ ⊤` eventually
along `l` and `(f (u i)).toReal` tends to `(f xStar).toReal` alongside weak convergence
`u i ⇀ xStar`, `u` converges to `xStar` in norm. -/
theorem IsBanachStronglyConvexWith.tendsto_of_tendsto_weak_of_tendsto_toReal {c₀ : ℝ}
    (hc₀ : 0 < c₀) {f : X → EReal} (hlsc : LowerSemicontinuous f)
    (hf : IsBanachStronglyConvexWith c₀ f) {xStar : X} (hxStar : f xStar ≠ ⊤)
    {ι : Type*} {l : Filter ι} {u : ι → X} (hu_top : ∀ᶠ i in l, f (u i) ≠ ⊤)
    (hw : Tendsto (fun i ↦ toWeakSpace ℝ X (u i)) l (𝓝 (toWeakSpace ℝ X xStar)))
    (hf_lim : Tendsto (fun i ↦ (f (u i)).toReal) l (𝓝 (f xStar).toReal)) :
    Tendsto u l (𝓝 xStar) := by
  refine hf.tendsto_of_tendsto_weak_of_tendsto hc₀ hlsc hxStar hw ?_
  have hcoe : Tendsto (fun i ↦ ((f (u i)).toReal : EReal)) l (𝓝 (f xStar)) := by
    rw [← EReal.coe_toReal hxStar (hf.ne_bot xStar)]
    exact (continuous_coe_real_ereal.tendsto _).comp hf_lim
  refine hcoe.congr' ?_
  filter_upwards [hu_top] with i hi
  exact EReal.coe_toReal hi (hf.ne_bot (u i))

/-- **Variational value convergence under weakly compact sublevels**: if every real sublevel set
`{x : X | f x ≤ C}` of a convex lower semicontinuous functional `f : X → EReal` avoiding `⊥` has
compact image in `WeakSpace ℝ X`, `xDag` minimizes `f` on `{x : X | A x = y}` with `f xDag ≠ ⊤`,
`‖A (u i) - y‖ → 0`, and `∀ ε > 0, ∀ᶠ i in l, f (u i) ≤ (f xDag).toReal + ε`, then
`f (u i) → f xDag` along `l`. -/
theorem tendsto_apply_of_isCompact_toWeakSpace_sublevel
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (y : Y) {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f)
    (hwc : ∀ C : ℝ, IsCompact (toWeakSpace ℝ X '' {x : X | f x ≤ (C : EReal)}))
    {xDag : X} (hxDag_top : f xDag ≠ ⊤) (hxDag_eq : A xDag = y)
    (hxDag_min : ∀ x : X, A x = y → f xDag ≤ f x)
    {ι : Type*} {l : Filter ι} {u : ι → X}
    (hres : Tendsto (fun i ↦ ‖A (u i) - y‖) l (𝓝 0))
    (hsup : ∀ ε > 0, ∀ᶠ i in l, f (u i) ≤ (((f xDag).toReal + ε : ℝ) : EReal)) :
    Tendsto (fun i ↦ f (u i)) l (𝓝 (f xDag)) := by
  set r : ℝ := (f xDag).toReal
  have hr : f xDag = (r : EReal) := (EReal.coe_toReal hxDag_top (hbot xDag)).symm
  have hlsc_w := lowerSemicontinuous_comp_toWeakSpace_symm hbot hconv hlsc
  rw [hr, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · induction a with
    | top => exact absurd ha (not_lt_of_ge le_top)
    | bot => exact Eventually.of_forall fun i ↦ bot_lt_iff_ne_bot.2 (hbot (u i))
    | coe s =>
      have hsr : s < r := EReal.coe_lt_coe_iff.1 ha
      by_contra hnot
      have hfreq : ∃ᶠ i in l, f (u i) ≤ (s : EReal) := by
        rw [Filter.not_eventually] at hnot
        exact hnot.mono fun i hi ↦ not_lt.1 hi
      have hne : (l ⊓ 𝓟 {i : ι | f (u i) ≤ (s : EReal)}).NeBot :=
        Filter.frequently_iff_neBot.1 hfreq
      obtain ⟨U, hU_le⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 {i : ι | f (u i) ≤ (s : EReal)})
      have hUl : (U : Filter ι) ≤ l := hU_le.trans inf_le_left
      have hUs : {i : ι | f (u i) ≤ (s : EReal)} ∈ (U : Filter ι) :=
        (hU_le.trans inf_le_right) (mem_principal_self _)
      have hU_r1 : {i : ι | f (u i) ≤ ((r + 1 : ℝ) : EReal)} ∈ (U : Filter ι) :=
        hUl (hsup 1 zero_lt_one)
      set K : Set (WeakSpace ℝ X) := toWeakSpace ℝ X '' {x : X | f x ≤ ((r + 1 : ℝ) : EReal)}
      have hUK : K ∈ (U.map (fun i ↦ toWeakSpace ℝ X (u i)) : Filter (WeakSpace ℝ X)) := by
        rw [Ultrafilter.coe_map, Filter.mem_map]
        exact mem_of_superset hU_r1 fun i hi ↦ ⟨u i, hi, rfl⟩
      obtain ⟨wHat, -, hwHat_lim⟩ := (hwc (r + 1)).ultrafilter_le_nhds' _ hUK
      rw [Ultrafilter.coe_map] at hwHat_lim
      change Tendsto (fun i ↦ toWeakSpace ℝ X (u i)) (U : Filter ι) (𝓝 wHat) at hwHat_lim
      set xHat : X := (toWeakSpace ℝ X).symm wHat
      have hsub_s : IsClosed {w : WeakSpace ℝ X |
          f ((toWeakSpace ℝ X).symm w) ≤ (s : EReal)} :=
        hlsc_w.isClosed_preimage (s : EReal)
      have hxHat_le : f xHat ≤ (s : EReal) := by
        refine hsub_s.mem_of_tendsto hwHat_lim ?_
        filter_upwards [hUs] with i hi
        simpa only [Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hi
      have hAxHat : A xHat = y := by
        rw [← hxDag_eq]
        by_contra hne_y
        obtain ⟨ψ, hψ_ne⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne_y
        set φ : StrongDual ℝ X := ψ.comp A
        have hcont_φ : Continuous (fun w : WeakSpace ℝ X ↦ φ ((toWeakSpace ℝ X).symm w)) :=
          LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ X) φ
        have hlim_weak : Tendsto (fun i ↦ ψ (A (u i))) (U : Filter ι) (𝓝 (ψ (A xHat))) := by
          have h := (hcont_φ.tendsto wHat).comp hwHat_lim
          simpa [φ, xHat, Function.comp_def] using h
        have hAu_norm : Tendsto (fun i ↦ A (u i)) l (𝓝 (A xDag)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          simpa [hxDag_eq] using hres
        have hlim_norm : Tendsto (fun i ↦ ψ (A (u i))) (U : Filter ι) (𝓝 (ψ (A xDag))) :=
          ((ψ.continuous.tendsto (A xDag)).comp hAu_norm).mono_left hUl
        exact hψ_ne (tendsto_nhds_unique hlim_weak hlim_norm)
      have hmin_le : (r : EReal) ≤ (s : EReal) := by
        calc
          (r : EReal) = f xDag := hr.symm
          _ ≤ f xHat := hxDag_min xHat hAxHat
          _ ≤ (s : EReal) := hxHat_le
      exact (not_le_of_gt hsr) (EReal.coe_le_coe_iff.1 hmin_le)
  · induction b with
    | bot => exact absurd hb (not_lt_of_ge bot_le)
    | top =>
      filter_upwards [hsup 1 zero_lt_one] with i hi
      exact hi.trans_lt (EReal.coe_lt_top _)
    | coe s =>
      have hrs : r < s := EReal.coe_lt_coe_iff.1 hb
      filter_upwards [hsup ((s - r) / 2) (by linarith)] with i hi
      exact hi.trans_lt (EReal.coe_lt_coe_iff.2 (by dsimp [r]; linarith))

private lemma tendsto_toReal_of_tendsto_coe {ι : Type*} {l : Filter ι} {g : ι → EReal} {r : ℝ}
    (hg : Tendsto g l (𝓝 (r : EReal))) :
    Tendsto (fun i ↦ (g i).toReal) l (𝓝 r) := by
  rw [tendsto_order] at hg ⊢
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [hg.1 (a : EReal) (EReal.coe_lt_coe_iff.2 ha),
      hg.2 ((r + 1 : ℝ) : EReal) (EReal.coe_lt_coe_iff.2 (lt_add_one r))] with i hlo hhi
    have hbot : g i ≠ ⊥ := ne_bot_of_gt hlo
    have htop : g i ≠ ⊤ := ne_top_of_lt hhi
    rwa [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hlo
  · filter_upwards [hg.1 ((r - 1 : ℝ) : EReal) (EReal.coe_lt_coe_iff.2 (sub_one_lt r)),
      hg.2 (b : EReal) (EReal.coe_lt_coe_iff.2 hb)] with i hlo hhi
    have hbot : g i ≠ ⊥ := ne_bot_of_gt hlo
    have htop : g i ≠ ⊤ := ne_top_of_lt hhi
    rwa [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hhi

/-- Real-representative version of `ConvexAnalysis.tendsto_apply_of_isCompact_toWeakSpace_sublevel`:
under the same hypotheses, `(f (u i)).toReal → (f xDag).toReal` along `l`. -/
theorem tendsto_toReal_apply_of_isCompact_toWeakSpace_sublevel
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (y : Y) {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f)
    (hwc : ∀ C : ℝ, IsCompact (toWeakSpace ℝ X '' {x : X | f x ≤ (C : EReal)}))
    {xDag : X} (hxDag_top : f xDag ≠ ⊤) (hxDag_eq : A xDag = y)
    (hxDag_min : ∀ x : X, A x = y → f xDag ≤ f x)
    {ι : Type*} {l : Filter ι} {u : ι → X}
    (hres : Tendsto (fun i ↦ ‖A (u i) - y‖) l (𝓝 0))
    (hsup : ∀ ε > 0, ∀ᶠ i in l, f (u i) ≤ (((f xDag).toReal + ε : ℝ) : EReal)) :
    Tendsto (fun i ↦ (f (u i)).toReal) l (𝓝 (f xDag).toReal) := by
  have hlim := tendsto_apply_of_isCompact_toWeakSpace_sublevel A y hbot hconv hlsc hwc
    hxDag_top hxDag_eq hxDag_min hres hsup
  rw [← EReal.coe_toReal hxDag_top (hbot xDag)] at hlim
  exact tendsto_toReal_of_tendsto_coe hlim

end KadecAndWeakCompactSublevels

/-! ### Concrete positive and hypothesis-sharpness witnesses -/

section Witnesses

/-- **Positive Hilbert witness**: on any real inner product space `H`, the half-squared-norm
functional `x ↦ (((1 / 2) * ‖x‖ ^ 2 : ℝ) : EReal)` is `(1 / 2)`-strongly convex. -/
theorem isBanachStronglyConvexWith_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsBanachStronglyConvexWith (1 / 2) (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  rw [isBanachStronglyConvexWith_coe_iff (by norm_num : (0 : ℝ) ≤ 1 / 2),
    strongConvexOn_iff_convex]
  have hzero : (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 2 * (1 / 2) / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x
    ring
  rw [hzero]
  exact convexOn_const 0 convex_univ

/-- The exponential functional `x ↦ (Real.exp x : EReal)` on `ℝ` is `0`-strongly convex. -/
theorem isBanachStronglyConvexWith_zero_exp_real :
    IsBanachStronglyConvexWith 0 (fun x : ℝ ↦ (Real.exp x : EReal)) := by
  rw [isBanachStronglyConvexWith_coe_iff le_rfl, mul_zero, strongConvexOn_zero]
  exact convexOn_exp

/-- **Sharpness of `0 < c₀` in `existsUnique_isMinOn`**: `x ↦ (Real.exp x : EReal)` on `ℝ` is
proper, lower semicontinuous, and `0`-strongly convex, yet admits no global minimizer on
`Set.univ`. -/
theorem not_exists_isMinOn_exp_real :
    LowerSemicontinuous (fun x : ℝ ↦ (Real.exp x : EReal)) ∧
      IsBanachStronglyConvexWith 0 (fun x : ℝ ↦ (Real.exp x : EReal)) ∧
      (∃ x₀ ∈ (Set.univ : Set ℝ), (Real.exp x₀ : EReal) ≠ ⊤) ∧
      ¬ ∃ xStar : ℝ, xStar ∈ (Set.univ : Set ℝ) ∧ (Real.exp xStar : EReal) ≠ ⊤ ∧
        ∀ x ∈ (Set.univ : Set ℝ), (Real.exp xStar : EReal) ≤ (Real.exp x : EReal) := by
  refine ⟨(continuous_coe_real_ereal.comp Real.continuous_exp).lowerSemicontinuous,
    isBanachStronglyConvexWith_zero_exp_real, ⟨0, Set.mem_univ 0, EReal.coe_ne_top _⟩, ?_⟩
  rintro ⟨xStar, -, -, hmin⟩
  have hle : Real.exp xStar ≤ Real.exp (xStar - 1) :=
    EReal.coe_le_coe_iff.1 (hmin (xStar - 1) (Set.mem_univ _))
  linarith [Real.exp_le_exp.1 hle]

end Witnesses

end ConvexAnalysis

end
