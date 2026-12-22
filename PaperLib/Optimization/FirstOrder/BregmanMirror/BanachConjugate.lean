/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.FenchelRockafellar

import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Banach-Space Strongly Convex Conjugate Duality and Subgradient Bregman Distances

This module develops $\mu$-strong convexity for extended-real functionals $R : X \to
\overline{\mathbb{R}}$ on real normed and Banach spaces, constrained unique minimization over
closed convex sets without reflexivity assumptions, Zălinescu's conjugate duality and global
Fréchet differentiability theorem for $R^* : X^* \to \mathbb{R}$, subgradient Bregman distances
with quadratic coercivity and three-point algebraic identities, and concrete separation witnesses.

## Main declarations

- Strong convexity & tilting: `PaperLib.Optimization.IsERealStronglyConvex`,
  `PaperLib.Optimization.isERealStronglyConvex_def`,
  `PaperLib.Optimization.isERealStronglyConvex_iff`,
  `PaperLib.Optimization.IsERealStronglyConvex.ne_bot`,
  `PaperLib.Optimization.IsERealStronglyConvex.mono`,
  `PaperLib.Optimization.IsERealStronglyConvex.segment_ne_top`,
  `PaperLib.Optimization.IsERealStronglyConvex.toReal_segment_add_le`,
  `PaperLib.Optimization.IsERealStronglyConvex.convex_epigraph`,
  `PaperLib.Optimization.IsERealStronglyConvex.convex_effDom`,
  `PaperLib.Optimization.setOf_sub_strongDual_ne_top`,
  `PaperLib.Optimization.IsERealStronglyConvex.sub_strongDual`.
- Subgradient Bregman distances: `PaperLib.Optimization.banachSubgradBregmanDiv`,
  `PaperLib.Optimization.banachSubgradBregmanDiv_def`,
  `PaperLib.Optimization.banachSubgradBregmanDiv_self`,
  `PaperLib.Optimization.banachSubgradBregmanDiv_eq_add_banachConj`,
  `PaperLib.Optimization.banachSubgradBregmanDiv_nonneg`,
  `PaperLib.Optimization.mul_norm_sq_le_banachSubgradBregmanDiv`,
  `PaperLib.Optimization.banachSubgradBregmanDiv_symm_add`,
  `PaperLib.Optimization.banachSubgradBregmanDiv_three_point`.
- Constrained minimization & Zălinescu conjugate duality:
  `PaperLib.Optimization.mul_norm_sq_le_sub_of_isMinOn`,
  `PaperLib.Optimization.existsUnique_isMinOn_of_isERealStronglyConvex`,
  `PaperLib.Optimization.existsUnique_mem_and_isMinOn_of_isERealStronglyConvex`,
  `PaperLib.Optimization.banachConjGrad`, `PaperLib.Optimization.banachConjGrad_def`,
  `PaperLib.Optimization.banachConj`, `PaperLib.Optimization.banachConj_def`,
  `PaperLib.Optimization.banachConj_apply`,
  `PaperLib.Optimization.existsUnique_banachConjGrad_isMin`,
  `PaperLib.Optimization.banachConjGrad_ne_top`, `PaperLib.Optimization.banachConjGrad_isMin`,
  `PaperLib.Optimization.banachConjGrad_eq_of_isMin`,
  `PaperLib.Optimization.banachConjGrad_mem_subdifferential`,
  `PaperLib.Optimization.banachConjGrad_eq_of_mem_subdifferential`,
  `PaperLib.Optimization.mem_subdifferential_iff_banachConjGrad_eq`,
  `PaperLib.Optimization.fenchelConjugate_eq_coe_banachConj`,
  `PaperLib.Optimization.banachConj_eq`,
  `PaperLib.Optimization.norm_banachConjGrad_sub_le`,
  `PaperLib.Optimization.continuous_banachConjGrad`,
  `PaperLib.Optimization.banachConj_sub_sandwich`,
  `PaperLib.Optimization.hasFDerivAt_banachConj`,
  `PaperLib.Optimization.differentiable_banachConj`.
- Positive & negative separation witnesses:
  `PaperLib.Optimization.isERealStronglyConvex_half_norm_sq`,
  `PaperLib.Optimization.isERealStronglyConvex_halfSq_real`,
  `PaperLib.Optimization.not_isERealStronglyConvex_halfSq_real_of_gt`,
  `PaperLib.Optimization.banachConjGrad_halfSq_real`,
  `PaperLib.Optimization.banachConj_halfSq_real`,
  `PaperLib.Optimization.isProper_abs_real`,
  `PaperLib.Optimization.isERealStronglyConvex_zero_abs_real`,
  `PaperLib.Optimization.not_isERealStronglyConvex_abs_real`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Private Helpers -/

section PrivateHelpers

private lemma sub_coe_eq_top_iff {z : EReal} {r : ℝ} : z - (r : EReal) = ⊤ ↔ z = ⊤ := by
  cases z <;> simp [← EReal.coe_sub]

private lemma sub_coe_ne_top_iff {z : EReal} {r : ℝ} : z - (r : EReal) ≠ ⊤ ↔ z ≠ ⊤ :=
  sub_coe_eq_top_iff.not

private lemma sub_coe_ne_bot {z : EReal} (hz : z ≠ ⊥) (r : ℝ) : z - (r : EReal) ≠ ⊥ := by
  cases z with
  | bot => exact absurd rfl hz
  | coe s => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _
  | top => simp

private lemma toReal_sub_coe {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) (r : ℝ) :
    (z - (r : EReal)).toReal = z.toReal - r := by
  conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub, EReal.toReal_coe]

private lemma lsc_le_of_tendsto_le {E ι : Type*} [TopologicalSpace E] {l : Filter ι} [l.NeBot]
    {F : E → EReal} (hF : LowerSemicontinuous F) {u : ι → E} {a : ι → ℝ} {x₀ : E} {a₀ : ℝ}
    (hu : Tendsto u l (𝓝 x₀)) (ha : Tendsto a l (𝓝 a₀))
    (hle : ∀ᶠ k in l, F (u k) ≤ (a k : EReal)) : F x₀ ≤ (a₀ : EReal) := by
  by_contra hlt; push Not at hlt
  obtain ⟨b, hb₁, hb₂⟩ : ∃ b : ℝ, a₀ < b ∧ (b : EReal) < F x₀ := by
    cases hFx : F x₀ with
    | bot => rw [hFx] at hlt; exact absurd hlt (not_lt_of_ge bot_le)
    | top => exact ⟨a₀ + 1, lt_add_one a₀, EReal.coe_lt_top _⟩
    | coe r =>
      rw [hFx, EReal.coe_lt_coe_iff] at hlt
      exact ⟨(a₀ + r) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  obtain ⟨k, hk₁, hk₂, hk₃⟩ :=
    ((hu.eventually (hF x₀ (b : EReal) hb₂)).and ((ha.eventually (gt_mem_nhds hb₁)).and hle)).exists
  exact not_lt_of_ge hk₃ (hk₁.trans' (EReal.coe_lt_coe_iff.2 hk₂))

private lemma lowerSemicontinuous_sub_strongDual {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {R : X → EReal} (hlsc : LowerSemicontinuous R) (ξ : StrongDual ℝ X) :
    LowerSemicontinuous (fun x ↦ R x - (ξ x : EReal)) := by
  intro x₀ b hb
  obtain ⟨q, hbq, hq⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  dsimp only at hq
  have hqx₀ : ((q + ξ x₀ : ℝ) : EReal) < R x₀ := by
    cases hRx₀ : R x₀ with
    | bot => rw [hRx₀] at hq; simp at hq
    | top => exact EReal.coe_lt_top _
    | coe s =>
      rw [hRx₀, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hq
      exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨p, hqp, hp⟩ := EReal.lt_iff_exists_real_btwn.1 hqx₀
  rw [EReal.coe_lt_coe_iff] at hqp
  have hξ_nhds : ∀ᶠ x in 𝓝 x₀, ξ x < p - q :=
    ξ.continuous.tendsto x₀ (gt_mem_nhds (by linarith))
  filter_upwards [hlsc x₀ (p : EReal) hp, hξ_nhds] with x hRx hξx
  refine hbq.trans (lt_of_lt_of_le ?_ (EReal.sub_le_sub hRx.le le_rfl))
  rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]
  linarith

private lemma le_of_forall_pos_le_one_mul {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a * (1 - t) ≤ b) : a ≤ b := by
  have hseq : ∀ k : ℕ, a * (1 - 1 / ((k : ℝ) + 1)) ≤ b := fun k ↦
    h (1 / ((k : ℝ) + 1)) (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hlim : Tendsto (fun k : ℕ ↦ a * (1 - 1 / ((k : ℝ) + 1))) atTop (𝓝 (a * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
  simpa using le_of_tendsto hlim (Eventually.of_forall hseq)

end PrivateHelpers

/-! ### Strong Convexity, Conjugate Minimizer, and Subgradient Bregman Definitions -/

section DefsAndConvexity

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- An extended-real functional $R : X \to \overline{\mathbb{R}}$ on a real seminormed space is
*$\mu$-strongly convex* if it never takes the value $-\infty$ and satisfies
$R(t x + (1 - t) y) + \mu t (1 - t) \|x - y\|^2 \le t R(x) + (1 - t) R(y)$ for all
$x, y \in \mathrm{dom}\,R$ and $t \in [0, 1]$.

This uses Zălinescu's modulus convention ($\mu t (1 - t) \|x - y\|^2$, so
$x \mapsto \frac{1}{2}\|x\|^2$ has modulus $1/2$), rather than Mathlib's `StrongConvexOn`
convention with factor $\frac{\mu}{2} t (1 - t) \|x - y\|^2$. -/
@[expose] def IsERealStronglyConvex (μ : ℝ) (R : X → EReal) : Prop :=
  (∀ x, R x ≠ ⊥) ∧
    ∀ ⦃x y : X⦄, R x ≠ ⊤ → R y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
      R (t • x + (1 - t) • y) + ((μ * t * (1 - t) * ‖x - y‖ ^ 2 : ℝ) : EReal) ≤
        ((t * (R x).toReal + (1 - t) * (R y).toReal : ℝ) : EReal)

/-- Defining condition of `IsERealStronglyConvex`. -/
theorem isERealStronglyConvex_def (μ : ℝ) (R : X → EReal) :
    IsERealStronglyConvex μ R =
      ((∀ x, R x ≠ ⊥) ∧
        ∀ ⦃x y : X⦄, R x ≠ ⊤ → R y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
          R (t • x + (1 - t) • y) + ((μ * t * (1 - t) * ‖x - y‖ ^ 2 : ℝ) : EReal) ≤
            ((t * (R x).toReal + (1 - t) * (R y).toReal : ℝ) : EReal)) := rfl

/-- `Iff` characterization of `IsERealStronglyConvex`. -/
theorem isERealStronglyConvex_iff {μ : ℝ} {R : X → EReal} :
    IsERealStronglyConvex μ R ↔
      (∀ x, R x ≠ ⊥) ∧
        ∀ ⦃x y : X⦄, R x ≠ ⊤ → R y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
          R (t • x + (1 - t) • y) + ((μ * t * (1 - t) * ‖x - y‖ ^ 2 : ℝ) : EReal) ≤
            ((t * (R x).toReal + (1 - t) * (R y).toReal : ℝ) : EReal) := Iff.rfl

/-- A $\mu$-strongly convex extended-real functional never takes the value $-\infty$. -/
theorem IsERealStronglyConvex.ne_bot {μ : ℝ} {R : X → EReal} (hR : IsERealStronglyConvex μ R)
    (x : X) : R x ≠ ⊥ :=
  hR.1 x

/-- Monotonicity of `IsERealStronglyConvex` in the strong convexity parameter $\mu$. -/
theorem IsERealStronglyConvex.mono {μ₁ μ₂ : ℝ} {R : X → EReal} (hμ : μ₁ ≤ μ₂)
    (hR : IsERealStronglyConvex μ₂ R) : IsERealStronglyConvex μ₁ R := by
  refine ⟨hR.1, fun x y hx hy t ht₀ ht₁ ↦ ?_⟩
  have hnn : 0 ≤ t * (1 - t) * ‖x - y‖ ^ 2 :=
    mul_nonneg (mul_nonneg ht₀ (sub_nonneg.2 ht₁)) (sq_nonneg _)
  have hmul : μ₁ * t * (1 - t) * ‖x - y‖ ^ 2 ≤ μ₂ * t * (1 - t) * ‖x - y‖ ^ 2 := by nlinarith
  exact (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hmul)).trans (hR.2 hx hy ht₀ ht₁)

/-- Convex combinations of points in $\mathrm{dom}\,R$ remain in $\mathrm{dom}\,R$ under
`IsERealStronglyConvex`. -/
theorem IsERealStronglyConvex.segment_ne_top {μ : ℝ} {R : X → EReal}
    (hR : IsERealStronglyConvex μ R) {x y : X} (hx : R x ≠ ⊤) (hy : R y ≠ ⊤)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : R (t • x + (1 - t) • y) ≠ ⊤ := by
  intro htop
  have hle := hR.2 hx hy ht₀ ht₁
  rw [htop, EReal.top_add_coe] at hle
  exact EReal.coe_ne_top _ (top_le_iff.1 hle)

/-- Real-valued strong convexity inequality along segments in $\mathrm{dom}\,R$. -/
theorem IsERealStronglyConvex.toReal_segment_add_le {μ : ℝ} {R : X → EReal}
    (hR : IsERealStronglyConvex μ R) {x y : X} (hx : R x ≠ ⊤) (hy : R y ≠ ⊤)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (R (t • x + (1 - t) • y)).toReal + μ * t * (1 - t) * ‖x - y‖ ^ 2 ≤
      t * (R x).toReal + (1 - t) * (R y).toReal := by
  have hz := hR.segment_ne_top hx hy ht₀ ht₁
  have hle := hR.2 hx hy ht₀ ht₁
  rwa [← EReal.coe_toReal hz (hR.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at hle

/-- Every $\mu$-strongly convex functional with $0 \le \mu$ has convex real epigraph. -/
theorem IsERealStronglyConvex.convex_epigraph {μ : ℝ} {R : X → EReal}
    (hR : IsERealStronglyConvex μ R) (hμ : 0 ≤ μ) :
    Convex ℝ {p : X × ℝ | R p.1 ≤ p.2} := by
  rintro ⟨x, r⟩ (hxr : R x ≤ r) ⟨y, s⟩ (hys : R y ≤ s) a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  have ha₁ : a ≤ 1 := by linarith
  have hx : R x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hxr
  have hy : R y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top s) hys
  have hxr' : (R x).toReal ≤ r := EReal.coe_le_coe_iff.1 ((EReal.coe_toReal hx (hR.ne_bot x)) ▸ hxr)
  have hys' : (R y).toReal ≤ s := EReal.coe_le_coe_iff.1 ((EReal.coe_toReal hy (hR.ne_bot y)) ▸ hys)
  have hz_top : R (a • x + b • y) ≠ ⊤ := hb_eq ▸ hR.segment_ne_top hx hy ha ha₁
  have hseg := hR.toReal_segment_add_le hx hy ha ha₁
  have hnn : 0 ≤ μ * a * (1 - a) * ‖x - y‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hμ ha) (sub_nonneg.2 ha₁)) (sq_nonneg _)
  change R (a • x + b • y) ≤ ((a * r + b * s : ℝ) : EReal)
  rw [← EReal.coe_toReal hz_top (hR.ne_bot _), EReal.coe_le_coe_iff, hb_eq]
  nlinarith

/-- Every $\mu$-strongly convex functional with $0 \le \mu$ has convex effective domain
$\{x \mid R(x) \ne \top\}$. -/
theorem IsERealStronglyConvex.convex_effDom {μ : ℝ} {R : X → EReal}
    (hR : IsERealStronglyConvex μ R) (hμ : 0 ≤ μ) :
    Convex ℝ {x : X | R x ≠ ⊤} :=
  TauCeti.convex_setOf_ne_top (hR.convex_epigraph hμ)

/-- Subtracting a continuous linear functional preserves the effective domain
$\{x \mid R(x) \ne \top\}$. -/
theorem setOf_sub_strongDual_ne_top (R : X → EReal) (ξ : StrongDual ℝ X) :
    {x : X | R x - (ξ x : EReal) ≠ ⊤} = {x : X | R x ≠ ⊤} := by
  ext x; exact sub_coe_ne_top_iff

/-- Subtracting a continuous linear functional $\xi \in X^*$ preserves $\mu$-strong convexity. -/
theorem IsERealStronglyConvex.sub_strongDual {μ : ℝ} {R : X → EReal}
    (hR : IsERealStronglyConvex μ R) (ξ : StrongDual ℝ X) :
    IsERealStronglyConvex μ (fun x ↦ R x - (ξ x : EReal)) := by
  refine ⟨fun x ↦ sub_coe_ne_bot (hR.ne_bot x) (ξ x), fun x y hx hy t ht₀ ht₁ ↦ ?_⟩
  have hx' : R x ≠ ⊤ := sub_coe_ne_top_iff.1 hx
  have hy' : R y ≠ ⊤ := sub_coe_ne_top_iff.1 hy
  have hz' : R (t • x + (1 - t) • y) ≠ ⊤ := hR.segment_ne_top hx' hy' ht₀ ht₁
  have hseg := hR.toReal_segment_add_le hx' hy' ht₀ ht₁
  dsimp only
  rw [toReal_sub_coe hx' (hR.ne_bot x), toReal_sub_coe hy' (hR.ne_bot y),
    ← EReal.coe_toReal hz' (hR.ne_bot _), ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith

/-- The *Banach conjugate minimizer* $x_\xi \in X$ of the tilted potential
$x \mapsto R(x) - \xi(x)$ when it exists uniquely in $\mathrm{dom}\,R$, and $0$ otherwise. -/
@[expose] def banachConjGrad (R : X → EReal) (ξ : StrongDual ℝ X) : X := by
  classical
  exact if h : ∃! x : X, R x ≠ ⊤ ∧ ∀ y : X, R x - (ξ x : EReal) ≤ R y - (ξ y : EReal)
    then h.choose else 0

/-- Defining `dite` formula of `banachConjGrad`. -/
theorem banachConjGrad_def (R : X → EReal) (ξ : StrongDual ℝ X) :
    banachConjGrad R ξ = @dite X
      (∃! x : X, R x ≠ ⊤ ∧ ∀ y : X, R x - (ξ x : EReal) ≤ R y - (ξ y : EReal))
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- Real representative of the Banach-space Fenchel conjugate
$R^*(\xi) = \sup_{x \in X} (\xi(x) - R(x))$ on $X^*$. -/
@[expose] def banachConj (R : X → EReal) (ξ : StrongDual ℝ X) : ℝ :=
  (TauCeti.fenchelConjugate TauCeti.strongDualPairing R ξ).toReal

/-- Defining formula of `banachConj`. -/
theorem banachConj_def (R : X → EReal) (ξ : StrongDual ℝ X) :
    banachConj R ξ = (TauCeti.fenchelConjugate TauCeti.strongDualPairing R ξ).toReal := rfl

@[grind =]
theorem banachConj_apply (R : X → EReal) (ξ : StrongDual ℝ X) :
    banachConj R ξ = (TauCeti.fenchelConjugate TauCeti.strongDualPairing R ξ).toReal := rfl

/-- The *subgradient Bregman distance* $D_R^\xi(y, x) = R(y) - R(x) - \xi(y - x)$ generated by
$R : X \to \overline{\mathbb{R}}$ at $(x, \xi) \in X \times X^*$ via its real representative. -/
@[expose] def banachSubgradBregmanDiv (R : X → EReal) (ξ : StrongDual ℝ X) (y x : X) : ℝ :=
  (R y).toReal - (R x).toReal - ξ (y - x)

/-- Defining formula of `banachSubgradBregmanDiv`. -/
theorem banachSubgradBregmanDiv_def (R : X → EReal) (ξ : StrongDual ℝ X) (y x : X) :
    banachSubgradBregmanDiv R ξ y x = (R y).toReal - (R x).toReal - ξ (y - x) := rfl

@[simp, grind =]
theorem banachSubgradBregmanDiv_self (R : X → EReal) (ξ : StrongDual ℝ X) (x : X) :
    banachSubgradBregmanDiv R ξ x x = 0 := by
  simp [banachSubgradBregmanDiv_def]

end DefsAndConvexity

/-! ### Subgradient Bregman Quadratic Bound and Three-Point Identities -/

section SubgradBregman

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Fenchel–Young representation $D_R^\xi(y, x) = R(y) + R^*(\xi) - \xi(y)$ when
$\xi \in \partial R(x)$. -/
theorem banachSubgradBregmanDiv_eq_add_banachConj {R : X → EReal} {ξ : StrongDual ℝ X} {x : X}
    (hξ : ξ ∈ TauCeti.subdifferential TauCeti.strongDualPairing R x) (y : X) :
    banachSubgradBregmanDiv R ξ y x = (R y).toReal + banachConj R ξ - ξ y := by
  have hfy :=
    TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential TauCeti.strongDualPairing
      hξ
  rw [TauCeti.strongDualPairing_apply] at hfy
  rw [banachSubgradBregmanDiv_def, banachConj_def, map_sub]
  linarith

/-- Nonnegativity of `banachSubgradBregmanDiv` for $\xi \in \partial R(x)$ and
$y \in \mathrm{dom}\,R$. -/
theorem banachSubgradBregmanDiv_nonneg {R : X → EReal} {ξ : StrongDual ℝ X} {x y : X}
    (hξ : ξ ∈ TauCeti.subdifferential TauCeti.strongDualPairing R x) (hy : R y ≠ ⊤) :
    0 ≤ banachSubgradBregmanDiv R ξ y x := by
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential TauCeti.strongDualPairing hξ hy
  rw [TauCeti.strongDualPairing_apply] at hle
  rw [banachSubgradBregmanDiv_def]
  linarith

/-- **Subgradient Bregman quadratic lower bound.** If $R$ is $\mu$-strongly convex,
$\xi \in \partial R(x)$, and $y \in \mathrm{dom}\,R$, then
$\mu \|y - x\|^2 \le D_R^\xi(y, x)$. -/
theorem mul_norm_sq_le_banachSubgradBregmanDiv {μ : ℝ} {R : X → EReal} {ξ : StrongDual ℝ X}
    {x y : X} (hR : IsERealStronglyConvex μ R)
    (hξ : ξ ∈ TauCeti.subdifferential TauCeti.strongDualPairing R x) (hy : R y ≠ ⊤) :
    μ * ‖y - x‖ ^ 2 ≤ banachSubgradBregmanDiv R ξ y x := by
  have hx : R x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential TauCeti.strongDualPairing hξ
  rw [mul_comm]
  refine le_of_forall_pos_le_one_mul fun t ht₀ ht₁ ↦ ?_
  set z : X := t • y + (1 - t) • x
  have hz : R z ≠ ⊤ := hR.segment_ne_top hy hx ht₀.le ht₁
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential TauCeti.strongDualPairing hξ hz
  rw [TauCeti.strongDualPairing_apply, show z - x = t • (y - x) by dsimp only [z]; module,
    map_smul, smul_eq_mul] at hsub
  have hseg := hR.toReal_segment_add_le hy hx ht₀.le ht₁
  have hmul : t * (‖y - x‖ ^ 2 * μ * (1 - t)) ≤ t * banachSubgradBregmanDiv R ξ y x := by
    rw [banachSubgradBregmanDiv_def]
    linarith
  exact le_of_mul_le_mul_left hmul ht₀

/-- **Symmetrization identity** for subgradient Bregman distances:
$D_R^{\xi_1}(x_2, x_1) + D_R^{\xi_2}(x_1, x_2) = (\xi_1 - \xi_2)(x_1 - x_2)$. -/
theorem banachSubgradBregmanDiv_symm_add (R : X → EReal) (ξ₁ ξ₂ : StrongDual ℝ X) (x₁ x₂ : X) :
    banachSubgradBregmanDiv R ξ₁ x₂ x₁ + banachSubgradBregmanDiv R ξ₂ x₁ x₂ =
      (ξ₁ - ξ₂) (x₁ - x₂) := by
  simp only [banachSubgradBregmanDiv_def, sub_apply, map_sub]
  ring

/-- **Three-point identity** for subgradient Bregman distances:
$(\xi_1 - \xi_2)(x_1 - z) = D_R^{\xi_1}(z, x_1) - D_R^{\xi_2}(z, x_2) + D_R^{\xi_2}(x_1, x_2)$. -/
theorem banachSubgradBregmanDiv_three_point (R : X → EReal) (ξ₁ ξ₂ : StrongDual ℝ X)
    (x₁ x₂ z : X) :
    (ξ₁ - ξ₂) (x₁ - z) =
      banachSubgradBregmanDiv R ξ₁ z x₁ - banachSubgradBregmanDiv R ξ₂ z x₂ +
        banachSubgradBregmanDiv R ξ₂ x₁ x₂ := by
  simp only [banachSubgradBregmanDiv_def, sub_apply, map_sub]
  ring

end SubgradBregman

/-! ### Quadratic Growth and Uniqueness on Normed Spaces -/

section NormedUniqueness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Quadratic growth over convex sets.** If $x_0 \in S \cap \mathrm{dom}\,R$ minimizes a
$\mu$-strongly convex functional $R$ over a convex set $S$, then
$\mu \|y - x_0\|^2 \le R(y) - R(x_0)$ for every $y \in S \cap \mathrm{dom}\,R$. -/
theorem mul_norm_sq_le_sub_of_isMinOn {μ : ℝ} {R : X → EReal} {S : Set X} {x₀ y : X}
    (hR : IsERealStronglyConvex μ R) (hS_conv : Convex ℝ S) (hx₀S : x₀ ∈ S) (hx₀_top : R x₀ ≠ ⊤)
    (hmin : IsMinOn R S x₀) (hyS : y ∈ S) (hy_top : R y ≠ ⊤) :
    μ * ‖y - x₀‖ ^ 2 ≤ (R y).toReal - (R x₀).toReal := by
  rw [mul_comm]
  refine le_of_forall_pos_le_one_mul fun t ht₀ ht₁ ↦ ?_
  set z : X := t • y + (1 - t) • x₀
  have hzS : z ∈ S := hS_conv hyS hx₀S ht₀.le (sub_nonneg.2 ht₁) (add_sub_cancel t 1)
  have hz_top : R z ≠ ⊤ := hR.segment_ne_top hy_top hx₀_top ht₀.le ht₁
  have hle_z : (R x₀).toReal ≤ (R z).toReal :=
    EReal.toReal_le_toReal (hmin hzS) (hR.ne_bot x₀) hz_top
  have hseg := hR.toReal_segment_add_le hy_top hx₀_top ht₀.le ht₁
  have hmul : t * (‖y - x₀‖ ^ 2 * μ * (1 - t)) ≤ t * ((R y).toReal - (R x₀).toReal) := by
    linarith
  exact le_of_mul_le_mul_left hmul ht₀

private lemma eq_of_isMinOn_of_isERealStronglyConvex {μ : ℝ} {R : X → EReal} {S : Set X}
    {x₀ x₁ : X} (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hS_conv : Convex ℝ S)
    (hx₀S : x₀ ∈ S) (hx₀_top : R x₀ ≠ ⊤) (hmin₀ : IsMinOn R S x₀)
    (hx₁S : x₁ ∈ S) (hx₁_top : R x₁ ≠ ⊤) (hmin₁ : IsMinOn R S x₁) : x₁ = x₀ := by
  have h₁ := mul_norm_sq_le_sub_of_isMinOn hR hS_conv hx₀S hx₀_top hmin₀ hx₁S hx₁_top
  have h₂ := mul_norm_sq_le_sub_of_isMinOn hR hS_conv hx₁S hx₁_top hmin₁ hx₀S hx₀_top
  have hsq : ‖x₁ - x₀‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x₁ - x₀‖]
  have hnorm : ‖x₁ - x₀‖ = 0 := sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)

/-- Uniqueness characterization of `banachConjGrad`: any global minimizer $x \in \mathrm{dom}\,R$
of $y \mapsto R(y) - \xi(y)$ equals `banachConjGrad R ξ`. -/
theorem banachConjGrad_eq_of_isMin {μ : ℝ} {R : X → EReal} {ξ : StrongDual ℝ X} {x : X}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hx : R x ≠ ⊤)
    (hmin : ∀ y : X, R x - (ξ x : EReal) ≤ R y - (ξ y : EReal)) :
    banachConjGrad R ξ = x := by
  have hex : ∃! x₀ : X, R x₀ ≠ ⊤ ∧ ∀ y : X, R x₀ - (ξ x₀ : EReal) ≤ R y - (ξ y : EReal) := by
    refine ⟨x, ⟨hx, hmin⟩, fun x' ⟨hx', hmin'⟩ ↦ ?_⟩
    exact eq_of_isMinOn_of_isERealStronglyConvex hμ (hR.sub_strongDual ξ) convex_univ
      (mem_univ x) (sub_coe_ne_top_iff.2 hx) (isMinOn_univ_iff.2 hmin)
      (mem_univ x') (sub_coe_ne_top_iff.2 hx') (isMinOn_univ_iff.2 hmin')
  rw [banachConjGrad_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (hex.choose_spec.2 x ⟨hx, hmin⟩).symm

/-- Subgradient uniqueness characterization of `banachConjGrad`: if $\xi \in \partial R(x)$, then
`banachConjGrad R ξ = x`. -/
theorem banachConjGrad_eq_of_mem_subdifferential {μ : ℝ} {R : X → EReal} {ξ : StrongDual ℝ X}
    {x : X} (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R)
    (hξ : ξ ∈ TauCeti.subdifferential TauCeti.strongDualPairing R x) :
    banachConjGrad R ξ = x := by
  have hx : R x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential TauCeti.strongDualPairing hξ
  refine banachConjGrad_eq_of_isMin hμ hR hx fun y ↦ ?_
  rcases eq_or_ne (R y) ⊤ with hy | hy
  · rw [hy, EReal.top_sub_coe]; exact le_top
  · have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential TauCeti.strongDualPairing hξ hy
    rw [TauCeti.strongDualPairing_apply, map_sub] at hsub
    rw [← EReal.coe_toReal hx (hR.ne_bot x), ← EReal.coe_toReal hy (hR.ne_bot y),
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

end NormedUniqueness

/-! ### Constrained Minimization and Zălinescu Conjugate Duality on Banach Spaces -/

section BanachMinAndConjugate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Constrained unique minimization on Banach spaces.** Every lower semicontinuous
$\mu$-strongly convex functional ($\mu > 0$) on a Banach space $X$ attains a unique minimum over
any closed convex set $S \subseteq X$ intersecting $\mathrm{dom}\,R$. -/
theorem existsUnique_isMinOn_of_isERealStronglyConvex {μ : ℝ} {R : X → EReal} {S : Set X}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hlsc : LowerSemicontinuous R)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (hS_dom : ∃ x ∈ S, R x ≠ ⊤) :
    ∃! x₀ : X, x₀ ∈ S ∧ R x₀ ≠ ⊤ ∧ ∀ y ∈ S, R x₀ ≤ R y := by
  obtain ⟨x_dom, hx_dom_S, hx_dom_top⟩ := hS_dom
  set D : Set X := {x ∈ S | R x ≠ ⊤}
  have hx_dom_D : x_dom ∈ D := ⟨hx_dom_S, hx_dom_top⟩
  have hlt : (((R x_dom).toReal - 1 : ℝ) : EReal) < R x_dom := by
    conv_rhs => rw [← EReal.coe_toReal hx_dom_top (hR.ne_bot x_dom)]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨ℓ, c, hminor, -⟩ :=
    TauCeti.exists_affine_le_of_lt (hR.convex_epigraph hμ.le) hlsc hR.ne_bot hlt
  set B : ℝ := 2 * (ℓ x_dom + c) - ‖ℓ‖ ^ 2 / (2 * μ) - (R x_dom).toReal
  have hbdd : BddBelow ((fun x ↦ (R x).toReal) '' D) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, ⟨hxS, hx_top⟩, rfl⟩
    set w : X := (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • x_dom
    have hw_top : R w ≠ ⊤ := hR.segment_ne_top hx_top hx_dom_top (by norm_num) (by norm_num)
    have hseg := hR.toReal_segment_add_le hx_top hx_dom_top (t := 1 / 2) (by norm_num) (by norm_num)
    have hmin_w : ℓ w + c ≤ (R w).toReal := by
      have hw := hminor w
      rwa [← EReal.coe_toReal hw_top (hR.ne_bot w), EReal.coe_le_coe_iff] at hw
    have hw_eq : w = x_dom + (1 / 2 : ℝ) • (x - x_dom) := by dsimp only [w]; module
    have hℓ_w : ℓ x_dom - (1 / 2 : ℝ) * (‖ℓ‖ * ‖x - x_dom‖) ≤ ℓ w := by
      rw [hw_eq, map_add, map_smul, smul_eq_mul]
      linarith [neg_le_of_abs_le (ℓ.le_opNorm (x - x_dom))]
    have hsq : 0 ≤ (μ / 4) * (‖x - x_dom‖ - ‖ℓ‖ / μ) ^ 2 := by positivity
    have hsq_exp : (μ / 4) * (‖x - x_dom‖ - ‖ℓ‖ / μ) ^ 2 =
        (μ / 4) * ‖x - x_dom‖ ^ 2 - (1 / 2 : ℝ) * (‖ℓ‖ * ‖x - x_dom‖) + ‖ℓ‖ ^ 2 / (4 * μ) := by
      field_simp [hμ.ne']; ring
    have hcoef : μ * (1 / 2 : ℝ) * (1 - 1 / 2) * ‖x - x_dom‖ ^ 2 =
        (μ / 4) * ‖x - x_dom‖ ^ 2 := by ring
    have hrhs : (1 / 2 : ℝ) * (R x).toReal + (1 - 1 / 2) * (R x_dom).toReal =
        ((R x).toReal + (R x_dom).toReal) / 2 := by ring
    have hdiv : 2 * (‖ℓ‖ ^ 2 / (4 * μ)) = ‖ℓ‖ ^ 2 / (2 * μ) := by ring
    dsimp only [B, w] at hseg hmin_w hℓ_w ⊢
    linarith
  have hne_img : ((fun x ↦ (R x).toReal) '' D).Nonempty := ⟨(R x_dom).toReal, x_dom, hx_dom_D, rfl⟩
  set m : ℝ := sInf ((fun x ↦ (R x).toReal) '' D)
  have hm_le : ∀ x ∈ D, m ≤ (R x).toReal := fun x hx ↦ csInf_le hbdd ⟨x, hx, rfl⟩
  have hex_seq : ∀ k : ℕ, ∃ x ∈ D, (R x).toReal < m + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨x, hxD, rfl⟩, hlt_k⟩ := exists_lt_of_csInf_lt hne_img
      (lt_add_of_pos_right m (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨x, hxD, hlt_k⟩
  choose u hu_D hu_lt using hex_seq
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / (μ * ε ^ 2))
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    set mid : X := (1 / 2 : ℝ) • u j + (1 - 1 / 2 : ℝ) • u k
    have hmid_S : mid ∈ S :=
      hS_conv (hu_D j).1 (hu_D k).1 (by norm_num) (by norm_num) (by norm_num)
    have hmid_top : R mid ≠ ⊤ :=
      hR.segment_ne_top (hu_D j).2 (hu_D k).2 (by norm_num) (by norm_num)
    have hm_mid : m ≤ (R mid).toReal := hm_le mid ⟨hmid_S, hmid_top⟩
    have hseg := hR.toReal_segment_add_le (hu_D j).2 (hu_D k).2
      (t := 1 / 2) (by norm_num) (by norm_num)
    have hbound : (μ / 4) * ‖u j - u k‖ ^ 2 <
        (1 / 2 : ℝ) * (1 / ((j : ℝ) + 1) + 1 / ((k : ℝ) + 1)) := by
      dsimp only [mid] at hm_mid
      linarith [hu_lt j, hu_lt k]
    have hj_pos : (4 / (μ * ε ^ 2) : ℝ) < (j : ℝ) + 1 := by
      have hj' : (N : ℝ) ≤ j := Nat.cast_le.2 hj
      linarith
    have hk_pos : (4 / (μ * ε ^ 2) : ℝ) < (k : ℝ) + 1 := by
      have hk' : (N : ℝ) ≤ k := Nat.cast_le.2 hk
      linarith
    have hμ_pos : 0 < μ * ε ^ 2 := by positivity
    have hj_inv : 1 / ((j : ℝ) + 1) < μ * ε ^ 2 / 4 := by
      rw [div_lt_iff₀ (by positivity), div_mul_eq_mul_div, lt_div_iff₀ (by norm_num)]
      have h1 := (div_lt_iff₀ hμ_pos).1 hj_pos
      linarith
    have hk_inv : 1 / ((k : ℝ) + 1) < μ * ε ^ 2 / 4 := by
      rw [div_lt_iff₀ (by positivity), div_mul_eq_mul_div, lt_div_iff₀ (by norm_num)]
      have h1 := (div_lt_iff₀ hμ_pos).1 hk_pos
      linarith
    have hsq_lt : ‖u j - u k‖ ^ 2 < ε ^ 2 := by
      have h2 : (μ / 4) * ‖u j - u k‖ ^ 2 < (μ / 4) * ε ^ 2 := by linarith
      exact lt_of_mul_lt_mul_left h2 (by positivity)
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (u j - u k)]
  obtain ⟨x₀, hx₀_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx₀S : x₀ ∈ S := hS_closed.mem_of_tendsto hx₀_lim (Eventually.of_forall fun k ↦ (hu_D k).1)
  have hx₀_le_m : R x₀ ≤ (m : EReal) := by
    have hlim_m : Tendsto (fun k : ℕ ↦ m + 1 / ((k : ℝ) + 1)) atTop (𝓝 m) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := m)).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine lsc_le_of_tendsto_le hlsc hx₀_lim hlim_m (Eventually.of_forall fun k ↦ ?_)
    rw [← EReal.coe_toReal (hu_D k).2 (hR.ne_bot (u k)), EReal.coe_le_coe_iff]
    exact (hu_lt k).le
  have hx₀_top : R x₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top m) hx₀_le_m
  have hx₀_min : ∀ y ∈ S, R x₀ ≤ R y := fun y hyS ↦ by
    rcases eq_or_ne (R y) ⊤ with hy_top | hy_top
    · rw [hy_top]; exact le_top
    · exact hx₀_le_m.trans (by
        rw [← EReal.coe_toReal hy_top (hR.ne_bot y), EReal.coe_le_coe_iff]
        exact hm_le y ⟨hyS, hy_top⟩)
  refine ⟨x₀, ⟨hx₀S, hx₀_top, hx₀_min⟩, fun x₁ ⟨hx₁S, hx₁_top, hx₁_min⟩ ↦ ?_⟩
  exact eq_of_isMinOn_of_isERealStronglyConvex hμ hR hS_conv
    hx₀S hx₀_top (isMinOn_iff.2 hx₀_min) hx₁S hx₁_top (isMinOn_iff.2 hx₁_min)

/-- `IsMinOn` formulation of constrained unique minimization on Banach spaces. -/
theorem existsUnique_mem_and_isMinOn_of_isERealStronglyConvex {μ : ℝ} {R : X → EReal} {S : Set X}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hlsc : LowerSemicontinuous R)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (hS_dom : ∃ x ∈ S, R x ≠ ⊤) :
    ∃! x₀ : X, x₀ ∈ S ∧ R x₀ ≠ ⊤ ∧ IsMinOn R S x₀ := by
  simpa only [isMinOn_iff] using
    existsUnique_isMinOn_of_isERealStronglyConvex hμ hR hlsc hS_closed hS_conv hS_dom

/-- Existence and uniqueness of the global minimizer of the tilted functional
$x \mapsto R(x) - \xi(x)$ for every $\xi \in X^*$. -/
theorem existsUnique_banachConjGrad_isMin {μ : ℝ} {R : X → EReal}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hdom : ∃ x, R x ≠ ⊤)
    (hlsc : LowerSemicontinuous R) (ξ : StrongDual ℝ X) :
    ∃! x₀ : X, R x₀ ≠ ⊤ ∧ ∀ y : X, R x₀ - (ξ x₀ : EReal) ≤ R y - (ξ y : EReal) := by
  obtain ⟨x_dom, hx_dom⟩ := hdom
  have hex := existsUnique_isMinOn_of_isERealStronglyConvex hμ (hR.sub_strongDual ξ)
    (lowerSemicontinuous_sub_strongDual hlsc ξ) isClosed_univ convex_univ
    ⟨x_dom, mem_univ x_dom, sub_coe_ne_top_iff.2 hx_dom⟩
  simpa only [mem_univ, true_and, forall_const, sub_coe_ne_top_iff] using hex

/-- For proper lower semicontinuous $\mu$-strongly convex $R$ ($\mu > 0$),
`banachConjGrad R ξ` lies in $\mathrm{dom}\,R$. -/
theorem banachConjGrad_ne_top {μ : ℝ} {R : X → EReal}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hdom : ∃ x, R x ≠ ⊤)
    (hlsc : LowerSemicontinuous R) (ξ : StrongDual ℝ X) :
    R (banachConjGrad R ξ) ≠ ⊤ := by
  have hex := existsUnique_banachConjGrad_isMin hμ hR hdom hlsc ξ
  rw [banachConjGrad_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.1.1

/-- `banachConjGrad R ξ` globally minimizes the tilted functional $x \mapsto R(x) - \xi(x)$. -/
theorem banachConjGrad_isMin {μ : ℝ} {R : X → EReal}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hdom : ∃ x, R x ≠ ⊤)
    (hlsc : LowerSemicontinuous R) (ξ : StrongDual ℝ X) (x : X) :
    R (banachConjGrad R ξ) - (ξ (banachConjGrad R ξ) : EReal) ≤ R x - (ξ x : EReal) := by
  have hex := existsUnique_banachConjGrad_isMin hμ hR hdom hlsc ξ
  rw [banachConjGrad_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.1.2 x

/-- First-order subdifferential optimality: $\xi \in \partial R(x_\xi)$ for
`x_ξ = banachConjGrad R ξ`. -/
theorem banachConjGrad_mem_subdifferential {μ : ℝ} {R : X → EReal}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hdom : ∃ x, R x ≠ ⊤)
    (hlsc : LowerSemicontinuous R) (ξ : StrongDual ℝ X) :
    ξ ∈ TauCeti.subdifferential TauCeti.strongDualPairing R (banachConjGrad R ξ) := by
  have hx := banachConjGrad_ne_top hμ hR hdom hlsc ξ
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le TauCeti.strongDualPairing
    hR.ne_bot hx).2 fun y hy ↦ ?_
  have hmin := banachConjGrad_isMin hμ hR hdom hlsc ξ y
  rw [← EReal.coe_toReal hx (hR.ne_bot _), ← EReal.coe_toReal hy (hR.ne_bot y),
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hmin
  rw [TauCeti.strongDualPairing_apply, map_sub]
  linarith

/-- Subdifferential reciprocity: $\xi \in \partial R(x)$ holds if and only if
`banachConjGrad R ξ = x`. -/
theorem mem_subdifferential_iff_banachConjGrad_eq {μ : ℝ} {R : X → EReal}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hdom : ∃ x, R x ≠ ⊤)
    (hlsc : LowerSemicontinuous R) (ξ : StrongDual ℝ X) (x : X) :
    ξ ∈ TauCeti.subdifferential TauCeti.strongDualPairing R x ↔ banachConjGrad R ξ = x :=
  ⟨banachConjGrad_eq_of_mem_subdifferential hμ hR,
    fun h ↦ h ▸ banachConjGrad_mem_subdifferential hμ hR hdom hlsc ξ⟩

/-- Exact real attainment formula for `banachConj`:
$R^*(\xi) = \xi(x_\xi) - R(x_\xi)$. -/
theorem banachConj_eq {μ : ℝ} {R : X → EReal}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hdom : ∃ x, R x ≠ ⊤)
    (hlsc : LowerSemicontinuous R) (ξ : StrongDual ℝ X) :
    banachConj R ξ = ξ (banachConjGrad R ξ) - (R (banachConjGrad R ξ)).toReal := by
  have hsub := banachConjGrad_mem_subdifferential hμ hR hdom hlsc ξ
  have hx := banachConjGrad_ne_top hμ hR hdom hlsc ξ
  have hconj := TauCeti.fenchelConjugate_eq_of_mem_subdifferential TauCeti.strongDualPairing hsub
  rw [TauCeti.strongDualPairing_apply, ← EReal.coe_toReal hx (hR.ne_bot _), ← EReal.coe_sub]
    at hconj
  rw [banachConj_def, hconj, EReal.toReal_coe]

/-- The extended-real Fenchel conjugate $R^*(\xi)$ is finite everywhere on $X^*$ and equals
`(banachConj R ξ : EReal)`. -/
theorem fenchelConjugate_eq_coe_banachConj {μ : ℝ} {R : X → EReal}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hdom : ∃ x, R x ≠ ⊤)
    (hlsc : LowerSemicontinuous R) (ξ : StrongDual ℝ X) :
    TauCeti.fenchelConjugate TauCeti.strongDualPairing R ξ = (banachConj R ξ : EReal) := by
  have hsub := banachConjGrad_mem_subdifferential hμ hR hdom hlsc ξ
  have hx := banachConjGrad_ne_top hμ hR hdom hlsc ξ
  have hconj := TauCeti.fenchelConjugate_eq_of_mem_subdifferential TauCeti.strongDualPairing hsub
  rw [TauCeti.strongDualPairing_apply, ← EReal.coe_toReal hx (hR.ne_bot _), ← EReal.coe_sub,
    ← banachConj_eq hμ hR hdom hlsc ξ] at hconj
  exact hconj

/-- **$(2\mu)^{-1}$-Lipschitz stability of `banachConjGrad`.** For all $\xi_1, \xi_2 \in X^*$,
$\|x_{\xi_1} - x_{\xi_2}\| \le \|\xi_1 - \xi_2\|_{X^*} / (2\mu)$. -/
theorem norm_banachConjGrad_sub_le {μ : ℝ} {R : X → EReal}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hdom : ∃ x, R x ≠ ⊤)
    (hlsc : LowerSemicontinuous R) (ξ₁ ξ₂ : StrongDual ℝ X) :
    ‖banachConjGrad R ξ₁ - banachConjGrad R ξ₂‖ ≤ ‖ξ₁ - ξ₂‖ / (2 * μ) := by
  set x₁ := banachConjGrad R ξ₁
  set x₂ := banachConjGrad R ξ₂
  rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with h0 | hpos
  · rw [← h0]; positivity
  · have h₁ := mul_norm_sq_le_banachSubgradBregmanDiv hR
      (banachConjGrad_mem_subdifferential hμ hR hdom hlsc ξ₁)
      (banachConjGrad_ne_top hμ hR hdom hlsc ξ₂)
    have h₂ := mul_norm_sq_le_banachSubgradBregmanDiv hR
      (banachConjGrad_mem_subdifferential hμ hR hdom hlsc ξ₂)
      (banachConjGrad_ne_top hμ hR hdom hlsc ξ₁)
    rw [norm_sub_rev x₂ x₁] at h₁
    have hsym := banachSubgradBregmanDiv_symm_add R ξ₁ ξ₂ x₁ x₂
    have hop : (ξ₁ - ξ₂) (x₁ - x₂) ≤ ‖ξ₁ - ξ₂‖ * ‖x₁ - x₂‖ :=
      (le_abs_self _).trans ((ξ₁ - ξ₂).le_opNorm (x₁ - x₂))
    have hmul : ‖x₁ - x₂‖ * (2 * μ * ‖x₁ - x₂‖) ≤ ‖x₁ - x₂‖ * ‖ξ₁ - ξ₂‖ := by
      dsimp only [x₁, x₂] at h₁ h₂ hsym hop ⊢
      nlinarith
    have hle := le_of_mul_le_mul_left hmul hpos
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- Continuity of the conjugate minimizer map $\xi \mapsto x_\xi$ from $X^*$ to $X$. -/
theorem continuous_banachConjGrad {μ : ℝ} {R : X → EReal}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hdom : ∃ x, R x ≠ ⊤)
    (hlsc : LowerSemicontinuous R) :
    Continuous (banachConjGrad R) := by
  rw [Metric.continuous_iff]
  intro ξ ε hε
  refine ⟨2 * μ * ε, by positivity, fun η hη ↦ ?_⟩
  rw [dist_eq_norm] at hη ⊢
  have hlip := norm_banachConjGrad_sub_le hμ hR hdom hlsc η ξ
  have hlt : ‖η - ξ‖ / (2 * μ) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact hlip.trans_lt hlt

/-- Quadratic smoothness sandwich for `banachConj`:
$0 \le R^*(\xi + h) - R^*(\xi) - h(x_\xi) \le \|h\|_{X^*}^2 / (2\mu)$. -/
theorem banachConj_sub_sandwich {μ : ℝ} {R : X → EReal}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hdom : ∃ x, R x ≠ ⊤)
    (hlsc : LowerSemicontinuous R) (ξ h : StrongDual ℝ X) :
    0 ≤ banachConj R (ξ + h) - banachConj R ξ - h (banachConjGrad R ξ) ∧
      banachConj R (ξ + h) - banachConj R ξ - h (banachConjGrad R ξ) ≤ ‖h‖ ^ 2 / (2 * μ) := by
  set x₀ := banachConjGrad R ξ
  set x₁ := banachConjGrad R (ξ + h)
  have hx₀ := banachConjGrad_ne_top hμ hR hdom hlsc ξ
  have hx₁ := banachConjGrad_ne_top hμ hR hdom hlsc (ξ + h)
  have hfy₀ := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing R x₀ (ξ + h)
  rw [fenchelConjugate_eq_coe_banachConj hμ hR hdom hlsc (ξ + h), TauCeti.strongDualPairing_apply,
    ← EReal.coe_toReal hx₀ (hR.ne_bot x₀), ← EReal.coe_sub, EReal.coe_le_coe_iff,
    add_apply] at hfy₀
  have hfy₁ := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing R x₁ ξ
  rw [fenchelConjugate_eq_coe_banachConj hμ hR hdom hlsc ξ, TauCeti.strongDualPairing_apply,
    ← EReal.coe_toReal hx₁ (hR.ne_bot x₁), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy₁
  have hc₀ := banachConj_eq hμ hR hdom hlsc ξ
  have hc₁ := banachConj_eq hμ hR hdom hlsc (ξ + h)
  rw [add_apply] at hc₁
  have hlow : 0 ≤ banachConj R (ξ + h) - banachConj R ξ - h x₀ := by
    dsimp only [x₀] at hfy₀ ⊢; linarith
  have hup₁ : banachConj R (ξ + h) - banachConj R ξ - h x₀ ≤ h (x₁ - x₀) := by
    rw [map_sub]; dsimp only [x₀, x₁] at hfy₁ hc₁ ⊢; linarith
  have hup₂ : h (x₁ - x₀) ≤ ‖h‖ * ‖x₁ - x₀‖ := (le_abs_self _).trans (h.le_opNorm (x₁ - x₀))
  have hlip : ‖x₁ - x₀‖ ≤ ‖h‖ / (2 * μ) := by
    simpa [x₁, x₀] using norm_banachConjGrad_sub_le hμ hR hdom hlsc (ξ + h) ξ
  have hmul : ‖h‖ * ‖x₁ - x₀‖ ≤ ‖h‖ ^ 2 / (2 * μ) :=
    (mul_le_mul_of_nonneg_left hlip (norm_nonneg h)).trans_eq (by ring)
  exact ⟨hlow, hup₁.trans (hup₂.trans hmul)⟩

/-- **Zălinescu's Banach-space conjugate differentiability theorem.** The real conjugate
`banachConj R` has Fréchet derivative `ContinuousLinearMap.apply ℝ ℝ (banachConjGrad R ξ)` at
every $\xi \in X^*$. -/
theorem hasFDerivAt_banachConj {μ : ℝ} {R : X → EReal}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hdom : ∃ x, R x ≠ ⊤)
    (hlsc : LowerSemicontinuous R) (ξ : StrongDual ℝ X) :
    HasFDerivAt (banachConj R) (ContinuousLinearMap.apply ℝ ℝ (banachConjGrad R ξ)) ξ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : StrongDual ℝ X) (by positivity : 0 < 2 * μ * c)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  obtain ⟨hlow, hup⟩ := banachConj_sub_sandwich hμ hR hdom hlsc ξ h
  simp only [ContinuousLinearMap.apply_apply, Real.norm_eq_abs, abs_of_nonneg hlow]
  have hh_div : ‖h‖ / (2 * μ) ≤ c := (div_le_iff₀ (by positivity)).2 (by linarith)
  calc
    banachConj R (ξ + h) - banachConj R ξ - h (banachConjGrad R ξ)
      ≤ (‖h‖ / (2 * μ)) * ‖h‖ := hup.trans_eq (by ring)
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh_div (norm_nonneg h)

/-- Global Fréchet differentiability of `banachConj R` on $X^*$. -/
theorem differentiable_banachConj {μ : ℝ} {R : X → EReal}
    (hμ : 0 < μ) (hR : IsERealStronglyConvex μ R) (hdom : ∃ x, R x ≠ ⊤)
    (hlsc : LowerSemicontinuous R) :
    Differentiable ℝ (banachConj R) :=
  fun ξ ↦ (hasFDerivAt_banachConj hμ hR hdom hlsc ξ).differentiableAt

end BanachMinAndConjugate

/-! ### Concrete Positive and Negative Separation Witnesses -/

section Witnesses

/-- On any real seminormed inner product space $H$, the quadratic potential
$x \mapsto \frac{1}{2}\|x\|^2$ is $(1/2)$-strongly convex. -/
theorem isERealStronglyConvex_half_norm_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsERealStronglyConvex (1 / 2) (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  refine ⟨fun x ↦ EReal.coe_ne_bot _, fun x y _ _ t _ _ ↦ ?_⟩
  simp only [EReal.toReal_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, norm_sub_sq_real]
  exact le_of_eq (by ring)

/-- Concrete positive witness on $\mathbb{R}$: $x \mapsto \frac{1}{2}x^2$ is $(1/2)$-strongly
convex. -/
theorem isERealStronglyConvex_halfSq_real :
    IsERealStronglyConvex (1 / 2) (fun x : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)) := by
  simpa [Real.norm_eq_abs, sq_abs] using isERealStronglyConvex_half_norm_sq (H := ℝ)

/-- Sharpness of the modulus $1 / 2$ for $x \mapsto \frac{1}{2}x^2$ on $\mathbb{R}$. -/
theorem not_isERealStronglyConvex_halfSq_real_of_gt {μ : ℝ} (hμ : 1 / 2 < μ) :
    ¬ IsERealStronglyConvex μ (fun x : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)) := by
  intro hR
  have hseg := hR.toReal_segment_add_le (x := 1) (y := 0) (EReal.coe_ne_top _)
    (EReal.coe_ne_top _) (t := 1 / 2) (by norm_num) (by norm_num)
  simp only [EReal.toReal_coe, smul_eq_mul, sub_zero, norm_one] at hseg
  norm_num at hseg
  linarith

/-- Explicit conjugate minimizer $x_\xi = \xi(1)$ for $x \mapsto \frac{1}{2}x^2$ on $\mathbb{R}$. -/
theorem banachConjGrad_halfSq_real (ξ : StrongDual ℝ ℝ) :
    banachConjGrad (fun x : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)) ξ = ξ 1 := by
  refine banachConjGrad_eq_of_isMin (μ := 1 / 2) (by norm_num) isERealStronglyConvex_halfSq_real
    (EReal.coe_ne_top _) fun y ↦ ?_
  rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hy : ξ y = y * ξ 1 := by simpa [smul_eq_mul] using ξ.map_smul y (1 : ℝ)
  have hξ : ξ (ξ 1) = (ξ 1) * ξ 1 := by simpa [smul_eq_mul] using ξ.map_smul (ξ 1) (1 : ℝ)
  rw [hy, hξ]
  have hsq : 0 ≤ (1 / 2 : ℝ) * (y - ξ 1) ^ 2 := by positivity
  linarith [show (1 / 2 : ℝ) * (y - ξ 1) ^ 2 =
    ((1 / 2 : ℝ) * y ^ 2 - y * ξ 1) - ((1 / 2 : ℝ) * (ξ 1) ^ 2 - ξ 1 * ξ 1) by ring]

/-- Explicit Fenchel conjugate $R_{\mathrm{sq}}^*(\xi) = \frac{1}{2}\xi(1)^2$ on $\mathbb{R}$. -/
theorem banachConj_halfSq_real (ξ : StrongDual ℝ ℝ) :
    banachConj (fun x : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)) ξ =
      (1 / 2 : ℝ) * (ξ 1) ^ 2 := by
  have hlsc : LowerSemicontinuous (fun x : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp (continuous_const.mul (continuous_pow 2))).lowerSemicontinuous
  rw [banachConj_eq (μ := 1 / 2) (by norm_num) isERealStronglyConvex_halfSq_real
    ⟨0, EReal.coe_ne_top _⟩ hlsc ξ, banachConjGrad_halfSq_real ξ, EReal.toReal_coe]
  have hξ : ξ (ξ 1) = (ξ 1) * ξ 1 := by simpa [smul_eq_mul] using ξ.map_smul (ξ 1) (1 : ℝ)
  rw [hξ]; ring

/-- The absolute-value functional $x \mapsto |x|$ on $\mathbb{R}$ is proper. -/
theorem isProper_abs_real : TauCeti.IsProper (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) :=
  TauCeti.isProper_coe (fun x : ℝ ↦ |x|)

/-- The absolute-value functional $x \mapsto |x|$ on $\mathbb{R}$ is $0$-strongly convex (hence has
convex epigraph and convex effective domain). -/
theorem isERealStronglyConvex_zero_abs_real :
    IsERealStronglyConvex 0 (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) := by
  refine ⟨fun x ↦ EReal.coe_ne_bot _, fun x y _ _ t ht₀ ht₁ ↦ ?_⟩
  simp only [zero_mul, EReal.coe_zero, add_zero, EReal.toReal_coe, smul_eq_mul,
    EReal.coe_le_coe_iff]
  calc
    |t * x + (1 - t) * y| ≤ |t * x| + |(1 - t) * y| := abs_add_le _ _
    _ = t * |x| + (1 - t) * |y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht₀, abs_of_nonneg (sub_nonneg.2 ht₁)]

/-- Concrete negative witness on $\mathbb{R}$: the proper lower semicontinuous convex functional
$x \mapsto |x|$ is not $\mu$-strongly convex for any $\mu > 0$. -/
theorem not_isERealStronglyConvex_abs_real {μ : ℝ} (hμ : 0 < μ) :
    ¬ IsERealStronglyConvex μ (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) := by
  intro hR
  have hseg := hR.toReal_segment_add_le (x := 1) (y := 0) (EReal.coe_ne_top _)
    (EReal.coe_ne_top _) (t := 1 / 2) (by norm_num) (by norm_num)
  simp only [EReal.toReal_coe, smul_eq_mul, sub_zero, norm_one] at hseg
  norm_num at hseg
  linarith

end Witnesses

end PaperLib.Optimization
