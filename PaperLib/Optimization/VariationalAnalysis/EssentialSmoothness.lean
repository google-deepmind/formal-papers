/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.Data.EReal.Quantale

/-!
# Classical Essential Smoothness, Switching Duality, and Soloviov's Convexity Theorem

Domain-guarded extended-real subtraction and multi-term Toland–Singer / Bauschke–Combettes Fenchel
switching duality, quadratic perturbation subdifferential calculus and invariance of essential
smoothness, equivalence between subdifferential single-valuedness (`IsEssentiallySmooth`) and
classical boundary-steep Fréchet differentiability (`IsRockafellarEssentiallySmooth`),
relative-interior subdifferentiability, Soloviov's finite-dimensional convexity theorem for proper
lower-semicontinuous functionals with essentially smooth Fenchel conjugate, inheritance of strong
convexity and lower semicontinuity under supremum convolutions, and constant-difference uniqueness
of $\Gamma_0(H)$ potentials with identical subdifferentials.

## Main declarations

- Switching duality: `erealDomSub`, `erealDomSub_top_left`, `erealDomSub_of_ne_top`,
  `erealDomSub_coe_left`, `erealDomSub_coe_coe`, `erealDomSub_zero_right`,
  `fenchelConjugate_erealDomSub_sum`, `fenchelConjugate_erealDomSub`,
  `iSup_forall_ne_top_sub_sum_eq_iSup`, `iSup_forall_ne_top_sub_sum_eq_iSup_erealDomSub`.
- Quadratic perturbation & classical essential smoothness:
  `mem_subdifferential_add_coe_mul_halfNormSq_iff`, `mem_subdifferential_add_halfNormSq_iff`,
  `isEssentiallySmooth_add_coe_mul_halfNormSq_iff`, `isEssentiallySmooth_add_halfNormSq_iff`,
  `IsRockafellarEssentiallySmooth`,
  `IsRockafellarEssentiallySmooth.subdifferential_eq_singleton_of_mem_interior`,
  `IsRockafellarEssentiallySmooth.subdifferential_eq_empty_of_notMem_interior`,
  `IsRockafellarEssentiallySmooth.isEssentiallySmooth`,
  `IsEssentiallySmooth.subdifferential_eq_empty_of_notMem_interior`,
  `IsEssentiallySmooth.hasGradientAt_toReal_of_mem_interior`,
  `IsEssentiallySmooth.differentiableAt_toReal_of_mem_interior`,
  `IsEssentiallySmooth.isRockafellarEssentiallySmooth`,
  `InGamma0.isEssentiallySmooth_iff_isRockafellarEssentiallySmooth`.
- Soloviov's convexity theorem, supremum inheritance, & subdifferential integration:
  `intrinsicInterior_effDom_subset_effectiveDomain_subdifferential`,
  `InGamma0.intrinsicInterior_effDom_subset_effectiveDomain_subdifferential`,
  `biconjugate_eq_of_isEssentiallySmooth_fenchelConjugate`,
  `inGamma0_of_isEssentiallySmooth_fenchelConjugate`,
  `convex_epigraph_of_isEssentiallySmooth_fenchelConjugate`,
  `lowerSemicontinuous_and_isStronglyConvexWith_of_eq_iSup_add_sub`,
  `inGamma0_of_eq_iSup_add_sub`, `InGamma0.exists_eq_add_const_of_subdifferential_eq`,
  `InGamma0.subdifferential_eq_iff_exists_eq_add_const`,
  `isRockafellarEssentiallySmooth_halfNormSq`,
  `not_isRockafellarEssentiallySmooth_charIndicator_closedBall`,
  `exists_proper_lsc_not_convex_epigraph`,
  `exists_proper_isEssentiallySmooth_fenchelConjugate_not_convex_epigraph`.

## References

* Xianfu Wang, Heinz H. Bauschke, *The Bregman Proximal Average*, arXiv:2108.11440 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open MonotoneOperator (IsAtMostSingleValued effectiveDomain)
open TauCeti (fenchelConjugate subdifferential)
open scoped InnerProductSpace NNReal

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (ha : ∀ i ∈ s, a i ≠ ⊥) : (∑ i ∈ s, a i) ≠ ⊥ :=
  Finset.sum_induction a (· ≠ ⊥) (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp) ha

private lemma sum_ereal_eq_coe {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (hbot : ∀ i ∈ s, a i ≠ ⊥) (htop : ∀ i ∈ s, a i ≠ ⊤) :
    (∑ i ∈ s, a i) = ((∑ i ∈ s, (a i).toReal : ℝ) : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add,
      ih (fun j hj ↦ hbot j (Finset.mem_cons_of_mem hj))
        (fun j hj ↦ htop j (Finset.mem_cons_of_mem hj)),
      EReal.coe_toReal (htop i (Finset.mem_cons_self i t)) (hbot i (Finset.mem_cons_self i t))]

private lemma iSup_coe_add_iSup_coe {α β : Type*} (p : α → ℝ) (q : β → ℝ) :
    (⨆ a, (p a : EReal)) + (⨆ b, (q b : EReal)) = ⨆ (a : α) (b : β), ((p a + q b : ℝ) : EReal) := by
  rw [AddQuantale.iSup_add_distrib]
  simp only [AddQuantale.add_iSup_distrib, EReal.coe_add]

private lemma sum_iSup_coe_eq_iSup_sum {ι : Type*} (D : ι → Type*) [∀ i, Nonempty (D i)]
    (s : Finset ι) (φ : ∀ i, D i → ℝ) :
    (∑ i ∈ s, ⨆ u : D i, (φ i u : EReal)) = ⨆ u : ∀ i, D i, ((∑ i ∈ s, φ i (u i) : ℝ) : EReal) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, ih, iSup_coe_add_iSup_coe]
    refine le_antisymm (iSup₂_le fun v u ↦ ?_) (iSup_le fun u ↦ ?_)
    · have heq : ∑ i ∈ Finset.cons a t ha, φ i (Function.update u a v i) =
          φ a v + ∑ i ∈ t, φ i (u i) := by
        rw [Finset.sum_cons, Function.update_self]
        exact congrArg (φ a v + ·) (Finset.sum_congr rfl fun i hi ↦
          congrArg (φ i) (Function.update_of_ne (ne_of_mem_of_not_mem hi ha) v u))
      exact heq ▸ le_iSup (fun w : ∀ i, D i ↦
        ((∑ i ∈ Finset.cons a t ha, φ i (w i) : ℝ) : EReal)) (Function.update u a v)
    · rw [Finset.sum_cons]; exact le_iSup₂ (f := fun (v : D a) (w : ∀ i, D i) ↦
        ((φ a v + ∑ i ∈ t, φ i (w i) : ℝ) : EReal)) (u a) u

private lemma fenchelConjugate_eq_iSup_ne_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hbot : ∀ z, f z ≠ ⊥) (y : H) :
    fenchelConjugate (innerₗ H) f y =
      ⨆ u : {z : H // f z ≠ ⊤}, ((⟪u.val, y⟫_ℝ - (f u.val).toReal : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]; refine le_antisymm (iSup_le fun z ↦ ?_) (iSup_le fun u ↦ ?_)
  · rcases eq_or_ne (f z) ⊤ with hzt | hzt; · rw [hzt, EReal.sub_top]; exact bot_le
    refine le_trans ?_ (le_iSup (fun u : {z : H // f z ≠ ⊤} ↦
      ((⟪u.val, y⟫_ℝ - (f u.val).toReal : ℝ) : EReal)) ⟨z, hzt⟩)
    rw [innerₗ_apply_apply, EReal.coe_sub, EReal.coe_toReal hzt (hbot z)]
  · refine le_trans ?_ (le_iSup (fun z : H ↦ ((innerₗ H z y : ℝ) : EReal) - f z) u.val)
    rw [innerₗ_apply_apply, EReal.coe_sub, EReal.coe_toReal u.property (hbot u.val)]

private lemma tendsto_inv_add_two : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  (tendsto_inv_atTop_zero.comp <| (tendsto_natCast_atTop_atTop.comp
    (tendsto_add_atTop_nat 1)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr fun k ↦ by
      dsimp only [Function.comp_apply]; push_cast; ring

private lemma lsc_add_of_ne_bot {E : Type*} [TopologicalSpace E] {f g : E → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hfb : ∀ x, f x ≠ ⊥) (hgb : ∀ x, g x ≠ ⊥) : LowerSemicontinuous (fun x ↦ f x + g x) :=
  hf.add' hg fun x ↦ EReal.continuousAt_add (.inr (hgb x)) (.inl (hfb x))

private lemma le_coe_of_lsc_tendsto {E : Type*} [TopologicalSpace E] {f : E → EReal}
    (hlsc : LowerSemicontinuous f) {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x))
    {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) (hle : ∀ n, f (u n) ≤ (a n : EReal)) :
    f x ≤ (L : EReal) := by
  by_contra! hgt
  obtain ⟨r, hLr, hrf⟩ : ∃ r : ℝ, L < r ∧ (r : EReal) < f x := by
    induction hfx : f x with
    | bot => rw [hfx] at hgt; exact absurd hgt not_lt_bot
    | top => exact ⟨L + 1, lt_add_one L, EReal.coe_lt_top _⟩
    | coe s => rw [hfx, EReal.coe_lt_coe_iff] at hgt
               exact ⟨(L + s) / 2, by linarith, by rw [EReal.coe_lt_coe_iff]; linarith⟩
  obtain ⟨n, hn₁, hn₂⟩ :=
    ((hu.eventually (hlsc x r hrf)).and ((tendsto_order.mp ha).2 r hLr)).exists
  exact not_le_of_gt hn₁ ((hle n).trans (EReal.coe_le_coe_iff.mpr hn₂.le))

/-! ### 1. Domain-Guarded Extended-Real Subtraction & Multi-Term Switching Duality -/

section DomSubAndSwitching

/-- Domain-guarded extended-real subtraction $u \mathbin{\dot{-}} v$, equal to $+\infty$ when
$u = +\infty$ and to $u - v$ when $u < +\infty$. -/
noncomputable def erealDomSub (u v : EReal) : EReal := by
  classical exact if u = ⊤ then ⊤ else u - v

/-- Definitional unfolding of `erealDomSub`. -/
theorem erealDomSub_def (u v : EReal) :
    erealDomSub u v = (by classical exact if u = ⊤ then ⊤ else u - v) := rfl

@[simp, grind =] theorem erealDomSub_top_left (v : EReal) : erealDomSub ⊤ v = ⊤ := by
  rw [erealDomSub_def]; simp

/-- When $u \neq +\infty$, domain-guarded subtraction reduces to standard `EReal` subtraction. -/
theorem erealDomSub_of_ne_top {u : EReal} (hu : u ≠ ⊤) (v : EReal) :
    erealDomSub u v = u - v := by rw [erealDomSub_def]; simp [hu]

@[simp] theorem erealDomSub_coe_left (r : ℝ) (v : EReal) :
    erealDomSub (r : EReal) v = (r : EReal) - v := erealDomSub_of_ne_top (EReal.coe_ne_top r) v

/-- Domain-guarded subtraction of two coerced real numbers agrees with real subtraction. -/
theorem erealDomSub_coe_coe (r s : ℝ) :
    erealDomSub (r : EReal) (s : EReal) = ((r - s : ℝ) : EReal) := by simp

@[simp] theorem erealDomSub_zero_right (u : EReal) : erealDomSub u 0 = u := by
  rcases eq_or_ne u ⊤ with rfl | hu; · simp
  rw [erealDomSub_of_ne_top hu, sub_zero]

/-- **Multi-term Toland–Singer / Bauschke–Combettes switching duality**: for $g \in \Gamma_0(H)$
and a finite family $f_i \in \Gamma_0(H)$ on a complete real Hilbert space, the Fenchel conjugate
of $y \mapsto g^\star(y) \mathbin{\dot{-}} \sum_i f_i^\star(y)$ at $x_0$ equals
$\sup_{x_i \in \mathrm{dom}\,f_i} \bigl(g(x_0 + \sum_i x_i) - \sum_i f_i(x_i)\bigr)$. -/
theorem fenchelConjugate_erealDomSub_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*} [Fintype ι]
    {g : H → EReal} (hg : InGamma0 g) {f : ι → H → EReal} (hf : ∀ i, InGamma0 (f i)) (x₀ : H) :
    TauCeti.fenchelConjugate (innerₗ H)
      (fun y ↦ erealDomSub (TauCeti.fenchelConjugate (innerₗ H) g y)
        (∑ i, TauCeti.fenchelConjugate (innerₗ H) (f i) y)) x₀ =
      ⨆ (x : ι → H) (_ : ∀ i, f i (x i) ≠ ⊤), (g (x₀ + ∑ i, x i) - ∑ i, f i (x i)) := by
  let D : ι → Type _ := fun i ↦ {z : H // f i z ≠ ⊤}
  have : ∀ i, Nonempty (D i) := fun i ↦ let ⟨z, hz⟩ := (hf i).exists_ne_top; ⟨⟨z, hz⟩⟩
  have hpoint (y : H) :
      ((innerₗ H y x₀ : ℝ) : EReal) - erealDomSub (TauCeti.fenchelConjugate (innerₗ H) g y)
          (∑ i, TauCeti.fenchelConjugate (innerₗ H) (f i) y) =
        ⨆ u : ∀ i, D i, ((((innerₗ H y (x₀ + ∑ i, (u i : H)) : ℝ) : EReal) -
          TauCeti.fenchelConjugate (innerₗ H) g y) - ((∑ i, (f i (u i)).toReal : ℝ) : EReal)) := by
    set gy : EReal := TauCeti.fenchelConjugate (innerₗ H) g y
    rcases eq_or_ne gy ⊤ with hgyt | hgyt; · simp [hgyt]
    set ry : ℝ := gy.toReal
    rw [(EReal.coe_toReal hgyt (hg.fenchelConjugate.ne_bot y)).symm, erealDomSub_coe_left]
    have hsub_eq (S : EReal) : ((innerₗ H y x₀ : ℝ) : EReal) - ((ry : EReal) - S) =
        ((⟪y, x₀⟫_ℝ - ry : ℝ) : EReal) + S := by
      rw [sub_eq_add_neg, EReal.neg_coe_sub, innerₗ_apply_apply, EReal.coe_sub]
      induction S with
      | bot => simp [sub_eq_add_neg] | top => simp [sub_eq_add_neg]
      | coe _ => simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
    rw [hsub_eq, show (∑ i, TauCeti.fenchelConjugate (innerₗ H) (f i) y) =
        ∑ i ∈ Finset.univ, ⨆ u : D i, ((⟪(u : H), y⟫_ℝ - (f i u).toReal : ℝ) : EReal) from
      Finset.sum_congr rfl fun i _ ↦ fenchelConjugate_eq_iSup_ne_top (hf i).ne_bot y,
      sum_iSup_coe_eq_iSup_sum, AddQuantale.add_iSup_distrib]
    refine iSup_congr fun u ↦ ?_
    rw [show innerₗ H y (x₀ + ∑ i, (u i : H)) = ⟪y, x₀⟫_ℝ + ∑ i, ⟪(u i : H), y⟫_ℝ by
      rw [innerₗ_apply_apply, inner_add_right, inner_sum]
      exact congrArg (⟪y, x₀⟫_ℝ + ·) (Finset.sum_congr rfl fun i _ ↦ real_inner_comm (u i : H) y)]
    simp only [← EReal.coe_add, ← EReal.coe_sub, Finset.sum_sub_distrib, EReal.coe_eq_coe_iff]; ring
  rw [TauCeti.fenchelConjugate_apply]; conv_lhs => enter [1, y]; rw [hpoint y]
  rw [iSup_comm]
  have hstep2 (u : ∀ i, D i) :
      (⨆ y : H, ((((innerₗ H y (x₀ + ∑ i, (u i : H)) : ℝ) : EReal) -
          TauCeti.fenchelConjugate (innerₗ H) g y) - ((∑ i, (f i (u i)).toReal : ℝ) : EReal))) =
        g (x₀ + ∑ i, (u i : H)) - ∑ i, f i (u i) := by
    have hsub_sup : (⨆ y : H, ((((innerₗ H y (x₀ + ∑ i, (u i : H)) : ℝ) : EReal) -
          TauCeti.fenchelConjugate (innerₗ H) g y) - ((∑ i, (f i (u i)).toReal : ℝ) : EReal))) =
        TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g)
          (x₀ + ∑ i, (u i : H)) - ((∑ i, (f i (u i)).toReal : ℝ) : EReal) := by
      rw [TauCeti.fenchelConjugate_apply, sub_eq_add_neg, AddQuantale.iSup_add_distrib]
      exact iSup_congr fun _ ↦ sub_eq_add_neg _ _
    rw [hsub_sup, congrFun hg.biconjugate_eq (x₀ + ∑ i, (u i : H)), sum_ereal_eq_coe Finset.univ
      (fun i ↦ f i (u i)) (fun i _ ↦ (hf i).ne_bot _) (fun i _ ↦ (u i).property)]
  conv_lhs => enter [1, u]; rw [hstep2 u]
  exact le_antisymm
    (iSup_le fun u ↦ le_iSup₂ (f := fun (x : ι → H) (_ : ∀ i, f i (x i) ≠ ⊤) ↦
      g (x₀ + ∑ i, x i) - ∑ i, f i (x i)) (fun i ↦ (u i : H)) (fun i ↦ (u i).property))
    (iSup₂_le fun x hx ↦ le_iSup (fun u : ∀ i, D i ↦ g (x₀ + ∑ i, (u i : H)) - ∑ i, f i (u i))
      (fun i ↦ ⟨x i, hx i⟩))

/-- Binary Toland–Singer / Bauschke–Combettes switching duality for $g, f \in \Gamma_0(H)$. -/
theorem fenchelConjugate_erealDomSub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g f : H → EReal}
    (hg : InGamma0 g) (hf : InGamma0 f) (x₀ : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ erealDomSub
      (TauCeti.fenchelConjugate (innerₗ H) g y) (TauCeti.fenchelConjugate (innerₗ H) f y)) x₀ =
      ⨆ (x : H) (_ : f x ≠ ⊤), (g (x₀ + x) - f x) := by
  have h := fenchelConjugate_erealDomSub_sum (ι := Unit) hg (fun _ ↦ hf) x₀
  simp only [Fintype.sum_unique] at h; rw [h]
  exact le_antisymm
    (iSup₂_le fun x hx ↦ le_iSup₂ (f := fun (z : H) (_ : f z ≠ ⊤) ↦ g (x₀ + z) - f z)
      (x ()) (hx ()))
    (iSup₂_le fun z hz ↦ le_iSup₂ (f := fun (x : Unit → H) (_ : ∀ i, f (x i) ≠ ⊤) ↦
      g (x₀ + x ()) - f (x ())) (fun _ ↦ z) (fun _ ↦ hz))

/-- When each $f_i$ never takes $-\infty$, the domain-restricted supremum
$\sup_{x_i \in \mathrm{dom}\,f_i} (g(x_0 + \sum_i x_i) - \sum_i f_i(x_i))$ coincides with the
unrestricted supremum over all $x : \iota \to E$. -/
theorem iSup_forall_ne_top_sub_sum_eq_iSup {E ι : Type*} [Fintype ι] [AddCommMonoid E]
    (g : E → EReal) {f : ι → E → EReal} (hf_bot : ∀ i z, f i z ≠ ⊥) (x₀ : E) :
    (⨆ (x : ι → E) (_ : ∀ i, f i (x i) ≠ ⊤), (g (x₀ + ∑ i, x i) - ∑ i, f i (x i))) =
      ⨆ x : ι → E, (g (x₀ + ∑ i, x i) - ∑ i, f i (x i)) := by
  refine le_antisymm (iSup₂_le fun x _ ↦ le_iSup (fun y : ι → E ↦
    g (x₀ + ∑ i, y i) - ∑ i, f i (y i)) x) (iSup_le fun x ↦ ?_)
  by_cases hx : ∀ i, f i (x i) ≠ ⊤
  · exact le_iSup₂ (f := fun (y : ι → E) (_ : ∀ i, f i (y i) ≠ ⊤) ↦
      g (x₀ + ∑ i, y i) - ∑ i, f i (y i)) x hx
  · push Not at hx; obtain ⟨i₀, hi₀⟩ := hx; classical
    rw [show (∑ i, f i (x i)) = ⊤ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
      exact EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ _ fun i _ ↦ hf_bot i (x i)), EReal.sub_top]
    exact bot_le

/-- When $g$ never takes $+\infty$ and each $f_i$ never takes $-\infty$, the domain-restricted
supremum $\sup_{x_i \in \mathrm{dom}\,f_i} (g(x_0 + \sum_i x_i) - \sum_i f_i(x_i))$ coincides with
the unrestricted domain-guarded supremum $\sup_x \bigl(g(x_0 + \sum_i x_i) \mathbin{\dot{-}}
\sum_i f_i(x_i)\bigr)$. -/
theorem iSup_forall_ne_top_sub_sum_eq_iSup_erealDomSub {E ι : Type*} [Fintype ι] [AddCommMonoid E]
    {g : E → EReal} (hg_top : ∀ z, g z ≠ ⊤) {f : ι → E → EReal} (hf_bot : ∀ i z, f i z ≠ ⊥)
    (x₀ : E) : (⨆ (x : ι → E) (_ : ∀ i, f i (x i) ≠ ⊤), (g (x₀ + ∑ i, x i) - ∑ i, f i (x i))) =
      ⨆ x : ι → E, erealDomSub (g (x₀ + ∑ i, x i)) (∑ i, f i (x i)) := by
  rw [iSup_forall_ne_top_sub_sum_eq_iSup g hf_bot x₀]
  exact iSup_congr fun x ↦ (erealDomSub_of_ne_top (hg_top _) _).symm

end DomSubAndSwitching

/-! ### 2. Quadratic Perturbation Subdifferential & Rockafellar Essential Smoothness -/

private lemma add_coe_mul_halfNormSq_eq_top_iff {E : Type*} [Norm E] {f : E → EReal}
    (hf_bot : ∀ z, f z ≠ ⊥) (c : ℝ) (z : E) : f z + (c : EReal) * halfNormSq z = ⊤ ↔ f z = ⊤ := by
  rw [show (c : EReal) * halfNormSq z = ((c * ((2 : ℝ)⁻¹ * ‖z‖ ^ 2) : ℝ) : EReal) by
    rw [halfNormSq_apply, ← EReal.coe_mul]]
  induction hfz : f z with
  | bot => exact absurd hfz (hf_bot z) | top => rw [EReal.top_add_coe]
  | coe _ => rw [← EReal.coe_add]
             exact ⟨fun h ↦ (EReal.coe_ne_top _ h).elim, fun h ↦ (EReal.coe_ne_top _ h).elim⟩

section QuadraticPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact subdifferential shift rule for nonnegative quadratic perturbations $f + c q$ ($c \ge 0$)
of any convex extended-real function $f > -\infty$:
$y \in \partial(f + c q)(x) \iff y - c x \in \partial f(x)$. -/
theorem mem_subdifferential_add_coe_mul_halfNormSq_iff {f : H → EReal}
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)})
    {c : ℝ} (hc : 0 ≤ c) {x y : H} :
    y ∈ subdifferential (innerₗ H) (fun z ↦ f z + (c : EReal) * halfNormSq z) x ↔
      y - c • x ∈ subdifferential (innerₗ H) f x := by
  let qc : H → ℝ := fun z ↦ c * ((2 : ℝ)⁻¹ * ‖z‖ ^ 2)
  have hqc_eq (z : H) : (c : EReal) * halfNormSq z = (qc z : EReal) := by
    rw [halfNormSq_apply, ← EReal.coe_mul]
  have hbot' (z : H) : f z + (c : EReal) * halfNormSq z ≠ ⊥ := by
    rw [hqc_eq]; exact EReal.add_ne_bot_iff.mpr ⟨hf_bot z, EReal.coe_ne_bot _⟩
  have htr (z : H) (hz : f z ≠ ⊤) :
      (f z + (c : EReal) * halfNormSq z).toReal = (f z).toReal + qc z := by
    conv_lhs => rw [hqc_eq, ← EReal.coe_toReal hz (hf_bot z), ← EReal.coe_add]
    exact EReal.toReal_coe _
  have hqc_diff (z : H) : qc z - qc x = ⟪z - x, c • x⟫_ℝ + c * ((2 : ℝ)⁻¹ * ‖z - x‖ ^ 2) := by
    dsimp only [qc]
    have hnorm : ‖z‖ ^ 2 - ‖x‖ ^ 2 = 2 * ⟪z - x, x⟫_ℝ + ‖z - x‖ ^ 2 := by
      conv_lhs => rw [show z = x + (z - x) by abel]
      rw [norm_add_sq_real x (z - x), real_inner_comm x (z - x)]; ring
    rw [real_inner_smul_right]; linear_combination c * (2 : ℝ)⁻¹ * hnorm
  constructor
  · intro hy
    have hx_top : f x ≠ ⊤ := fun hxt ↦ TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hy
      ((add_coe_mul_halfNormSq_eq_top_iff hf_bot c x).mpr hxt)
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hf_bot hx_top).mpr
      fun z hz ↦ ?_
    rw [innerₗ_apply_apply]; by_contra! hgt
    set δ : ℝ := (f x).toReal + ⟪z - x, y - c • x⟫_ℝ - (f z).toReal
    have hδ : 0 < δ := sub_pos.mpr hgt
    set K : ℝ := c * ((2 : ℝ)⁻¹ * ‖z - x‖ ^ 2); have hK : 0 ≤ K := by positivity
    set t : ℝ := min 1 (δ / (2 * (K + 1)))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _; set x' : H := (1 - t) • x + t • z
    have hcomb := TauCeti.le_coe_of_convex_epigraph hf_conv hx_top hz
      (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hx'_top : f x' ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
    have hx'_tr : (f x').toReal ≤ (1 - t) * (f x).toReal + t * (f z).toReal := by
      rw [← EReal.coe_toReal hx'_top (hf_bot x'), EReal.coe_le_coe_iff] at hcomb; exact hcomb
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hy
      (mt (add_coe_mul_halfNormSq_eq_top_iff hf_bot c x').mp hx'_top)
    have hdx : x' - x = t • (z - x) := by dsimp only [x']; module
    have hq' : qc x' - qc x = t * ⟪z - x, c • x⟫_ℝ + t ^ 2 * K := by
      rw [hqc_diff x', hdx, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
      dsimp only [K]; ring
    rw [htr x hx_top, htr x' hx'_top, innerₗ_apply_apply, hdx, real_inner_smul_left] at hsub
    have hle1 : δ ≤ t * K := le_of_mul_le_mul_left
      (by have := inner_sub_right (𝕜 := ℝ) (z - x) y (c • x); dsimp only [δ]; nlinarith) ht0
    have hle2 := (le_div_iff₀ (by positivity : 0 < 2 * (K + 1))).mp
      (min_le_right 1 (δ / (2 * (K + 1))))
    nlinarith
  · intro hy
    have hx_top : f x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hy
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hbot'
      (mt (add_coe_mul_halfNormSq_eq_top_iff hf_bot c x).mp hx_top)).mpr fun z hz' ↦ ?_
    have hz : f z ≠ ⊤ := mt (add_coe_mul_halfNormSq_eq_top_iff hf_bot c z).mpr hz'
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hy hz
    rw [htr x hx_top, htr z hz, innerₗ_apply_apply]
    rw [innerₗ_apply_apply, inner_sub_right] at hsub
    linarith [hqc_diff z, show 0 ≤ c * ((2 : ℝ)⁻¹ * ‖z - x‖ ^ 2) by positivity]

/-- Subdifferential shift rule for adding `halfNormSq` to a convex function $f > -\infty$:
$y \in \partial(f + q)(x) \iff y - x \in \partial f(x)$. -/
theorem mem_subdifferential_add_halfNormSq_iff {f : H → EReal}
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}) {x y : H} :
    y ∈ subdifferential (innerₗ H) (fun z ↦ f z + halfNormSq z) x ↔
      y - x ∈ subdifferential (innerₗ H) f x := by
  simpa using mem_subdifferential_add_coe_mul_halfNormSq_iff hf_bot hf_conv zero_le_one (x := x)

/-- Adding a nonnegative multiple of `halfNormSq` preserves `IsEssentiallySmooth` for any convex
function never taking $-\infty$. -/
theorem isEssentiallySmooth_add_coe_mul_halfNormSq_iff {f : H → EReal}
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)})
    {c : ℝ} (hc : 0 ≤ c) :
    IsEssentiallySmooth (fun z ↦ f z + (c : EReal) * halfNormSq z) ↔ IsEssentiallySmooth f := by
  have hdom : {z : H | f z + (c : EReal) * halfNormSq z ≠ ⊤} = {z : H | f z ≠ ⊤} := by
    ext z; exact not_iff_not.mpr (add_coe_mul_halfNormSq_eq_top_iff hf_bot c z)
  rw [isEssentiallySmooth_iff, isEssentiallySmooth_iff, hdom]
  refine and_congr_right fun _ ↦ ⟨fun hsv x y₁ h₁ y₂ h₂ ↦ ?_, fun hsv x y₁ h₁ y₂ h₂ ↦ ?_⟩
  · have hmem {y : H} (hy : y ∈ subdifferential (innerₗ H) f x) :
        y + c • x ∈ subdifferential (innerₗ H) (fun z ↦ f z + (c : EReal) * halfNormSq z) x := by
      rwa [mem_subdifferential_add_coe_mul_halfNormSq_iff hf_bot hf_conv hc, add_sub_cancel_right]
    exact add_right_cancel (hsv x (hmem h₁) (hmem h₂))
  · rw [mem_subdifferential_add_coe_mul_halfNormSq_iff hf_bot hf_conv hc] at h₁ h₂
    exact sub_left_inj.mp (hsv x h₁ h₂)

/-- Adding `halfNormSq` preserves `IsEssentiallySmooth` for any convex function never taking
$-\infty$. -/
theorem isEssentiallySmooth_add_halfNormSq_iff {f : H → EReal}
    (hf_bot : ∀ z, f z ≠ ⊥) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    IsEssentiallySmooth (fun z ↦ f z + halfNormSq z) ↔ IsEssentiallySmooth f := by
  simpa using isEssentiallySmooth_add_coe_mul_halfNormSq_iff hf_bot hf_conv zero_le_one

end QuadraticPerturbation

section RockafellarSmoothness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Classical boundary-steep essential smoothness on a complete real Hilbert space:
$C = \mathrm{int}(\mathrm{dom}\,f)$ is nonempty, $z \mapsto (f(z))_{\mathbb{R}}$ is Fréchet
differentiable throughout $C$, and $\|\nabla f(u_k)\| \to +\infty$ along every sequence $u_k \in C$
converging to a boundary point $x \in \mathrm{bdry}(C)$. -/
def IsRockafellarEssentiallySmooth (f : H → EReal) : Prop :=
  (interior {x : H | f x ≠ ⊤}).Nonempty ∧
    (∀ x ∈ interior {x : H | f x ≠ ⊤}, DifferentiableAt ℝ (fun z ↦ (f z).toReal) x) ∧
    (∀ x ∈ frontier (interior {x : H | f x ≠ ⊤}), ∀ u : ℕ → H,
      (∀ k, u k ∈ interior {x : H | f x ≠ ⊤}) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun k ↦ ‖gradient (fun z ↦ (f z).toReal) (u k)‖) atTop atTop)

theorem isRockafellarEssentiallySmooth_def (f : H → EReal) :
    IsRockafellarEssentiallySmooth f = ((interior {x : H | f x ≠ ⊤}).Nonempty ∧
      (∀ x ∈ interior {x : H | f x ≠ ⊤}, DifferentiableAt ℝ (fun z ↦ (f z).toReal) x) ∧
      (∀ x ∈ frontier (interior {x : H | f x ≠ ⊤}), ∀ u : ℕ → H,
        (∀ k, u k ∈ interior {x : H | f x ≠ ⊤}) → Tendsto u atTop (𝓝 x) →
        Tendsto (fun k ↦ ‖gradient (fun z ↦ (f z).toReal) (u k)‖) atTop atTop)) := rfl

@[grind =] theorem isRockafellarEssentiallySmooth_iff {f : H → EReal} :
    IsRockafellarEssentiallySmooth f ↔ (interior {x : H | f x ≠ ⊤}).Nonempty ∧
      (∀ x ∈ interior {x : H | f x ≠ ⊤}, DifferentiableAt ℝ (fun z ↦ (f z).toReal) x) ∧
      (∀ x ∈ frontier (interior {x : H | f x ≠ ⊤}), ∀ u : ℕ → H,
        (∀ k, u k ∈ interior {x : H | f x ≠ ⊤}) → Tendsto u atTop (𝓝 x) →
        Tendsto (fun k ↦ ‖gradient (fun z ↦ (f z).toReal) (u k)‖) atTop atTop) := Iff.rfl

theorem IsRockafellarEssentiallySmooth.nonempty_interior_effDom {f : H → EReal}
    (h : IsRockafellarEssentiallySmooth f) : (interior {x : H | f x ≠ ⊤}).Nonempty := h.1

theorem IsRockafellarEssentiallySmooth.differentiableAt_toReal {f : H → EReal}
    (h : IsRockafellarEssentiallySmooth f) {x : H} (hx : x ∈ interior {z : H | f z ≠ ⊤}) :
    DifferentiableAt ℝ (fun z ↦ (f z).toReal) x := h.2.1 x hx

theorem IsRockafellarEssentiallySmooth.tendsto_norm_gradient_atTop {f : H → EReal}
    (h : IsRockafellarEssentiallySmooth f) {x : H}
    (hx : x ∈ frontier (interior {z : H | f z ≠ ⊤})) {u : ℕ → H}
    (hu : ∀ k, u k ∈ interior {z : H | f z ≠ ⊤}) (hlim : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k ↦ ‖gradient (fun z ↦ (f z).toReal) (u k)‖) atTop atTop := h.2.2 x hx u hu hlim

/-- On $\mathrm{int}(\mathrm{dom}\,f)$, the subdifferential of a classical essentially smooth
$\Gamma_0(H)$ functional reduces to the singleton gradient $\{\nabla f(x)\}$. -/
theorem IsRockafellarEssentiallySmooth.subdifferential_eq_singleton_of_mem_interior
    {f : H → EReal} (hr : IsRockafellarEssentiallySmooth f) (hf : InGamma0 f) {x : H}
    (hx : x ∈ interior {z : H | f z ≠ ⊤}) :
    subdifferential (innerₗ H) f x = {gradient (fun z ↦ (f z).toReal) x} := by
  have hd := hr.differentiableAt_toReal hx
  have hdom := Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) fun _ hz ↦ interior_subset hz
  ext y; rw [mem_singleton_iff]
  exact ⟨fun hy ↦ (TauCeti.gradient_toReal_eq_of_mem_subdifferential hy hdom hd).symm,
    fun hy ↦ hy ▸ TauCeti.gradient_toReal_mem_subdifferential hf.convex_epigraph hf.ne_bot
      (interior_subset hx) hd⟩

/-- Outside $\mathrm{int}(\mathrm{dom}\,f)$, a classical essentially smooth $\Gamma_0(H)$
functional has empty subdifferential. -/
theorem IsRockafellarEssentiallySmooth.subdifferential_eq_empty_of_notMem_interior
    {f : H → EReal} (hr : IsRockafellarEssentiallySmooth f) (hf : InGamma0 f) {x : H}
    (hx : x ∉ interior {z : H | f z ≠ ⊤}) : subdifferential (innerₗ H) f x = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw ↦ ?_
  have hx_D : f x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hw
  obtain ⟨x₀, hx₀⟩ := hr.nonempty_interior_effDom
  obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp <|
    Filter.inter_mem (isOpen_interior.mem_nhds hx₀)
      ((hr.differentiableAt_toReal hx₀).continuousAt.eventually_lt_const (lt_add_one _))
  set M : ℝ := (f x₀).toReal + 1; let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  let u : ℕ → H := fun k ↦ x + t k • (x₀ - x)
  have ht_pos (k : ℕ) : 0 < t k := inv_pos.mpr (by positivity)
  have ht_le_one (k : ℕ) : t k ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hu_C (k : ℕ) : u k ∈ interior {z : H | f z ≠ ⊤} :=
    (TauCeti.convex_setOf_ne_top hf.convex_epigraph).add_smul_sub_mem_interior hx_D hx₀
      ⟨ht_pos k, ht_le_one k⟩
  have hu_lim : Tendsto u atTop (𝓝 x) := by
    simpa [u] using (tendsto_const_nhds (x := x)).add (tendsto_inv_add_two.smul_const (x₀ - x))
  have hx_fr : x ∈ frontier (interior {z : H | f z ≠ ⊤}) :=
    ⟨mem_closure_of_tendsto hu_lim (Eventually.of_forall hu_C),
      by simpa [interior_interior] using hx⟩
  let g : ℕ → H := fun k ↦ gradient (fun z ↦ (f z).toReal) (u k)
  set B : ℝ := max 0 (2 * (M - (f x).toReal - ⟪x₀ - x, w⟫_ℝ) / r)
  have hg_bdd (k : ℕ) : ‖g k‖ ≤ B := by
    rcases eq_or_ne (g k) 0 with hgk0 | hgk0; · rw [hgk0, norm_zero]; exact le_max_left 0 _
    have hgn : 0 < ‖g k‖ := norm_pos_iff.mpr hgk0
    have hgk_sub : g k ∈ subdifferential (innerₗ H) f (u k) :=
      TauCeti.gradient_toReal_mem_subdifferential hf.convex_epigraph hf.ne_bot
        (interior_subset (hu_C k)) (hr.differentiableAt_toReal (hu_C k))
    have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) hw hgk_sub
    simp only [innerₗ_apply_apply, u, add_sub_cancel_left, real_inner_smul_left] at hmono
    have hmono' : ⟪x₀ - x, w⟫_ℝ ≤ ⟪x₀ - x, g k⟫_ℝ := le_of_mul_le_mul_left hmono (ht_pos k)
    have hw_uk := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hw
      (interior_subset (hu_C k))
    simp only [innerₗ_apply_apply, u, add_sub_cancel_left, real_inner_smul_left] at hw_uk
    let z : H := x₀ + (r / 2 / ‖g k‖) • g k
    have hz_dist : dist z x₀ < r := by
      rw [dist_eq_norm, show z - x₀ = (r / 2 / ‖g k‖) • g k by simp [z], norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ r / 2 / ‖g k‖), div_mul_cancel₀ _ hgn.ne']
      linarith
    have hsub_z := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hgk_sub
      (interior_subset (hball hz_dist).1)
    have hzu : ⟪z - u k, g k⟫_ℝ = (1 - t k) * ⟪x₀ - x, g k⟫_ℝ + (r / 2) * ‖g k‖ := by
      rw [show z - u k = (1 - t k) • (x₀ - x) + (r / 2 / ‖g k‖) • g k by dsimp only [z, u]; module,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_eq_mul_div,
        show r / 2 * ‖g k‖ ^ 2 / ‖g k‖ = (r / 2) * ‖g k‖ by field_simp [hgn.ne']]
    rw [innerₗ_apply_apply, hzu] at hsub_z
    have hz_le : (f z).toReal ≤ M := (hball hz_dist).2.le
    refine le_trans ?_ (le_max_right 0 _); rw [le_div_iff₀ hr_pos]
    nlinarith [mul_le_mul_of_nonneg_left hmono' (sub_nonneg.mpr (ht_le_one k)),
      show t k * ⟪x₀ - x, w⟫_ℝ + (1 - t k) * ⟪x₀ - x, w⟫_ℝ = ⟪x₀ - x, w⟫_ℝ by ring]
  obtain ⟨k, hk⟩ :=
    ((hr.tendsto_norm_gradient_atTop hx_fr hu_C hu_lim).eventually_gt_atTop B).exists
  exact not_le_of_gt hk (hg_bdd k)

/-- On any complete real Hilbert space, classical Rockafellar essential smoothness implies
`IsEssentiallySmooth` for every $f \in \Gamma_0(H)$. -/
theorem IsRockafellarEssentiallySmooth.isEssentiallySmooth {f : H → EReal}
    (hr : IsRockafellarEssentiallySmooth f) (hf : InGamma0 f) : IsEssentiallySmooth f := by
  refine ⟨hr.nonempty_interior_effDom, fun x ↦ ?_⟩
  by_cases hx : x ∈ interior {z : H | f z ≠ ⊤}
  · rw [hr.subdifferential_eq_singleton_of_mem_interior hf hx]; exact subsingleton_singleton
  · rw [hr.subdifferential_eq_empty_of_notMem_interior hf hx]; exact subsingleton_empty

end RockafellarSmoothness

section FiniteDimensionalSmoothness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- In finite dimensions, if $f \in \Gamma_0(H)$ is essentially smooth, then $\partial f(x) =
\varnothing$ at every point outside $\mathrm{int}(\mathrm{dom}\,f)$. -/
theorem IsEssentiallySmooth.subdifferential_eq_empty_of_notMem_interior {f : H → EReal}
    (hs : IsEssentiallySmooth f) (hf : InGamma0 f) {x : H}
    (hx : x ∉ interior {z : H | f z ≠ ⊤}) : subdifferential (innerₗ H) f x = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw ↦ ?_
  let D : Set H := {z : H | f z ≠ ⊤}
  have hx_D : x ∈ D := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hw
  have hD_conv : Convex ℝ D := TauCeti.convex_setOf_ne_top hf.convex_epigraph
  obtain ⟨x₀, hx₀⟩ := hs.nonempty_interior_effDom
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hD_conv.interior isOpen_interior hx
  have hφ_ne : φ ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by simpa [h0] using hφ x₀ hx₀)
  have hφ_le (z : H) (hz : z ∈ D) : φ x ≤ φ z := by
    have hlim : Tendsto (fun n : ℕ ↦ z + ((n : ℝ) + 2)⁻¹ • (x₀ - z)) atTop (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z)).add (tendsto_inv_add_two.smul_const (x₀ - z))
    exact ge_of_tendsto (φ.continuous.continuousAt.tendsto.comp hlim) <|
      Eventually.of_forall fun n ↦ (hφ _ (hD_conv.add_smul_sub_mem_interior hz hx₀
        ⟨inv_pos.mpr (by positivity),
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩)).le
  let v : H := -(InnerProductSpace.toDual ℝ H).symm φ
  have hv_ne : v ≠ 0 := by
    simp only [v, neg_ne_zero]
    exact fun hv0 ↦ hφ_ne ((LinearIsometryEquiv.map_eq_zero_iff _).mp hv0)
  have hwv : w + v ∈ subdifferential (innerₗ H) f x :=
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hf.ne_bot hx_D).mpr
      fun z hz ↦ by
        have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hw hz
        simp only [innerₗ_apply_apply] at hsub ⊢
        have hvz : ⟪z - x, v⟫_ℝ ≤ 0 := by
          dsimp only [v]; rw [inner_neg_right, real_inner_comm]
          change -((InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm φ))
            (z - x)) ≤ 0
          rw [LinearIsometryEquiv.apply_symm_apply, map_sub]; linarith [hφ_le z hz]
        rw [inner_add_right]; linarith
  exact hv_ne (add_left_cancel ((hs.isAtMostSingleValued_subdifferential x hwv hw).trans
    (add_zero w).symm))

/-- In finite dimensions, if $f \in \Gamma_0(H)$ is essentially smooth, then at every
$x \in \mathrm{int}(\mathrm{dom}\,f)$ there is a unique subgradient $w \in \partial f(x)$ and
$z \mapsto (f(z))_{\mathbb{R}}$ has gradient $w$ at $x$. -/
theorem IsEssentiallySmooth.hasGradientAt_toReal_of_mem_interior {f : H → EReal}
    (hs : IsEssentiallySmooth f) (hf : InGamma0 f) {x : H}
    (hx : x ∈ interior {z : H | f z ≠ ⊤}) :
    ∃ w : H, subdifferential (innerₗ H) f x = {w} ∧
      HasGradientAt (fun z ↦ (f z).toReal) w x := by
  have hd : DifferentiableAt ℝ (fun z ↦ (f z).toReal) x :=
    (TauCeti.differentiableAt_toReal_iff_subsingleton_subdifferential hf.convex_epigraph
      hf.ne_bot hx).mpr (hs.isAtMostSingleValued_subdifferential x)
  have hmem : gradient (fun z ↦ (f z).toReal) x ∈ subdifferential (innerₗ H) f x :=
    TauCeti.gradient_toReal_mem_subdifferential hf.convex_epigraph hf.ne_bot
      (interior_subset hx) hd
  refine ⟨gradient (fun z ↦ (f z).toReal) x, ?_, hd.hasGradientAt⟩
  ext y; rw [mem_singleton_iff]
  exact ⟨fun hy ↦ hs.isAtMostSingleValued_subdifferential x hy hmem, fun hy ↦ hy ▸ hmem⟩

/-- In finite dimensions, if $f \in \Gamma_0(H)$ is essentially smooth, then
$z \mapsto (f(z))_{\mathbb{R}}$ is Fréchet differentiable on $\mathrm{int}(\mathrm{dom}\,f)$. -/
theorem IsEssentiallySmooth.differentiableAt_toReal_of_mem_interior {f : H → EReal}
    (hs : IsEssentiallySmooth f) (hf : InGamma0 f) {x : H}
    (hx : x ∈ interior {z : H | f z ≠ ⊤}) : DifferentiableAt ℝ (fun z ↦ (f z).toReal) x :=
  let ⟨_, _, hgrad⟩ := hs.hasGradientAt_toReal_of_mem_interior hf hx; hgrad.differentiableAt

/-- In finite dimensions, every essentially smooth $f \in \Gamma_0(H)$ satisfies classical
Rockafellar essential smoothness. -/
theorem IsEssentiallySmooth.isRockafellarEssentiallySmooth {f : H → EReal}
    (hs : IsEssentiallySmooth f) (hf : InGamma0 f) : IsRockafellarEssentiallySmooth f := by
  refine ⟨hs.nonempty_interior_effDom,
    fun x hx ↦ hs.differentiableAt_toReal_of_mem_interior hf hx, fun x hx u hu hlim ↦ ?_⟩
  by_contra hnot; rw [tendsto_atTop_atTop] at hnot; push Not at hnot; obtain ⟨B, hB⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop
    (P := fun k ↦ ‖gradient (fun z ↦ (f z).toReal) (u k)‖ < B) <| Filter.frequently_iff.mpr
      fun hU ↦ let ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hU; let ⟨k, hk, hlt⟩ := hB N
        ⟨k, hN k hk, hlt⟩
  let g : ℕ → H := fun j ↦ gradient (fun z ↦ (f z).toReal) (u (φ j))
  obtain ⟨w, _, ψ, hψ_mono, hw_lim⟩ := (isCompact_closedBall (0 : H) (max B 0)).tendsto_subseq
    (x := g) fun j ↦ mem_closedBall_zero_iff.mpr ((hφ_lt j).le.trans (le_max_left B 0))
  let v : ℕ → H := fun j ↦ u (φ (ψ j))
  have hv_lim : Tendsto v atTop (𝓝 x) := hlim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hg_sub (j : ℕ) : g (ψ j) ∈ subdifferential (innerₗ H) f (v j) :=
    TauCeti.gradient_toReal_mem_subdifferential hf.convex_epigraph hf.ne_bot
      (interior_subset (hu (φ (ψ j))))
      (hs.differentiableAt_toReal_of_mem_interior hf (hu (φ (ψ j))))
  have hle_at (z : H) (hz : f z ≠ ⊤) : f x ≤ (((f z).toReal - ⟪z - x, w⟫_ℝ : ℝ) : EReal) := by
    refine le_coe_of_lsc_tendsto hf.lowerSemicontinuous hv_lim
      (a := fun j ↦ (f z).toReal - ⟪z - v j, g (ψ j)⟫_ℝ)
      (tendsto_const_nhds.sub (((tendsto_const_nhds (x := z)).sub hv_lim).inner hw_lim)) fun j ↦ ?_
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hg_sub j) hz
    simp only [innerₗ_apply_apply] at hsub
    rw [← EReal.coe_toReal (show f (v j) ≠ ⊤ from interior_subset (hu (φ (ψ j)))) (hf.ne_bot _),
      EReal.coe_le_coe_iff]; linarith
  obtain ⟨x₀, hx₀⟩ := hs.nonempty_interior_effDom
  have hx_top : f x ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hle_at x₀ (interior_subset hx₀))
  have hw_mem : w ∈ subdifferential (innerₗ H) f x :=
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hf.ne_bot hx_top).mpr
      fun z hz ↦ by
        have h := hle_at z hz
        rw [← EReal.coe_toReal hx_top (hf.ne_bot x), EReal.coe_le_coe_iff] at h
        rw [innerₗ_apply_apply]; linarith
  have hx_not_int : x ∉ interior {z : H | f z ≠ ⊤} := by simpa only [interior_interior] using hx.2
  rw [hs.subdifferential_eq_empty_of_notMem_interior hf hx_not_int] at hw_mem; exact hw_mem

/-- **Equivalence of subdifferential and classical essential smoothness** in finite dimensions:
for $f \in \Gamma_0(H)$, `IsEssentiallySmooth f` holds iff `IsRockafellarEssentiallySmooth f`. -/
theorem InGamma0.isEssentiallySmooth_iff_isRockafellarEssentiallySmooth {f : H → EReal}
    (hf : InGamma0 f) : IsEssentiallySmooth f ↔ IsRockafellarEssentiallySmooth f :=
  ⟨fun hs ↦ hs.isRockafellarEssentiallySmooth hf, fun hr ↦ hr.isEssentiallySmooth hf⟩

end FiniteDimensionalSmoothness

/-! ### 3. Relative-Interior Subdifferentiability & Soloviov's Convexity Theorem -/

section SoloviovConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- In a finite-dimensional real inner product space, every point of the intrinsic (relative)
interior of the effective domain of a convex function $g > -\infty$ has a nonempty
subdifferential: $\mathrm{ri}(\mathrm{dom}\,g) \subseteq \mathrm{dom}(\partial g)$. -/
theorem intrinsicInterior_effDom_subset_effectiveDomain_subdifferential {g : H → EReal}
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) (hg_bot : ∀ x, g x ≠ ⊥) :
    intrinsicInterior ℝ {x : H | g x ≠ ⊤} ⊆ effectiveDomain (subdifferential (innerₗ H) g) :=
  fun x hx ↦ TauCeti.nonempty_subdifferential_of_mem_intrinsicInterior hg_conv (hg_bot x) hx

/-- `InGamma0` specialization of relative-interior subdifferentiability:
$\mathrm{ri}(\mathrm{dom}\,g) \subseteq \mathrm{dom}(\partial g)$. -/
theorem InGamma0.intrinsicInterior_effDom_subset_effectiveDomain_subdifferential {g : H → EReal}
    (hg : InGamma0 g) :
    intrinsicInterior ℝ {x : H | g x ≠ ⊤} ⊆ effectiveDomain (subdifferential (innerₗ H) g) :=
  VariationalAnalysis.intrinsicInterior_effDom_subset_effectiveDomain_subdifferential
    hg.convex_epigraph hg.ne_bot

/-- **Soloviov's biconjugation theorem**: on a finite-dimensional real inner product space, if
$f : H \to \overline{\mathbb{R}}$ is proper and lower semicontinuous and its Fenchel conjugate
$f^\star$ is essentially smooth, then $f^{\star\star} = f$. -/
theorem biconjugate_eq_of_isEssentiallySmooth_fenchelConjugate {f : H → EReal}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hsmooth : IsEssentiallySmooth (TauCeti.fenchelConjugate (innerₗ H) f)) :
    TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) = f := by
  set h : H → EReal := TauCeti.fenchelConjugate (innerₗ H) f
  set g : H → EReal := TauCeti.fenchelConjugate (innerₗ H) h
  obtain ⟨x₁, hx₁⟩ := hf_prop.exists_ne_top; obtain ⟨y₀, hy₀⟩ := hsmooth.nonempty_interior_effDom
  have hh : InGamma0 h :=
    ⟨⟨TauCeti.fenchelConjugate_ne_bot (innerₗ H) hx₁, y₀, interior_subset hy₀⟩,
      TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f,
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f⟩
  have hg : InGamma0 g := hh.fenchelConjugate
  have hg_le_f : g ≤ f := by
    simpa only [g, h, flip_innerₗ] using
      TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ H) f
  have hattain {y : H} (hy : y ∈ interior {z : H | h z ≠ ⊤}) :
      ∃ xhat : H, y ∈ subdifferential (innerₗ H) f xhat := by
    obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hy)
    obtain ⟨M, hM⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn
      ((TauCeti.convexOn_toReal hh.convex_epigraph hh.ne_bot).continuousOn_interior.mono hrD)
    let φ : H → EReal := fun x ↦ f x + ((-⟪x, y⟫_ℝ : ℝ) : EReal)
    have hφ_lsc : LowerSemicontinuous φ := lsc_add_of_ne_bot hf_lsc
      (continuous_coe_real_ereal.comp (continuous_id.inner continuous_const).neg
        ).lowerSemicontinuous hf_prop.ne_bot (fun _ ↦ EReal.coe_ne_bot _)
    set m₁ : ℝ := (f x₁).toReal - ⟪x₁, y⟫_ℝ
    have hφ_x₁ : φ x₁ = (m₁ : EReal) := by
      dsimp only [φ]; conv_lhs => rw [← EReal.coe_toReal hx₁ (hf_prop.ne_bot x₁), ← EReal.coe_add]
      rw [EReal.coe_eq_coe_iff]; dsimp only [m₁]; ring
    set R : ℝ := max (max ‖x₁‖ 1) ((m₁ + 1 + M) / r)
    have hx₁_ball : x₁ ∈ closedBall (0 : H) R :=
      mem_closedBall_zero_iff.mpr ((le_max_left _ 1).trans (le_max_left _ _))
    obtain ⟨xhat, _, hxhat_min⟩ := (hφ_lsc.lowerSemicontinuousOn _).exists_isMinOn
      ⟨x₁, hx₁_ball⟩ (isCompact_closedBall (0 : H) R)
    have hglobal (x : H) : φ xhat ≤ φ x := by
      by_cases hxR : x ∈ closedBall (0 : H) R; · exact hxhat_min hxR
      have hgt : R < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hxR)
      have hxn : 0 < ‖x‖ := zero_lt_one.trans_le ((le_max_right ‖x₁‖ 1).trans
        ((le_max_left _ _).trans_lt hgt).le)
      have hle1 : φ xhat ≤ (m₁ : EReal) := hφ_x₁ ▸ hxhat_min hx₁_ball
      rcases eq_or_ne (f x) ⊤ with hxt | hxt; · simp [φ, hxt]
      let y' : H := y + (r / ‖x‖) • x
      have hy'_mem : y' ∈ closedBall y r := by
        rw [mem_closedBall, dist_self_add_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr.le hxn.le), div_mul_cancel₀ _ hxn.ne']
      have hhy' : h y' ≤ (M : EReal) := by
        rw [← EReal.coe_toReal (interior_subset (hrD hy'_mem)) (hh.ne_bot _), EReal.coe_le_coe_iff]
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM y' hy'_mem)
      have hfy := (TauCeti.sub_le_fenchelConjugate (innerₗ H) f x y').trans hhy'
      have hxy' : innerₗ H x y' = ⟪x, y⟫_ℝ + r * ‖x‖ := by
        rw [innerₗ_apply_apply, inner_add_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]; field_simp [hxn.ne']
      rw [hxy', ← EReal.coe_toReal hxt (hf_prop.ne_bot x), ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hfy
      refine hle1.trans ?_; dsimp only [φ]
      rw [← EReal.coe_toReal hxt (hf_prop.ne_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [(div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hgt)]
    have hxhat_top : f xhat ≠ ⊤ := fun ht ↦ by
      have hle := (hglobal x₁).trans_eq hφ_x₁; simp [φ, ht] at hle
    refine ⟨xhat, (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
      hf_prop.ne_bot hxhat_top).mpr fun x hx ↦ ?_⟩
    have hle := hglobal x; dsimp only [φ] at hle
    rw [← EReal.coe_toReal hxhat_top (hf_prop.ne_bot xhat),
      ← EReal.coe_toReal hx (hf_prop.ne_bot x), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    rw [innerₗ_apply_apply, inner_sub_left]; linarith
  have heq_on_sub {x : H} (hx : x ∈ effectiveDomain (subdifferential (innerₗ H) g)) :
      g x = f x := by
    obtain ⟨y, hy⟩ := hx; have hxy := hh.mem_subdifferential_fenchelConjugate_iff.mp hy
    have hy_int : y ∈ interior {z : H | h z ≠ ⊤} := by
      by_contra hnot; rw [hsmooth.subdifferential_eq_empty_of_notMem_interior hh hnot] at hxy
      exact hxy
    obtain ⟨xhat, hxhat_sub⟩ := hattain hy_int
    have hxhat_h : xhat ∈ subdifferential (innerₗ H) h y := by
      simpa only [h, flip_innerₗ] using
        TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hxhat_sub
    rcases hsmooth.isAtMostSingleValued_subdifferential y hxy hxhat_h with rfl
    simpa only [g, h, flip_innerₗ] using
      TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hxhat_sub
  let Dg : Set H := {x : H | g x ≠ ⊤}
  have hDg_conv : Convex ℝ Dg := TauCeti.convex_setOf_ne_top hg.convex_epigraph
  obtain ⟨x₀, hx₀_ri⟩ := Set.Nonempty.intrinsicInterior hDg_conv hg.exists_ne_top
  have hx₀_Dg : x₀ ∈ Dg := intrinsicInterior_subset hx₀_ri
  funext x; refine le_antisymm (hg_le_f x) ?_
  rcases eq_or_ne (g x) ⊤ with hgx_top | hgx_D; · rw [hgx_top]; exact le_top
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹; let u : ℕ → H := fun n ↦ t n • x₀ + (1 - t n) • x
  have ht_pos (n : ℕ) : 0 < t n := inv_pos.mpr (by positivity)
  have h1t_pos (n : ℕ) : 0 < 1 - t n := by
    linarith [inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < n + 2)]
  have hu_ri (n : ℕ) : u n ∈ intrinsicInterior ℝ Dg :=
    hDg_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hx₀_ri (subset_intrinsicClosure hgx_D) ⟨t n, 1 - t n, ht_pos n, h1t_pos n, by ring, rfl⟩
  have hu_eq (n : ℕ) : f (u n) = g (u n) := (heq_on_sub
    (TauCeti.nonempty_subdifferential_of_mem_intrinsicInterior hg.convex_epigraph (hg.ne_bot _)
      (hu_ri n))).symm
  have hu_lim : Tendsto u atTop (𝓝 x) := by
    simpa [u, sub_zero, zero_smul, one_smul, zero_add] using (tendsto_inv_add_two.smul_const x₀).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_add_two).smul_const x)
  have ha_lim : Tendsto (fun n ↦ t n * (g x₀).toReal + (1 - t n) * (g x).toReal)
      atTop (𝓝 (g x).toReal) := by
    simpa [t, sub_zero, zero_mul, one_mul, zero_add] using
      (tendsto_inv_add_two.mul_const (g x₀).toReal).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_add_two).mul_const (g x).toReal)
  have hfx_le := le_coe_of_lsc_tendsto hf_lsc hu_lim ha_lim fun n ↦ hu_eq n ▸
    TauCeti.le_coe_of_convex_epigraph hg.convex_epigraph hx₀_Dg hgx_D
      (ht_pos n).le (h1t_pos n).le (by ring)
  rwa [EReal.coe_toReal hgx_D (hg.ne_bot x)] at hfx_le

/-- **Soloviov's $\Gamma_0(H)$ theorem**: on a finite-dimensional real inner product space, every
proper lower-semicontinuous functional $f : H \to \overline{\mathbb{R}}$ whose Fenchel conjugate
$f^\star$ is essentially smooth belongs to $\Gamma_0(H)$. -/
theorem inGamma0_of_isEssentiallySmooth_fenchelConjugate {f : H → EReal}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hsmooth : IsEssentiallySmooth (TauCeti.fenchelConjugate (innerₗ H) f)) : InGamma0 f := by
  obtain ⟨x₁, hx₁⟩ := hf_prop.exists_ne_top; obtain ⟨y₀, hy₀⟩ := hsmooth.nonempty_interior_effDom
  have hh : InGamma0 (TauCeti.fenchelConjugate (innerₗ H) f) :=
    ⟨⟨TauCeti.fenchelConjugate_ne_bot (innerₗ H) hx₁, y₀, interior_subset hy₀⟩,
      TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f,
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f⟩
  rw [← biconjugate_eq_of_isEssentiallySmooth_fenchelConjugate hf_prop hf_lsc hsmooth]
  exact hh.fenchelConjugate

/-- **Soloviov's convexity theorem**: on a finite-dimensional real inner product space, every
proper lower-semicontinuous functional $f : H \to \overline{\mathbb{R}}$ whose Fenchel conjugate
$f^\star$ is essentially smooth has convex real epigraph. -/
theorem convex_epigraph_of_isEssentiallySmooth_fenchelConjugate {f : H → EReal}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hsmooth : IsEssentiallySmooth (TauCeti.fenchelConjugate (innerₗ H) f)) :
    Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  (inGamma0_of_isEssentiallySmooth_fenchelConjugate hf_prop hf_lsc hsmooth).convex_epigraph

end SoloviovConvexity

/-! ### 4. Strong-Convexity Supremum Inheritance & Subdifferential Constant-Difference Uniqueness -/

section StrongConvexitySupAndSubdiffConst

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Supremum inheritance of lower semicontinuity and strong convexity**: on a complete real
Hilbert space, if $g$ and $h$ are proper potentials, $h$ is lower semicontinuous and
$\lambda$-strongly convex ($\lambda \in \mathbb{R}$), and
$f(x) = \sup_{y \in \mathrm{dom}\,g} (h(x + y) - g(y))$, then $f$ is lower semicontinuous and
$\lambda$-strongly convex. -/
theorem lowerSemicontinuous_and_isStronglyConvexWith_of_eq_iSup_add_sub
    {f g h : H → EReal} {lam : ℝ} (hg : IsProperPotential g) (hh : IsProperPotential h)
    (hh_lsc : LowerSemicontinuous h) (hh_sc : IsStronglyConvexWith lam h)
    (heq : ∀ x, f x = ⨆ (y : H) (_ : g y ≠ ⊤), (h (x + y) - g y)) :
    LowerSemicontinuous f ∧ IsStronglyConvexWith lam f := by
  let qlam : H → ℝ := fun z ↦ (lam / 2) * ‖z‖ ^ 2
  let k : H → EReal := fun z ↦ h z - (qlam z : EReal); obtain ⟨z₀, hz₀⟩ := hh.exists_ne_top
  have hk : InGamma0 k := by
    refine ⟨⟨fun z ↦ ?_, z₀, ?_⟩, ?_, isStronglyConvexWith_iff.mp hh_sc⟩
    · dsimp only [k]; rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_bot_iff.mpr ⟨hh.ne_bot z, EReal.coe_ne_bot _⟩
    · dsimp only [k]; rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _)
    · rw [show k = fun z ↦ h z + ((-qlam z : ℝ) : EReal) from
        funext fun z ↦ by dsimp only [k]; rw [sub_eq_add_neg, EReal.coe_neg]]
      exact lsc_add_of_ne_bot hh_lsc (continuous_coe_real_ereal.comp
        (continuous_const.mul (continuous_norm.pow 2)).neg).lowerSemicontinuous
        hh.ne_bot (fun _ ↦ EReal.coe_ne_bot _)
  let Dg : Type _ := {y : H // g y ≠ ⊤}
  let Dk : Type _ := {z : H // TauCeti.fenchelConjugate (innerₗ H) k z ≠ ⊤}
  obtain ⟨y₀, hy₀⟩ := hg.exists_ne_top; obtain ⟨w₀, hw₀⟩ := hk.fenchelConjugate.exists_ne_top
  have : Nonempty Dg := ⟨⟨y₀, hy₀⟩⟩; have : Nonempty Dk := ⟨⟨w₀, hw₀⟩⟩
  let c : Dg × Dk → ℝ := fun p ↦ ⟪p.1.val, p.2.val⟫_ℝ + qlam p.1.val - (g p.1.val).toReal -
    (TauCeti.fenchelConjugate (innerₗ H) k p.2.val).toReal
  let slope : Dg × Dk → H := fun p ↦ p.2.val + lam • p.1.val
  let ξ : H → EReal := fun x ↦ ⨆ p : Dg × Dk, ((⟪x, slope p⟫_ℝ + c p : ℝ) : EReal)
  have hξ_bot (x : H) : ξ x ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe _).trans_le
    (le_iSup (fun p : Dg × Dk ↦ ((⟪x, slope p⟫_ℝ + c p : ℝ) : EReal)) (⟨y₀, hy₀⟩, ⟨w₀, hw₀⟩)))
  have hf_decomp (x : H) : f x = ξ x + (qlam x : EReal) := by
    rw [heq x]
    have hterm (y : H) (hy : g y ≠ ⊤) : h (x + y) - g y =
        (qlam x : EReal) + ⨆ z : Dk, ((⟪x, z.val + lam • y⟫_ℝ + (⟪y, z.val⟫_ℝ + qlam y -
          (g y).toReal - (TauCeti.fenchelConjugate (innerₗ H) k z.val).toReal) : ℝ) : EReal) := by
      have hh_eq : h (x + y) = TauCeti.fenchelConjugate (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) k) (x + y) + (qlam (x + y) : EReal) := by
        rw [congrFun hk.biconjugate_eq (x + y)]; exact EReal.sub_add_cancel.symm
      have hqlam_add : qlam (x + y) = qlam x + ⟪x, lam • y⟫_ℝ + qlam y := by
        dsimp only [qlam]; rw [norm_add_sq_real, real_inner_smul_right]; ring
      set rgy : ℝ := (g y).toReal
      have hgy_eq : g y = (rgy : EReal) := (EReal.coe_toReal hy (hg.ne_bot y)).symm
      rw [hh_eq, hgy_eq, sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add,
        fenchelConjugate_eq_iSup_ne_top hk.fenchelConjugate.ne_bot (x + y),
        add_comm _ ((qlam (x + y) + -rgy : ℝ) : EReal), AddQuantale.add_iSup_distrib,
        AddQuantale.add_iSup_distrib]
      refine iSup_congr fun z ↦ ?_
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff, hqlam_add,
        inner_add_right, real_inner_comm x z.val, real_inner_comm y z.val, inner_add_right]; ring
    have hsup_eq :
        (⨆ (y : H) (_ : g y ≠ ⊤), (h (x + y) - g y)) = ⨆ u : Dg, (h (x + u.val) - g u.val) :=
      le_antisymm (iSup₂_le fun y hy ↦ le_iSup (fun u : Dg ↦ h (x + u.val) - g u.val) ⟨y, hy⟩)
        (iSup_le fun u ↦ le_iSup₂ (f :=
            fun (y : H) (_ : g y ≠ ⊤) ↦ h (x + y) - g y) u.val u.property)
    rw [hsup_eq]; conv_lhs => enter [1, u]; rw [hterm u.val u.property]
    rw [← AddQuantale.add_iSup_distrib, add_comm]; congr 1
    exact le_antisymm
      (iSup₂_le fun u z ↦ le_iSup (fun p : Dg × Dk ↦ ((⟪x, slope p⟫_ℝ + c p : ℝ) : EReal)) (u, z))
      (iSup_le fun ⟨u, z⟩ ↦ le_iSup₂ (f := fun (u : Dg) (z : Dk) ↦
        ((⟪x, z.val + lam • u.val⟫_ℝ + (⟪u.val, z.val⟫_ℝ + qlam u.val - (g u.val).toReal -
          (TauCeti.fenchelConjugate (innerₗ H) k z.val).toReal) : ℝ) : EReal)) u z)
  have hξ_lsc : LowerSemicontinuous ξ := lowerSemicontinuous_iSup fun _ ↦
    (continuous_coe_real_ereal.comp
      ((continuous_id.inner continuous_const).add continuous_const)).lowerSemicontinuous
  have hξ_conv : Convex ℝ {q : H × ℝ | ξ q.1 ≤ (q.2 : EReal)} := by
    have h_inter : {q : H × ℝ | ξ q.1 ≤ (q.2 : EReal)} =
        ⋂ p : Dg × Dk, {q : H × ℝ | ⟪q.1, slope p⟫_ℝ + c p ≤ q.2} := by
      ext ⟨x, t⟩; simp only [mem_ofPred_eq, mem_iInter, ξ, iSup_le_iff, EReal.coe_le_coe_iff]
    rw [h_inter]; refine convex_iInter fun p ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab ↦ ?_
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, inner_add_left,
      real_inner_smul_left] at h₁ h₂ ⊢
    nlinarith [show a * c p + b * c p = c p by rw [← add_mul, hab, one_mul]]
  refine ⟨?_, ?_⟩
  · rw [show f = fun x ↦ ξ x + (qlam x : EReal) from funext hf_decomp]
    exact lsc_add_of_ne_bot hξ_lsc (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous
      hξ_bot (fun _ ↦ EReal.coe_ne_bot _)
  · rw [isStronglyConvexWith_iff]; convert hξ_conv using 1; ext ⟨x, t⟩
    simp only [mem_ofPred_eq, hf_decomp x]
    change ξ x + (qlam x : EReal) - (qlam x : EReal) ≤ (t : EReal) ↔ _
    rw [EReal.add_sub_cancel_right]

/-- When $\lambda \ge 0$ and $f$ is proper, supremum convolution
$f(x) = \sup_{y \in \mathrm{dom}\,g} (h(x + y) - g(y))$ with a lower-semicontinuous
$\lambda$-strongly convex proper potential $h$ places $f$ in $\Gamma_0(H)$. -/
theorem inGamma0_of_eq_iSup_add_sub {f g h : H → EReal} {lam : ℝ}
    (hlam : 0 ≤ lam) (hf : IsProperPotential f) (hg : IsProperPotential g)
    (hh : IsProperPotential h) (hh_lsc : LowerSemicontinuous h)
    (hh_sc : IsStronglyConvexWith lam h)
    (heq : ∀ x, f x = ⨆ (y : H) (_ : g y ≠ ⊤), (h (x + y) - g y)) : InGamma0 f :=
  let ⟨hlsc, hsc⟩ :=
    lowerSemicontinuous_and_isStronglyConvexWith_of_eq_iSup_add_sub hg hh hh_lsc hh_sc heq
  ⟨hf, hlsc, hsc.convex_epigraph hlam⟩

/-- **Subdifferential constant-difference uniqueness** (Rockafellar–Brezis integration): on a
complete real Hilbert space, if $f, g \in \Gamma_0(H)$ have identical subdifferentials
$\partial f = \partial g$, then $g = f + \rho$ for some real constant $\rho \in \mathbb{R}$. -/
theorem InGamma0.exists_eq_add_const_of_subdifferential_eq {f g : H → EReal}
    (hf : InGamma0 f) (hg : InGamma0 g)
    (hsub : subdifferential (innerₗ H) f = subdifferential (innerₗ H) g) :
    ∃ ρ : ℝ, ∀ x : H, g x = f x + (ρ : EReal) := by
  let τ₁ : ℝ≥0 := ⟨1, zero_lt_one.le⟩; have hτ₁ : (0 : ℝ≥0) < τ₁ := NNReal.coe_pos.mp zero_lt_one
  have hprox (x : H) : proximalOp f τ₁ x = proximalOp g τ₁ x := by
    have hmem := smul_sub_proximalOp_mem_subdifferential hf.isProperPotential hf.convex_epigraph
      hf.lowerSemicontinuous hτ₁ x
    rw [hsub] at hmem
    exact (eq_proximalOp_iff_mem_subdifferential hg.isProperPotential hg.convex_epigraph
      hg.lowerSemicontinuous hτ₁).mpr hmem
  let ef : H → ℝ := fun z ↦ (TauCeti.moreauYosida f τ₁ z).toReal
  let eg : H → ℝ := fun z ↦ (TauCeti.moreauYosida g τ₁ z).toReal; let d : H → ℝ := eg - ef
  have hd_fderiv (z : H) : HasFDerivAt d (0 : H →L[ℝ] ℝ) z := by
    have hgf := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_toReal_moreauYosida
      hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous hτ₁ z)
    have hgg := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_toReal_moreauYosida
      hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous hτ₁ z)
    rw [← hprox z] at hgg; have hd := hgg.sub hgf; rwa [sub_self] at hd
  set ρ : ℝ := d 0
  have heg_eq (u : H) : eg u = ef u + ρ := by
    have hconst := is_const_of_fderiv_eq_zero (fun z ↦ (hd_fderiv z).differentiableAt)
      (fun z ↦ (hd_fderiv z).fderiv) u 0
    simp only [d, Pi.sub_apply] at hconst ⊢; dsimp only [ρ, d, Pi.sub_apply]; linarith
  have hconj_eq (u : H) :
      TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ g z + halfNormSq z) u =
        TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ f z + halfNormSq z) u +
          ((-ρ : ℝ) : EReal) := by
    have hcf : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ f z + halfNormSq z) u =
        halfNormSq u - TauCeti.moreauYosida f τ₁ u := by
      simpa only [inv_one, EReal.coe_one, one_mul, one_smul] using
        fenchelConjugate_add_inv_mul_halfNormSq f zero_lt_one u
    have hcg : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ g z + halfNormSq z) u =
        halfNormSq u - TauCeti.moreauYosida g τ₁ u := by
      simpa only [inv_one, EReal.coe_one, one_mul, one_smul] using
        fenchelConjugate_add_inv_mul_halfNormSq g zero_lt_one u
    have hmf : TauCeti.moreauYosida f τ₁ u = (ef u : EReal) := (EReal.coe_toReal
      (moreauYosida_ne_top hf.isProperPotential hτ₁ u)
      (moreauYosida_ne_bot hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous hτ₁ u)
      ).symm
    have hmg : TauCeti.moreauYosida g τ₁ u = (eg u : EReal) := (EReal.coe_toReal
      (moreauYosida_ne_top hg.isProperPotential hτ₁ u)
      (moreauYosida_ne_bot hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous hτ₁ u)
      ).symm
    rw [hcg, hcf, hmg, hmf, heg_eq u, halfNormSq_apply]
    simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  refine ⟨ρ, fun x ↦ ?_⟩
  have hbi : g x + halfNormSq x = f x + halfNormSq x + (ρ : EReal) := by
    rw [← congrFun hg.add_halfNormSq.biconjugate_eq x, funext hconj_eq,
      TauCeti.fenchelConjugate_add_const, congrFun hf.add_halfNormSq.biconjugate_eq x,
      sub_eq_add_neg, EReal.coe_neg, neg_neg]
  rw [halfNormSq_apply] at hbi
  rw [← EReal.add_sub_cancel_right (a := g x) (b := ((2 : ℝ)⁻¹ * ‖x‖ ^ 2 : ℝ)), hbi,
    add_right_comm, EReal.add_sub_cancel_right]

/-- Full equivalence between subdifferential equality and constant difference in $\Gamma_0(H)$. -/
theorem InGamma0.subdifferential_eq_iff_exists_eq_add_const {f g : H → EReal}
    (hf : InGamma0 f) (hg : InGamma0 g) :
    subdifferential (innerₗ H) f = subdifferential (innerₗ H) g ↔
      ∃ ρ : ℝ, ∀ x : H, g x = f x + (ρ : EReal) := by
  refine ⟨hf.exists_eq_add_const_of_subdifferential_eq hg, fun ⟨ρ, hρ⟩ ↦ ?_⟩
  funext x; ext y; rw [show g = fun z ↦ f z + (ρ : EReal) from funext hρ]
  simpa [add_zero] using (TauCeti.mem_subdifferential_add_affine_iff (innerₗ H) (f := f)
    (x := x) (q := 0) (c := ρ) (y := y)).symm

end StrongConvexitySupAndSubdiffConst

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- On any complete real Hilbert space, `halfNormSq` satisfies `IsRockafellarEssentiallySmooth`. -/
theorem isRockafellarEssentiallySmooth_halfNormSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsRockafellarEssentiallySmooth (halfNormSq : H → EReal) := by
  have hdom : {x : H | (halfNormSq : H → EReal) x ≠ ⊤} = univ := eq_univ_of_forall halfNormSq_ne_top
  refine ⟨by rw [hdom, interior_univ]; exact ⟨0, mem_univ 0⟩, fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [toReal_halfNormSq]
    exact (differentiableAt_const _).mul (DifferentiableAt.norm_sq ℝ differentiableAt_id)
  · rw [hdom, interior_univ, frontier_univ] at hx; exact absurd hx (notMem_empty x)

/-- On any nontrivial complete real Hilbert space, the closed unit-ball indicator
$\delta_{\overline{B}(0, 1)}$ has nonempty domain interior where its real representative is smooth,
yet fails `IsRockafellarEssentiallySmooth` (violating boundary steepness). -/
theorem not_isRockafellarEssentiallySmooth_charIndicator_closedBall {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ¬ IsRockafellarEssentiallySmooth (charIndicator (closedBall (0 : H) 1)) := by
  intro hr; have hdom := setOf_charIndicator_ne_top (closedBall (0 : H) 1)
  have hint := interior_closedBall (0 : H) one_ne_zero
  obtain ⟨v, hv⟩ := exists_ne (0 : H); have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : H := ‖v‖⁻¹ • v
  have hxn : ‖x‖ = 1 := by
    simp only [x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
  let u : ℕ → H := fun k ↦ ((1 : ℝ) - ((k : ℝ) + 2)⁻¹) • x
  have hu_ball (k : ℕ) : u k ∈ ball (0 : H) 1 := by
    have ht0 : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    have ht1 : ((k : ℝ) + 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith), hxn, mul_one]; linarith
  have hu_lim : Tendsto u atTop (𝓝 x) := by
    simpa [u] using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_add_two).smul_const x
  have hx_fr : x ∈ frontier (interior {z : H | charIndicator (closedBall (0 : H) 1) z ≠ ⊤}) := by
    rw [hdom, hint]; refine ⟨mem_closure_of_tendsto hu_lim (Eventually.of_forall hu_ball), ?_⟩
    rw [isOpen_ball.interior_eq]; simp [hxn]
  have hsteep := hr.tendsto_norm_gradient_atTop hx_fr
    (fun k ↦ by rw [hdom, hint]; exact hu_ball k) hu_lim
  have hgrad_zero (k : ℕ) :
      gradient (fun z ↦ (charIndicator (closedBall (0 : H) 1) z).toReal) (u k) = 0 := by
    have hev : (fun z ↦ (charIndicator (closedBall (0 : H) 1) z).toReal) =ᶠ[𝓝 (u k)] fun _ ↦ 0 := by
      filter_upwards [isOpen_ball.mem_nhds (hu_ball k)] with z hz
      rw [charIndicator_of_mem (ball_subset_closedBall hz), EReal.toReal_zero]
    exact ((hasGradientAt_const (u k) (0 : ℝ)).congr_of_eventuallyEq hev).gradient
  simp only [hgrad_zero, norm_zero] at hsteep
  obtain ⟨_, hk⟩ := (hsteep.eventually_gt_atTop 1).exists; linarith

/-- **Sharpness of essential smoothness of $f^\star$ in Soloviov's theorem**: on any nontrivial
real inner product space, there exists a proper lower-semicontinuous functional $f$ whose Fenchel
conjugate is not essentially smooth and whose epigraph is not convex. -/
theorem exists_proper_lsc_not_convex_epigraph (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ f : H → EReal, IsProperPotential f ∧ LowerSemicontinuous f ∧
      ¬ IsEssentiallySmooth (TauCeti.fenchelConjugate (innerₗ H) f) ∧
      ¬ Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H); let S : Set H := {-v, v}
  refine ⟨charIndicator S, ⟨charIndicator_ne_bot S, v, by simp [S]⟩,
    lowerSemicontinuous_charIndicator_iff.mpr (isClosed_singleton.union isClosed_singleton), ?_, ?_⟩
  · rintro ⟨_, hsv⟩; have hv_mem : v ∈ S := Or.inr rfl
    have hconj0 : TauCeti.fenchelConjugate (innerₗ H) (charIndicator S) 0 = 0 := le_antisymm
      (TauCeti.fenchelConjugate_le (innerₗ H) fun z ↦ by by_cases hz : z ∈ S <;> simp [hz])
      (by simpa [charIndicator_of_mem hv_mem] using
        TauCeti.sub_le_fenchelConjugate (innerₗ H) (charIndicator S) v 0)
    have hmem_sub {z : H} (hz : z ∈ S) : z ∈ subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (charIndicator S)) 0 := by
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨hconj0 ▸ EReal.coe_ne_bot 0, hconj0 ▸ EReal.coe_ne_top 0, fun y ↦ ?_⟩
      rw [hconj0, zero_add, sub_zero]
      simpa [charIndicator_of_mem hz, innerₗ_apply_apply, real_inner_comm] using
        TauCeti.sub_le_fenchelConjugate (innerₗ H) (charIndicator S) z y
    have heq := congrArg (fun u : H ↦ u + v) (hsv 0 (hmem_sub hv_mem) (hmem_sub (Or.inl rfl)))
    rw [neg_add_cancel, ← two_smul ℝ v] at heq
    exact hv ((smul_eq_zero.mp heq).resolve_left two_ne_zero)
  · rw [convex_epigraph_charIndicator_iff]; intro hconv
    have h0 : (0 : H) ∈ S := by
      simpa using hconv (Or.inl rfl : -v ∈ S) (Or.inr rfl : v ∈ S)
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    exact h0.elim (fun h1 ↦ hv (neg_eq_zero.mp h1.symm)) (fun h2 ↦ hv h2.symm)

/-- **Sharpness of lower semicontinuity in Soloviov's theorem**: on any nontrivial real inner
product space, there exists a proper functional $f$ whose Fenchel conjugate is essentially smooth
(`halfNormSq`), yet $f$ fails lower semicontinuity and does not have convex epigraph. -/
theorem exists_proper_isEssentiallySmooth_fenchelConjugate_not_convex_epigraph (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ f : H → EReal, IsProperPotential f ∧
      IsEssentiallySmooth (TauCeti.fenchelConjugate (innerₗ H) f) ∧
      ¬ LowerSemicontinuous f ∧ ¬ Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H); have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : H := ‖v‖⁻¹ • v
  have hun : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hun; norm_num at hun
  let f : H → EReal := fun x ↦ if x = 0 then ((1 : ℝ) : EReal) else halfNormSq x
  have hf_prop : IsProperPotential f :=
    ⟨fun x ↦ by dsimp only [f]; split_ifs; exacts [EReal.coe_ne_bot 1, halfNormSq_ne_bot x],
      0, by simp only [f, ↓reduceIte]; exact EReal.coe_ne_top 1⟩
  have hconj : TauCeti.fenchelConjugate (innerₗ H) f = halfNormSq := by
    funext y; refine le_antisymm ?_ ?_
    · rw [← fenchelConjugate_halfNormSq]
      refine TauCeti.fenchelConjugate_antitone (innerₗ H) (fun x ↦ ?_) y
      dsimp only [f]; split_ifs with hx0
      · subst hx0; rw [halfNormSq_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num
      · exact le_rfl
    · by_cases hy0 : y = 0
      · subst hy0; rw [halfNormSq_zero]
        have hlim : Tendsto (fun n : ℕ ↦ (((-(2 : ℝ)⁻¹ * ((n : ℝ) + 2)⁻¹ ^ 2) : ℝ) : EReal))
            atTop (𝓝 ((0 : ℝ) : EReal)) :=
          continuous_coe_real_ereal.continuousAt.tendsto.comp
            (by simpa using (tendsto_const_nhds (x := -(2 : ℝ)⁻¹)).mul (tendsto_inv_add_two.pow 2))
        refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
        have ht_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
        have htu_ne : ((n : ℝ) + 2)⁻¹ • u ≠ 0 := smul_ne_zero ht_pos.ne' hu_ne
        refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ H) f (((n : ℝ) + 2)⁻¹ • u) 0)
        simp only [f, htu_ne, ↓reduceIte, map_zero, halfNormSq_apply, norm_smul,
          Real.norm_of_nonneg ht_pos.le, hun, mul_one, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        ring_nf; exact le_rfl
      · refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ H) f y y)
        simp only [f, hy0, ↓reduceIte, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
          halfNormSq_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  refine ⟨f, hf_prop, hconj ▸ isEssentiallySmooth_halfNormSq, fun hlsc ↦ ?_, fun hconv ↦ ?_⟩
  · have hle := le_coe_of_lsc_tendsto hlsc (u := fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ • u) (x := 0)
      (by simpa using tendsto_inv_add_two.smul_const u)
      (a := fun n : ℕ ↦ (2 : ℝ)⁻¹ * ((n : ℝ) + 2)⁻¹ ^ 2) (L := 0)
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul (tendsto_inv_add_two.pow 2))
      fun n ↦ by
        have ht : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
        simp only [f, smul_ne_zero ht.ne' hu_ne, ↓reduceIte, halfNormSq_apply, norm_smul,
          Real.norm_of_nonneg ht.le, hun, mul_one, le_rfl]
    simp only [f, ↓reduceIte, EReal.coe_le_coe_iff] at hle; norm_num at hle
  · have h₁ : f u ≤ ((2⁻¹ : ℝ) : EReal) := by simp [f, hu_ne, halfNormSq_apply, hun]
    have h₂ : f (-u) ≤ ((2⁻¹ : ℝ) : EReal) := by
      simp [f, neg_ne_zero.mpr hu_ne, halfNormSq_apply, hun]
    have hmid := hconv (x := (u, 2⁻¹)) (y := (-u, 2⁻¹)) h₁ h₂
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_neg,
      add_neg_cancel, f, ↓reduceIte, EReal.coe_le_coe_iff] at hmid; norm_num at hmid

end Witnesses

end VariationalAnalysis
