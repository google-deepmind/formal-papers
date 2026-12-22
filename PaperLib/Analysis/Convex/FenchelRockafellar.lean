/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Fenchel–Rockafellar Strong Duality and Moreau–Rockafellar Subdifferential Calculus

Pointwise addition of extended-real convex functionals is dual to infimal convolution of their
Legendre–Fenchel conjugates. On arbitrary real dual pairs, weak Fenchel duality, Kuhn–Tucker
primal–dual optimality, and the inclusions `∂f(x) + ∂g(x) ⊆ ∂(f + g)(x)` and
`A⋆(∂g(A x)) ⊆ ∂(g ∘ A)(x)` hold unconditionally. On any real topological vector space (without
local convexity), Rockafellar's local upper-boundedness qualification enables geometric Hahn–Banach
separation in `G × ℝ` to close the duality gap, attain the dual optimum, and prove exact equality
in the Moreau–Rockafellar chain/sum rules and conjugate convolution `(f + g)⋆ = f⋆ □ g⋆`.

## Main declarations

* `TauCeti.weak_fenchel_duality_pointwise`, `TauCeti.weak_fenchel_duality_le_iInf`,
  `TauCeti.weak_fenchel_duality`: unconditional weak Fenchel duality on paired real vector spaces.
* `TauCeti.kuhn_tucker_fenchel_iff`, `TauCeti.isGreatest_and_eq_iInf_of_mem_subdifferential`:
  primal–dual Kuhn–Tucker subdifferential optimality equivalence and saddle-point attainment.
* `TauCeti.fenchel_rockafellar_duality`, `TauCeti.fenchel_rockafellar_duality_id`,
  `TauCeti.fenchel_rockafellar_duality_innerₗ`: strong Fenchel–Rockafellar duality (`IsGreatest`)
  on real topological vector spaces and real Hilbert spaces.
* `TauCeti.convex_epigraph_sub_dual_iff`, `TauCeti.mem_subdifferential_sub_dual_iff`,
  `TauCeti.mem_subdifferential_topDualPairing_toDual_iff`: dual-tilt epigraph and subdifferential
  invariance and Hilbert-space Riesz subdifferential translation.
* `TauCeti.subdifferential_add_subset`, `TauCeti.image_subdifferential_comp_subset`,
  `TauCeti.subdifferential_add_comp_eq`, `TauCeti.subdifferential_add_eq`,
  `TauCeti.subdifferential_add_coe_of_continuousAt`,
  `TauCeti.subdifferential_add_coe_of_continuous`, `TauCeti.subdifferential_innerₗ_add_eq`:
  unconditional inclusions and Moreau–Rockafellar chain/sum rules.
* `TauCeti.fenchelConjugate_add_le_infimalConv`, `TauCeti.fenchelConjugate_add_eq_infimalConv`,
  `TauCeti.isExactInfimalConv_fenchelConjugate_add`,
  `TauCeti.fenchelConjugate_innerₗ_add_eq_infimalConv`: `(f + g)⋆ = f⋆ □ g⋆` and dual attainment.
* `TauCeti.negSqrtRay`, `TauCeti.nonposIndicator`, `TauCeti.subdifferential_negSqrtRay_ssubset_add`:
  qualification-failure counterexample on `ℝ` (`∂f(0) + ∂g(0) = ∅ ⊂ ∂(f + g)(0) = Set.univ`).

## References

* Huan Li, Cong Fang, Wotao Yin, Zhouchen Lin, *Decentralized Accelerated Gradient Methods With
  Increasing Penalty Parameters*, arXiv:1810.01053 (2018) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace TauCeti

/-! ### Private dual-tilt and Hilbert-space helpers -/
section PrivateHelpers

private lemma fenchelConjugate_sub_dual {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] (f : E → EReal) (ℓ η : StrongDual ℝ E) :
    fenchelConjugate (topDualPairing ℝ E).flip (fun z ↦ f z - (ℓ z : EReal)) η =
      fenchelConjugate (topDualPairing ℝ E).flip f (η + ℓ) := by
  rw [fenchelConjugate_apply, fenchelConjugate_apply]; refine iSup_congr fun z ↦ ?_
  simp only [LinearMap.flip_apply, topDualPairing_apply, add_apply]
  rw [EReal.sub_sub_coe_eq_add_coe_sub, ← EReal.coe_add]

private lemma fenchelConjugate_topDualPairing_toDual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → EReal) (y : H) :
    fenchelConjugate (topDualPairing ℝ H).flip f (InnerProductSpace.toDual ℝ H y) =
      fenchelConjugate (innerₗ H) f y := by
  rw [fenchelConjugate_apply, fenchelConjugate_apply]; refine iSup_congr fun x ↦ ?_
  simp [LinearMap.flip_apply, topDualPairing_apply, InnerProductSpace.toDual_apply_apply,
    innerₗ_apply_apply, real_inner_comm]

private lemma toDual_comp_eq_adjoint {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (A : H₁ →L[ℝ] H₂) (z : H₂) :
    (InnerProductSpace.toDual ℝ H₂ z).comp A =
      InnerProductSpace.toDual ℝ H₁ (ContinuousLinearMap.adjoint A z) := by
  ext x; simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
end PrivateHelpers
/-! ### Unconditional weak Fenchel duality, Kuhn–Tucker optimality, and inclusions -/
section WeakDualityAndKuhnTucker

variable {E F G H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

/-- **Pointwise weak Fenchel duality** on paired real vector spaces `(E, F, B)` and `(G, H, C)`
linked by `∀ x y, B x (Astar y) = C (A x) y`: whenever `f` and `g` never take `⊥` and `y : H`
satisfies `f⋆(A⋆ y) ≠ ⊤` and `g⋆(-y) ≠ ⊤`, `-f⋆(A⋆ y) - g⋆(-y) ≤ f(x) + g(A x)` for all `x : E`. -/
theorem weak_fenchel_duality_pointwise (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : G →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (A : E →ₗ[ℝ] G) (Astar : H →ₗ[ℝ] F) (hadj : ∀ x y, B x (Astar y) = C (A x) y)
    {f : E → EReal} {g : G → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (x : E) {y : H} (hyf : fenchelConjugate B f (Astar y) ≠ ⊤)
    (hyg : fenchelConjugate C g (-y) ≠ ⊤) :
    -fenchelConjugate B f (Astar y) - fenchelConjugate C g (-y) ≤ f x + g (A x) := by
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [hfx, EReal.top_add_of_ne_bot (hg_bot (A x))]; exact le_top
  rcases eq_or_ne (g (A x)) ⊤ with hgAx | hgAx
  · rw [hgAx, EReal.add_top_of_ne_bot (hf_bot x)]; exact le_top
  have hfb := fenchelConjugate_ne_bot B hfx (Astar y)
  have hgb := fenchelConjugate_ne_bot C hgAx (-y)
  have hfy1 := le_toReal_add_toReal_fenchelConjugate B hfx hyf
  have hfy2 := le_toReal_add_toReal_fenchelConjugate C hgAx hyg
  rw [map_neg, ← hadj x y] at hfy2
  rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_toReal hgAx (hg_bot (A x)),
    ← EReal.coe_toReal hyf hfb, ← EReal.coe_toReal hyg hgb,
    ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- Dual-feasible lower bound for `⨅ x : E, (f x + g (A x))` when `f⋆(A⋆ y), g⋆(-y) ≠ ⊤`. -/
theorem weak_fenchel_duality_le_iInf (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : G →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (A : E →ₗ[ℝ] G) (Astar : H →ₗ[ℝ] F) (hadj : ∀ x y, B x (Astar y) = C (A x) y)
    {f : E → EReal} {g : G → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    {y : H} (hyf : fenchelConjugate B f (Astar y) ≠ ⊤)
    (hyg : fenchelConjugate C g (-y) ≠ ⊤) :
    -fenchelConjugate B f (Astar y) - fenchelConjugate C g (-y) ≤ ⨅ x : E, (f x + g (A x)) :=
  le_iInf fun x ↦ weak_fenchel_duality_pointwise B C A Astar hadj hf_bot hg_bot x hyf hyg

/-- **Unconditional weak Fenchel duality** on paired real vector spaces `(E, F, B)` and
`(G, H, C)`: the dual supremum over `{y : H | f⋆(A⋆ y) ≠ ⊤ ∧ g⋆(-y) ≠ ⊤}` never exceeds
`⨅ x : E, (f x + g (A x))`. -/
theorem weak_fenchel_duality (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : G →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (A : E →ₗ[ℝ] G) (Astar : H →ₗ[ℝ] F) (hadj : ∀ x y, B x (Astar y) = C (A x) y)
    {f : E → EReal} {g : G → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥) :
    sSup ((fun y : H ↦ -fenchelConjugate B f (Astar y) - fenchelConjugate C g (-y)) ''
      {y : H | fenchelConjugate B f (Astar y) ≠ ⊤ ∧ fenchelConjugate C g (-y) ≠ ⊤}) ≤
        ⨅ x : E, (f x + g (A x)) := by
  refine sSup_le ?_; rintro _ ⟨y, ⟨hyf, hyg⟩, rfl⟩
  exact weak_fenchel_duality_le_iInf B C A Astar hadj hf_bot hg_bot hyf hyg

/-- **Primal–dual Kuhn–Tucker subdifferential optimality characterization.** Under `∀ x, f x ≠ ⊥`
and `∀ w, g w ≠ ⊥`, `(x̄, ȳ)` is primal-feasible, dual-feasible, and has zero Fenchel duality gap
if and only if `Astar ȳ ∈ ∂_B f(x̄)` and `-ȳ ∈ ∂_C g(A x̄)`. -/
theorem kuhn_tucker_fenchel_iff (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : G →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (A : E →ₗ[ℝ] G) (Astar : H →ₗ[ℝ] F) (hadj : ∀ x y, B x (Astar y) = C (A x) y)
    {f : E → EReal} {g : G → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (x : E) (y : H) :
    (f x ≠ ⊤ ∧ g (A x) ≠ ⊤ ∧ fenchelConjugate B f (Astar y) ≠ ⊤ ∧
        fenchelConjugate C g (-y) ≠ ⊤ ∧
        f x + g (A x) = -fenchelConjugate B f (Astar y) - fenchelConjugate C g (-y)) ↔
      Astar y ∈ subdifferential B f x ∧ -y ∈ subdifferential C g (A x) := by
  constructor
  · rintro ⟨hfx, hgAx, hyf, hyg, hgap⟩
    have hfb := fenchelConjugate_ne_bot B hfx (Astar y)
    have hgb := fenchelConjugate_ne_bot C hgAx (-y)
    have hfy1 := le_toReal_add_toReal_fenchelConjugate B hfx hyf
    have hfy2 := le_toReal_add_toReal_fenchelConjugate C hgAx hyg
    rw [map_neg, ← hadj x y] at hfy2
    rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_toReal hgAx (hg_bot (A x)),
      ← EReal.coe_toReal hyf hfb, ← EReal.coe_toReal hyg hgb] at hgap
    norm_cast at hgap
    rw [mem_subdifferential_iff_add_fenchelConjugate_eq,
      mem_subdifferential_iff_add_fenchelConjugate_eq,
      ← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_toReal hgAx (hg_bot (A x)),
      ← EReal.coe_toReal hyf hfb, ← EReal.coe_toReal hyg hgb]
    norm_cast
    rw [map_neg, ← hadj x y]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hsub_f, hsub_g⟩
    have hfx := ne_top_of_mem_subdifferential B hsub_f
    have hgAx := ne_top_of_mem_subdifferential C hsub_g
    have hyf := fenchelConjugate_ne_top_of_mem_subdifferential B hsub_f
    have hyg := fenchelConjugate_ne_top_of_mem_subdifferential C hsub_g
    have hr1 := toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential B hsub_f
    have hr2 := toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential C hsub_g
    rw [map_neg, ← hadj x y] at hr2; refine ⟨hfx, hgAx, hyf, hyg, ?_⟩
    rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_toReal hgAx (hg_bot (A x)),
      ← EReal.coe_toReal hyf (fenchelConjugate_ne_bot B hfx (Astar y)),
      ← EReal.coe_toReal hyg (fenchelConjugate_ne_bot C hgAx (-y)),
      ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; linarith

/-- Any Kuhn–Tucker pair `(x̄, ȳ)` satisfying `Astar ȳ ∈ ∂_B f(x̄)` and `-ȳ ∈ ∂_C g(A x̄)`
attains both the primal infimum over `E` and the dual supremum over the dual-feasible domain. -/
theorem isGreatest_and_eq_iInf_of_mem_subdifferential (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (C : G →ₗ[ℝ] H →ₗ[ℝ] ℝ) (A : E →ₗ[ℝ] G) (Astar : H →ₗ[ℝ] F)
    (hadj : ∀ x y, B x (Astar y) = C (A x) y) {f : E → EReal} {g : G → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥) {x : E} {y : H}
    (hsub_f : Astar y ∈ subdifferential B f x) (hsub_g : -y ∈ subdifferential C g (A x)) :
    f x + g (A x) = (⨅ z : E, (f z + g (A z))) ∧
      IsGreatest ((fun w : H ↦ -fenchelConjugate B f (Astar w) - fenchelConjugate C g (-w)) ''
        {w : H | fenchelConjugate B f (Astar w) ≠ ⊤ ∧ fenchelConjugate C g (-w) ≠ ⊤})
        (f x + g (A x)) := by
  obtain ⟨_, _, hyf, hyg, hgap⟩ :=
    (kuhn_tucker_fenchel_iff B C A Astar hadj hf_bot hg_bot x y).2 ⟨hsub_f, hsub_g⟩
  have hprimal : f x + g (A x) = ⨅ z : E, (f z + g (A z)) :=
    le_antisymm (hgap ▸ weak_fenchel_duality_le_iInf B C A Astar hadj hf_bot hg_bot hyf hyg)
      (iInf_le (fun z ↦ f z + g (A z)) x)
  refine ⟨hprimal, ⟨y, ⟨hyf, hyg⟩, hgap.symm⟩, ?_⟩
  rintro _ ⟨w, ⟨hwf, hwg⟩, rfl⟩
  exact hprimal ▸ weak_fenchel_duality_le_iInf B C A Astar hadj hf_bot hg_bot hwf hwg

/-- Unconditional inequality `(f + g)⋆ ≤ f⋆ □ g⋆` on any real dual pair `(E, F, B)` whenever there
exists `x₀ : E` with `f x₀ ≠ ⊤` and `g x₀ ≠ ⊤` and neither `f` nor `g` takes `⊥`. -/
theorem fenchelConjugate_add_le_infimalConv (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f g : E → EReal}
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥) (hdom : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤) :
    fenchelConjugate B (f + g) ≤ infimalConv (fenchelConjugate B f) (fenchelConjugate B g) := by
  obtain ⟨x₀, hfx₀, hgx₀⟩ := hdom
  intro ℓ; refine le_infimalConv_iff.2 fun η ↦ fenchelConjugate_le B fun z ↦ ?_
  have hfb := fenchelConjugate_ne_bot B hfx₀ η
  have hgb := fenchelConjugate_ne_bot B hgx₀ (ℓ - η)
  rcases eq_or_ne (f z) ⊤ with hfz | hfz
  · simp [Pi.add_apply, hfz, EReal.top_add_of_ne_bot (hg_bot z), EReal.sub_top]
  rcases eq_or_ne (g z) ⊤ with hgz | hgz
  · simp [Pi.add_apply, hgz, EReal.add_top_of_ne_bot (hf_bot z), EReal.sub_top]
  rcases eq_or_ne (fenchelConjugate B f η) ⊤ with hfη | hfη
  · rw [hfη, EReal.top_add_of_ne_bot hgb]; exact le_top
  rcases eq_or_ne (fenchelConjugate B g (ℓ - η)) ⊤ with hgη | hgη
  · rw [hgη, EReal.add_top_of_ne_bot hfb]; exact le_top
  have hfy1 := le_toReal_add_toReal_fenchelConjugate B hfz hfη
  have hfy2 := le_toReal_add_toReal_fenchelConjugate B hgz hgη
  have hlin : B z ℓ = B z η + B z (ℓ - η) := by rw [← map_add, add_sub_cancel]
  rw [Pi.add_apply, ← EReal.coe_toReal hfz (hf_bot z), ← EReal.coe_toReal hgz (hg_bot z),
    ← EReal.coe_toReal hfη hfb, ← EReal.coe_toReal hgη hgb,
    ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- **Unconditional subdifferential sum inclusion** on an arbitrary real dual pair `(E, F, B)`:
`∂_B f(x) + ∂_B g(x) ⊆ ∂_B (f + g)(x)` for all extended-real functions `f, g : E → EReal`. -/
theorem subdifferential_add_subset (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f g : E → EReal) (x : E) :
    subdifferential B f x + subdifferential B g x ⊆ subdifferential B (f + g) x := by
  rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩; rw [mem_subdifferential_iff]
  refine ⟨?_, EReal.add_ne_top (ne_top_of_mem_subdifferential B hy₁)
      (ne_top_of_mem_subdifferential B hy₂), fun x' ↦ ?_⟩
  · rw [Pi.add_apply, EReal.add_ne_bot_iff]
    exact ⟨apply_ne_bot_of_mem_subdifferential B hy₁ x, apply_ne_bot_of_mem_subdifferential B hy₂ x⟩
  · change (f x + g x) + (B (x' - x) (y₁ + y₂) : EReal) ≤ f x' + g x'
    rw [map_add, EReal.coe_add, add_add_add_comm]
    exact add_le_add (add_le_of_mem_subdifferential B hy₁ x')
      (add_le_of_mem_subdifferential B hy₂ x')

/-- **Unconditional adjoint composition inclusion** on paired real vector spaces `(E, F, B)` and
`(G, H, C)` linked by `∀ x y, B x (Astar y) = C (A x) y`:
`Astar '' ∂_C g(A x) ⊆ ∂_B (g ∘ A)(x)` for every `g : G → EReal` and `x : E`. -/
theorem image_subdifferential_comp_subset (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : G →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (A : E →ₗ[ℝ] G) (Astar : H →ₗ[ℝ] F) (hadj : ∀ x y, B x (Astar y) = C (A x) y)
    (g : G → EReal) (x : E) :
    Astar '' subdifferential C g (A x) ⊆ subdifferential B (fun z ↦ g (A z)) x := by
  rintro _ ⟨y, hy, rfl⟩; rw [mem_subdifferential_iff] at hy ⊢
  exact ⟨hy.1, hy.2.1, fun x' ↦ by rw [hadj (x' - x) y, map_sub]; exact hy.2.2 (A x')⟩
end WeakDualityAndKuhnTucker
/-! ### Strong Fenchel–Rockafellar duality and Moreau–Rockafellar calculus on TVS -/
section TopologicalVectorSpaces

variable {E G : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace G] [AddCommGroup G] [Module ℝ G]

/-- Subtracting a continuous linear functional preserves convexity of the real epigraph of an
extended-real function `f : E → EReal`. -/
theorem convex_epigraph_sub_dual_iff (f : E → EReal) (ℓ : StrongDual ℝ E) :
    Convex ℝ {p : E × ℝ | f p.1 - (ℓ p.1 : EReal) ≤ p.2} ↔
      Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
  have heq : {p : E × ℝ | f p.1 - (ℓ p.1 : EReal) ≤ p.2} =
      {p : E × ℝ | f p.1 + (((topDualPairing ℝ E).flip p.1 (-ℓ) + (0 : ℝ) : ℝ) : EReal) ≤ p.2} := by
    ext p; simp [LinearMap.flip_apply, topDualPairing_apply, sub_eq_add_neg]
  exact heq ▸ convex_epigraph_add_affine_iff (topDualPairing ℝ E).flip (-ℓ) 0

/-- Subtracting a continuous linear functional `ℓ` shifts `∂f(x)` by `ℓ`. -/
theorem mem_subdifferential_sub_dual_iff {f : E → EReal} {x : E} {ℓ η : StrongDual ℝ E} :
    η ∈ subdifferential (topDualPairing ℝ E).flip (fun z ↦ f z - (ℓ z : EReal)) x ↔
      η + ℓ ∈ subdifferential (topDualPairing ℝ E).flip f x := by
  have heq : (fun z : E ↦ f z - (ℓ z : EReal)) =
      fun z : E ↦ f z + (((topDualPairing ℝ E).flip z (-ℓ) + (0 : ℝ) : ℝ) : EReal) := by
    ext z; simp [LinearMap.flip_apply, topDualPairing_apply, sub_eq_add_neg]
  rw [heq, mem_subdifferential_add_affine_iff, sub_neg_eq_add]

/-- **Strong Fenchel–Rockafellar duality theorem on real topological vector spaces.** Let `E` and
`G` be real topological vector spaces (`[IsTopologicalAddGroup G]` and `[ContinuousSMul ℝ G]`, with
no local-convexity assumption), and let `A : E →L[ℝ] G`. Suppose `f : E → EReal` and `g : G → EReal`
have convex real epigraphs, never take `⊥`, satisfy Rockafellar's qualification at some `x₀ : E`
(`f x₀ ≠ ⊤`, `g (A x₀) ≠ ⊤`, and `g` is bounded above on a neighborhood of `A x₀`), and have
`(⨅ x : E, (f x + g (A x))) ≠ ⊥`. Then the primal infimum is finite (`≠ ⊤`), and some
`ψ : StrongDual ℝ G` attains zero duality gap and maximizes the dual objective. -/
theorem fenchel_rockafellar_duality [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    (A : E →L[ℝ] G) {f : E → EReal} {g : G → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : G × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g (A x₀) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 (A x₀), g w ≤ M)
    (hμ_bot : (⨅ x : E, (f x + g (A x))) ≠ ⊥) :
    (⨅ x : E, (f x + g (A x))) ≠ ⊤ ∧
      (∃ ψ : StrongDual ℝ G, fenchelConjugate (topDualPairing ℝ E).flip f (ψ.comp A) ≠ ⊤ ∧
        fenchelConjugate (topDualPairing ℝ G).flip g (-ψ) ≠ ⊤ ∧
        (⨅ x : E, (f x + g (A x))) = -fenchelConjugate (topDualPairing ℝ E).flip f (ψ.comp A) -
          fenchelConjugate (topDualPairing ℝ G).flip g (-ψ)) ∧
      IsGreatest ((fun ψ : StrongDual ℝ G ↦
        -fenchelConjugate (topDualPairing ℝ E).flip f (ψ.comp A) -
          fenchelConjugate (topDualPairing ℝ G).flip g (-ψ)) ''
        {ψ : StrongDual ℝ G | fenchelConjugate (topDualPairing ℝ E).flip f (ψ.comp A) ≠ ⊤ ∧
          fenchelConjugate (topDualPairing ℝ G).flip g (-ψ) ≠ ⊤}) (⨅ x : E, (f x + g (A x))) := by
  obtain ⟨x₀, hfx₀, hgAx₀, M, hM⟩ := hqual
  set μE := ⨅ x : E, (f x + g (A x))
  have hμ_top : μE ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.add_ne_top hfx₀ hgAx₀) (iInf_le (fun x ↦ f x + g (A x)) x₀)
  set μ := μE.toReal
  have hμ_coe : (μ : EReal) = μE := EReal.coe_toReal hμ_top hμ_bot
  let U : Set (G × ℝ) := strictEpigraph g
  let L : E × ℝ →ₗ[ℝ] G × ℝ :=
    (A.toLinearMap.comp (LinearMap.fst ℝ E ℝ)).prod (-(LinearMap.snd ℝ E ℝ))
  let V : Set (G × ℝ) := ((0 : G), μ) +ᵥ (L '' {p : E × ℝ | f p.1 ≤ p.2})
  have hmem_V {x : E} {s : ℝ} (hxs : f x ≤ s) : (A x, μ - s) ∈ V :=
    ⟨(A x, -s), ⟨(x, s), hxs, rfl⟩, by ext <;> simp [sub_eq_add_neg]⟩
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]; rintro ⟨w, r⟩ hU ⟨_, ⟨⟨x, s⟩, hxs, rfl⟩, heq⟩
    rw [mem_strictEpigraph_iff] at hU; dsimp only at hU
    have heq1 : A x = w := by simpa [L] using congrArg Prod.fst heq
    have heq2 : μ - s = r := by simpa [L, sub_eq_add_neg] using congrArg Prod.snd heq
    subst heq1 heq2
    have hfx_top := ne_top_of_le_ne_top (EReal.coe_ne_top s) hxs
    have hgAx_top := ne_top_of_le_ne_top (EReal.coe_ne_top _) hU.le
    have hfx_le : (f x).toReal ≤ s := by
      simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hxs (hf_bot x) (EReal.coe_ne_top s)
    have hgAx_lt : (g (A x)).toReal < μ - s := by
      rwa [← EReal.coe_toReal hgAx_top (hg_bot (A x)), EReal.coe_lt_coe_iff] at hU
    have hsum : f x + g (A x) < (μ : EReal) := by
      rw [← EReal.coe_toReal hfx_top (hf_bot x), ← EReal.coe_toReal hgAx_top (hg_bot (A x)),
        ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    have hle : (μ : EReal) ≤ f x + g (A x) := by
      rw [hμ_coe]; exact iInf_le (fun z ↦ f z + g (A z)) x
    exact (hle.trans_lt hsum).false
  obtain ⟨W, hW_sub, hW_open, hx₀W⟩ := mem_nhds_iff.1 hM
  have hopen_sub : W ×ˢ Ioi (M + 1) ⊆ U := by
    rintro ⟨w, r⟩ ⟨hwW, hr⟩; rw [mem_strictEpigraph_iff]; dsimp only; rw [mem_Ioi] at hr
    exact (hW_sub hwW).trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  have hint_mem : (A x₀, M + 2) ∈ interior U :=
    mem_interior.2 ⟨W ×ˢ Ioi (M + 1), hopen_sub, hW_open.prod isOpen_Ioi, hx₀W, by simp⟩
  obtain ⟨Φ, γ, hΦ_ne, hΦ_U, hΦ_V⟩ := geometric_hahn_banach_of_nonempty_interior
    (convex_strictEpigraph_iff.2 hg) ((hf.linear_image L).vadd _)
    (disjoint_of_subset_left interior_subset hdisj) ⟨_, hint_mem⟩
    ⟨(A x₀, μ - (f x₀).toReal), hmem_V (EReal.le_coe_toReal hfx₀)⟩
  set η₀ : StrongDual ℝ G := Φ.comp (ContinuousLinearMap.inl ℝ G ℝ); set α : ℝ := Φ (0, 1)
  have hΦ_decomp (w : G) (r : ℝ) : Φ (w, r) = η₀ w + α * r := by
    conv_lhs => rw [show ((w, r) : G × ℝ) = (w, 0) + r • ((0 : G), (1 : ℝ)) by simp]
    rw [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]; ring
  have hα_neg : α < 0 := by
    have hα_nonpos : α ≤ 0 := by
      by_contra hα_pos; push Not at hα_pos
      set r₀ := max ((g (A x₀)).toReal + 1) ((γ - η₀ (A x₀) + 1) / α)
      have hr₀_mem : (A x₀, r₀) ∈ U := by
        rw [mem_strictEpigraph_iff]; dsimp only
        rw [← EReal.coe_toReal hgAx₀ (hg_bot (A x₀)), EReal.coe_lt_coe_iff]
        exact (lt_add_one _).trans_le (le_max_left _ _)
      have hU_r₀ := hΦ_U (A x₀, r₀) hr₀_mem; rw [hΦ_decomp] at hU_r₀
      have hmul : γ - η₀ (A x₀) + 1 ≤ α * r₀ :=
        (div_le_iff₀ hα_pos).1 (le_max_right _ _) |> fun h ↦ by rwa [mul_comm] at h
      linarith
    rcases lt_or_eq_of_le hα_nonpos with hlt | hα0
    · exact hlt
    · exfalso
      have hη₀_ne : η₀ ≠ 0 := fun h0 ↦ hΦ_ne <| ContinuousLinearMap.ext fun p ↦ by
        rw [← Prod.eta p, hΦ_decomp, h0, hα0]; simp
      obtain ⟨v, hv_ne⟩ : ∃ v : G, η₀ v ≠ 0 := by
        by_contra hall; push Not at hall; exact hη₀_ne (ContinuousLinearMap.ext hall)
      set u : G := if 0 < η₀ v then v else -v
      have hu_pos : 0 < η₀ u := by
        by_cases h : 0 < η₀ v
        · simp [u, h]
        · have hlt : η₀ v < 0 := lt_of_le_of_ne (not_lt.1 h) hv_ne; simp [u, h]; linarith
      have hcont : Continuous (fun t : ℝ ↦ A x₀ + t • u) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hev : ∀ᶠ t : ℝ in 𝓝 0, A x₀ + t • u ∈ W :=
        (by simpa using hcont.tendsto 0 : Tendsto (fun t : ℝ ↦ A x₀ + t • u) (𝓝 0) (𝓝 (A x₀)))
          |>.eventually (hW_open.mem_nhds hx₀W)
      obtain ⟨δ, hδ_pos, hδW⟩ := Metric.eventually_nhds_iff.1 hev
      have ht_mem : A x₀ + (δ / 2) • u ∈ W := hδW (y := δ / 2) (by
        rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hδ_pos)]; linarith)
      have h1 := hΦ_U (A x₀ + (δ / 2) • u, M + 2) (hopen_sub ⟨ht_mem, by simp⟩)
      have h2 := hΦ_V (A x₀, μ - (f x₀).toReal) (hmem_V (EReal.le_coe_toReal hfx₀))
      rw [hΦ_decomp, hα0] at h1 h2
      simp only [zero_mul, add_zero, map_add, map_smul, smul_eq_mul] at h1 h2
      nlinarith [half_pos hδ_pos]
  have hnegα_pos : 0 < -α := neg_pos.2 hα_neg
  set ψ₀ : StrongDual ℝ G := (-α)⁻¹ • η₀; set c : ℝ := (-α)⁻¹ * γ; set ψ : StrongDual ℝ G := -ψ₀
  have hg_conj_le : fenchelConjugate (topDualPairing ℝ G).flip g (-ψ) ≤ (c : EReal) := by
    rw [show -ψ = ψ₀ from neg_neg ψ₀]; refine fenchelConjugate_le _ fun w ↦ ?_
    simp only [LinearMap.flip_apply, topDualPairing_apply]
    rcases eq_or_ne (g w) ⊤ with hgw | hgw
    · rw [hgw, EReal.sub_top]; exact bot_le
    · set rw_val := (g w).toReal
      have hgw_real : g w = (rw_val : EReal) := (EReal.coe_toReal hgw (hg_bot w)).symm
      rw [hgw_real, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hUw : (w, rw_val + ε) ∈ U := by
        rw [mem_strictEpigraph_iff]; dsimp only; rw [hgw_real, EReal.coe_lt_coe_iff]; linarith
      have hsep := hΦ_U _ hUw; rw [hΦ_decomp] at hsep
      have hdiv := mul_le_mul_of_nonneg_left hsep (inv_nonneg.2 hnegα_pos.le)
      have hsimp : (-α)⁻¹ * (η₀ w + α * (rw_val + ε)) = ψ₀ w - rw_val - ε := by
        simp only [ψ₀, smul_apply, smul_eq_mul]; field_simp [hα_neg.ne]; ring
      linarith
  have hf_conj_le : fenchelConjugate (topDualPairing ℝ E).flip f (ψ.comp A) ≤
      ((-μ - c : ℝ) : EReal) := by
    refine fenchelConjugate_le _ fun x ↦ ?_
    simp only [LinearMap.flip_apply, topDualPairing_apply, ContinuousLinearMap.comp_apply,
      ψ, neg_apply]
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [hfx, EReal.sub_top]; exact bot_le
    · set rx_val := (f x).toReal
      have hfx_real : f x = (rx_val : EReal) := (EReal.coe_toReal hfx (hf_bot x)).symm
      rw [hfx_real, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hsep := hΦ_V _ (hmem_V (EReal.le_coe_toReal hfx)); rw [hΦ_decomp] at hsep
      have hdiv := mul_le_mul_of_nonneg_left hsep (inv_nonneg.2 hnegα_pos.le)
      have hsimp : (-α)⁻¹ * (η₀ (A x) + α * (μ - rx_val)) = ψ₀ (A x) - μ + rx_val := by
        simp only [ψ₀, smul_apply, smul_eq_mul]; field_simp [hα_neg.ne]; ring
      linarith
  have hf_ne_top := ne_top_of_le_ne_top (EReal.coe_ne_top _) hf_conj_le
  have hg_ne_top := ne_top_of_le_ne_top (EReal.coe_ne_top _) hg_conj_le
  have hf_ne_bot := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hfx₀ (ψ.comp A)
  have hg_ne_bot := fenchelConjugate_ne_bot (topDualPairing ℝ G).flip hgAx₀ (-ψ)
  have hadj_top (x : E) (φ : StrongDual ℝ G) :
      (topDualPairing ℝ E).flip x ((A.precomp ℝ).toLinearMap φ) =
        (topDualPairing ℝ G).flip (A.toLinearMap x) φ := rfl
  have hzero_gap : μE = -fenchelConjugate (topDualPairing ℝ E).flip f (ψ.comp A) -
      fenchelConjugate (topDualPairing ℝ G).flip g (-ψ) := by
    refine le_antisymm ?_
      (weak_fenchel_duality_le_iInf (topDualPairing ℝ E).flip (topDualPairing ℝ G).flip
        A.toLinearMap (A.precomp ℝ).toLinearMap hadj_top hf_bot hg_bot hf_ne_top hg_ne_top)
    have hfc := EReal.toReal_le_toReal hf_conj_le hf_ne_bot (EReal.coe_ne_top _)
    have hgc := EReal.toReal_le_toReal hg_conj_le hg_ne_bot (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hfc hgc
    rw [← hμ_coe, ← EReal.coe_toReal hf_ne_top hf_ne_bot, ← EReal.coe_toReal hg_ne_top hg_ne_bot,
      ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  refine ⟨hμ_top, ⟨ψ, hf_ne_top, hg_ne_top, hzero_gap⟩,
    ⟨ψ, ⟨hf_ne_top, hg_ne_top⟩, hzero_gap.symm⟩, ?_⟩
  rintro _ ⟨φ, ⟨hφf, hφg⟩, rfl⟩
  exact weak_fenchel_duality_le_iInf (topDualPairing ℝ E).flip (topDualPairing ℝ G).flip
    A.toLinearMap (A.precomp ℝ).toLinearMap hadj_top hf_bot hg_bot hφf hφg

/-- Identity specialization (`A = ContinuousLinearMap.id ℝ E`) of strong Fenchel duality. -/
theorem fenchel_rockafellar_duality_id [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f g : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M)
    (hμ_bot : (⨅ x : E, (f x + g x)) ≠ ⊥) :
    (⨅ x : E, (f x + g x)) ≠ ⊤ ∧
      (∃ ψ : StrongDual ℝ E, fenchelConjugate (topDualPairing ℝ E).flip f ψ ≠ ⊤ ∧
        fenchelConjugate (topDualPairing ℝ E).flip g (-ψ) ≠ ⊤ ∧
        (⨅ x : E, (f x + g x)) = -fenchelConjugate (topDualPairing ℝ E).flip f ψ -
          fenchelConjugate (topDualPairing ℝ E).flip g (-ψ)) ∧
      IsGreatest ((fun ψ : StrongDual ℝ E ↦
        -fenchelConjugate (topDualPairing ℝ E).flip f ψ -
          fenchelConjugate (topDualPairing ℝ E).flip g (-ψ)) ''
        {ψ : StrongDual ℝ E | fenchelConjugate (topDualPairing ℝ E).flip f ψ ≠ ⊤ ∧
          fenchelConjugate (topDualPairing ℝ E).flip g (-ψ) ≠ ⊤}) (⨅ x : E, (f x + g x)) := by
  simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_id] using
    fenchel_rockafellar_duality (ContinuousLinearMap.id ℝ E) hf hg hf_bot hg_bot
      (by simpa using hqual) hμ_bot

/-- **Moreau–Rockafellar subdifferential chain and sum rule** on real topological vector spaces:
under Rockafellar's interior local upper-boundedness qualification for `g` at `A x₀`,
`∂(z ↦ f z + g (A z))(x) = ∂f(x) + (ψ ↦ ψ ∘ A) '' ∂g(A x)` at every `x : E`. -/
theorem subdifferential_add_comp_eq [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    (A : E →L[ℝ] G) {f : E → EReal} {g : G → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : G × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g (A x₀) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 (A x₀), g w ≤ M) (x : E) :
    subdifferential (topDualPairing ℝ E).flip (fun z ↦ f z + g (A z)) x =
      subdifferential (topDualPairing ℝ E).flip f x +
        (fun ψ : StrongDual ℝ G ↦ ψ.comp A) ''
          subdifferential (topDualPairing ℝ G).flip g (A x) := by
  have hadj (z : E) (ψ : StrongDual ℝ G) :
      (topDualPairing ℝ E).flip z ((A.precomp ℝ).toLinearMap ψ) =
        (topDualPairing ℝ G).flip (A.toLinearMap z) ψ := rfl
  refine Subset.antisymm (fun ℓ hℓ ↦ ?_) ?_
  · have hsum_top : f x + g (A x) ≠ ⊤ :=
      ne_top_of_mem_subdifferential (topDualPairing ℝ E).flip (f := fun z ↦ f z + g (A z)) hℓ
    have hfx_top : f x ≠ ⊤ := fun ht ↦ hsum_top (ht ▸ EReal.top_add_of_ne_bot (hg_bot (A x)))
    have hgAx_top : g (A x) ≠ ⊤ := fun ht ↦ hsum_top (ht ▸ EReal.add_top_of_ne_bot (hf_bot x))
    let ft : E → EReal := fun z ↦ f z - (ℓ z : EReal)
    have hft_bot (z : E) : ft z ≠ ⊥ := by
      dsimp only [ft]; rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.add_ne_bot_iff]
      exact ⟨hf_bot z, EReal.coe_ne_bot _⟩
    obtain ⟨x₀, hfx₀, hgAx₀, M, hM⟩ := hqual
    have hmin (z : E) : ft x + g (A x) ≤ ft z + g (A z) := by
      rcases eq_or_ne (f z) ⊤ with hfz | hfz
      · simp [ft, hfz, EReal.top_add_of_ne_bot (hg_bot (A z))]
      rcases eq_or_ne (g (A z)) ⊤ with hgAz | hgAz
      · simp [hgAz, EReal.add_top_of_ne_bot (hft_bot z)]
      have hsub : (f x + g (A x)) + (ℓ (z - x) : EReal) ≤ f z + g (A z) :=
        add_le_of_mem_subdifferential (topDualPairing ℝ E).flip (f := fun w ↦ f w + g (A w)) hℓ z
      rw [map_sub] at hsub
      change (f x - (ℓ x : EReal)) + g (A x) ≤ (f z - (ℓ z : EReal)) + g (A z)
      rw [← EReal.coe_toReal hfx_top (hf_bot x), ← EReal.coe_toReal hgAx_top (hg_bot (A x)),
        ← EReal.coe_toReal hfz (hf_bot z), ← EReal.coe_toReal hgAz (hg_bot (A z))] at hsub ⊢
      norm_cast at hsub ⊢; linarith
    have hinf_eq : (⨅ z : E, (ft z + g (A z))) = ft x + g (A x) :=
      le_antisymm (iInf_le (fun z ↦ ft z + g (A z)) x) (le_iInf hmin)
    have hμ_bot : (⨅ z : E, (ft z + g (A z))) ≠ ⊥ := by
      rw [hinf_eq, ne_eq, EReal.add_eq_bot_iff]; push Not; exact ⟨hft_bot x, hg_bot (A x)⟩
    have hft_top {z : E} (hz : f z ≠ ⊤) : ft z ≠ ⊤ := by
      dsimp only [ft]; rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_top hz (EReal.coe_ne_top _)
    obtain ⟨_, ⟨ψ, hψ_ft, hψ_g, hgap⟩, -⟩ :=
      fenchel_rockafellar_duality A ((convex_epigraph_sub_dual_iff f ℓ).2 hf) hg hft_bot hg_bot
        ⟨x₀, hft_top hfx₀, hgAx₀, M, hM⟩ hμ_bot
    rw [hinf_eq] at hgap
    obtain ⟨hsub_ft, hsub_g⟩ :=
      (kuhn_tucker_fenchel_iff (topDualPairing ℝ E).flip (topDualPairing ℝ G).flip
        A.toLinearMap (A.precomp ℝ).toLinearMap hadj hft_bot hg_bot x ψ).1
        ⟨hft_top hfx_top, hgAx_top, hψ_ft, hψ_g, hgap⟩
    exact ⟨(ψ.comp A) + ℓ, mem_subdifferential_sub_dual_iff.1 hsub_ft,
      (-ψ).comp A, ⟨-ψ, hsub_g, rfl⟩, by ext v; simp⟩
  · refine Subset.trans ?_
      (subdifferential_add_subset (topDualPairing ℝ E).flip f (fun z ↦ g (A z)) x)
    exact add_subset_add Subset.rfl
      (image_subdifferential_comp_subset (topDualPairing ℝ E).flip (topDualPairing ℝ G).flip
        A.toLinearMap (A.precomp ℝ).toLinearMap hadj g x)

/-- **Moreau–Rockafellar subdifferential sum rule** on a real topological vector space `E`:
when `f, g : E → EReal` have convex real epigraphs, never take `⊥`, and satisfy Rockafellar's
qualification at some `x₀ : E`, `∂(f + g)(x) = ∂f(x) + ∂g(x)` for every `x : E`. -/
theorem subdifferential_add_eq [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f g : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M) (x : E) :
    subdifferential (topDualPairing ℝ E).flip (f + g) x =
      subdifferential (topDualPairing ℝ E).flip f x +
        subdifferential (topDualPairing ℝ E).flip g x := by
  have h := subdifferential_add_comp_eq (ContinuousLinearMap.id ℝ E) hf hg hf_bot hg_bot
    (by simpa using hqual) x
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_id, Set.image_id'] at h; exact h

/-- **Moreau–Rockafellar sum rule for a finite convex summand continuous at a domain point.** If
`f : E → EReal` has convex real epigraph, never takes `⊥`, and `f x₀ ≠ ⊤` at `x₀ : E` where
`u : E → ℝ` (`ConvexOn ℝ Set.univ u`) is continuous (`ContinuousAt u x₀`), then
`∂(z ↦ f z + u z)(x) = ∂f(x) + ∂(z ↦ u z)(x)` for every `x : E`. -/
theorem subdifferential_add_coe_of_continuousAt [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : E → EReal} {u : E → ℝ} {x₀ : E}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hf_bot : ∀ z, f z ≠ ⊥) (hfx₀ : f x₀ ≠ ⊤)
    (hu_conv : ConvexOn ℝ univ u) (hu_cont : ContinuousAt u x₀) (x : E) :
    subdifferential (topDualPairing ℝ E).flip (fun z ↦ f z + (u z : EReal)) x =
      subdifferential (topDualPairing ℝ E).flip f x +
        subdifferential (topDualPairing ℝ E).flip (fun z ↦ (u z : EReal)) x := by
  have hg_conv : Convex ℝ {q : E × ℝ | (u q.1 : EReal) ≤ q.2} := by
    simpa using convexOn_iff_convex_epigraph_ite.1 hu_conv
  have hqual : ∃ z₀ : E, f z₀ ≠ ⊤ ∧ (u z₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (u w : EReal) ≤ M :=
    ⟨x₀, hfx₀, EReal.coe_ne_top (u x₀), u x₀ + 1,
      (hu_cont.eventually (isOpen_Iio.mem_nhds (lt_add_one (u x₀)))).mono fun _ hw ↦
        EReal.coe_le_coe_iff.2 hw.le⟩
  exact subdifferential_add_eq (f := f) (g := fun z ↦ (u z : EReal)) hf hg_conv hf_bot
    (fun z ↦ EReal.coe_ne_bot (u z)) hqual x

/-- **Moreau–Rockafellar sum rule for a proper convex functional and a globally continuous convex
real function** (such as a scaled norm penalty `z ↦ (ε / λ) * ‖z - x★‖`): for every proper
`f : E → EReal` with convex real epigraph and every continuous `u : E → ℝ` convex on `Set.univ`,
`∂(z ↦ f z + u z)(x) = ∂f(x) + ∂(z ↦ u z)(x)` at all `x : E`. -/
theorem subdifferential_add_coe_of_continuous [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : E → EReal} {u : E → ℝ} (hf_prop : IsProper f)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hu_conv : ConvexOn ℝ univ u) (hu_cont : Continuous u) (x : E) :
    subdifferential (topDualPairing ℝ E).flip (fun z ↦ f z + (u z : EReal)) x =
      subdifferential (topDualPairing ℝ E).flip f x +
        subdifferential (topDualPairing ℝ E).flip (fun z ↦ (u z : EReal)) x :=
  let ⟨_, hfx₀⟩ := hf_prop.exists_ne_top
  subdifferential_add_coe_of_continuousAt hf hf_prop.ne_bot hfx₀ hu_conv hu_cont.continuousAt x

/-- **Exact infimal convolution attainment for `(f + g)⋆` under Rockafellar's qualification**:
at every `ℓ : StrongDual ℝ E` with `(f + g)⋆(ℓ) ≠ ⊤`, there exists `η : StrongDual ℝ E` such that
`(f + g)⋆(ℓ) = f⋆(η) + g⋆(ℓ - η)` and `IsExactInfimalConvAt f⋆ g⋆ ℓ η`. -/
theorem exists_isExactInfimalConvAt_fenchelConjugate_add [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M)
    {ℓ : StrongDual ℝ E} (hℓ : fenchelConjugate (topDualPairing ℝ E).flip (f + g) ℓ ≠ ⊤) :
    ∃ η : StrongDual ℝ E,
      fenchelConjugate (topDualPairing ℝ E).flip (f + g) ℓ =
        fenchelConjugate (topDualPairing ℝ E).flip f η +
          fenchelConjugate (topDualPairing ℝ E).flip g (ℓ - η) ∧
      IsExactInfimalConvAt (fenchelConjugate (topDualPairing ℝ E).flip f)
        (fenchelConjugate (topDualPairing ℝ E).flip g) ℓ η := by
  obtain ⟨x₀, hfx₀, hgx₀, M, hM⟩ := hqual
  have hfg_x₀ : (f + g) x₀ ≠ ⊤ := EReal.add_ne_top hfx₀ hgx₀
  have hℓ_bot := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hfg_x₀ ℓ
  let ft : E → EReal := fun z ↦ f z - (ℓ z : EReal)
  have hft_bot (z : E) : ft z ≠ ⊥ := by
    dsimp only [ft]; rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.add_ne_bot_iff]
    exact ⟨hf_bot z, EReal.coe_ne_bot _⟩
  have hinf_eq : (⨅ z : E, (ft z + g z)) =
      -fenchelConjugate (topDualPairing ℝ E).flip (f + g) ℓ := by
    have hneg : -(⨆ z, ((topDualPairing ℝ E).flip z ℓ : EReal) - (f + g) z) =
        ⨅ z, -(((topDualPairing ℝ E).flip z ℓ : EReal) - (f + g) z) :=
      OrderIso.map_iSup EReal.negOrderIso _
    rw [fenchelConjugate_apply, hneg]; refine iInf_congr fun z ↦ ?_
    simp only [ft, Pi.add_apply, LinearMap.flip_apply, topDualPairing_apply]
    rw [EReal.neg_coe_sub, EReal.sub_coe_add_eq_add_sub]
  have hμ_bot : (⨅ z : E, (ft z + g z)) ≠ ⊥ := by
    rw [hinf_eq, ne_eq, EReal.neg_eq_bot_iff]; exact hℓ
  have hft_x₀ : ft x₀ ≠ ⊤ := by
    dsimp only [ft]; rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_top hfx₀ (EReal.coe_ne_top _)
  obtain ⟨_, ⟨ψ, hψ_ft, hψ_g, hgap⟩, -⟩ :=
    fenchel_rockafellar_duality_id ((convex_epigraph_sub_dual_iff f ℓ).2 hf) hg hft_bot hg_bot
      ⟨x₀, hft_x₀, hgx₀, M, hM⟩ hμ_bot
  rw [hinf_eq, fenchelConjugate_sub_dual f ℓ ψ] at hgap
  rw [fenchelConjugate_sub_dual f ℓ ψ] at hψ_ft
  have hfb := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hfx₀ (ψ + ℓ)
  have hgb := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hgx₀ (-ψ)
  have hsum_eq : fenchelConjugate (topDualPairing ℝ E).flip (f + g) ℓ =
      fenchelConjugate (topDualPairing ℝ E).flip f (ψ + ℓ) +
        fenchelConjugate (topDualPairing ℝ E).flip g (ℓ - (ψ + ℓ)) := by
    rw [show ℓ - (ψ + ℓ) = -ψ by abel]
    rw [← EReal.coe_toReal hℓ hℓ_bot, ← EReal.coe_toReal hψ_ft hfb, ← EReal.coe_toReal hψ_g hgb]
      at hgap ⊢
    norm_cast at hgap ⊢; linarith
  have hle := fenchelConjugate_add_le_infimalConv (topDualPairing ℝ E).flip hf_bot hg_bot
    ⟨x₀, hfx₀, hgx₀⟩ ℓ
  have hge : infimalConv (fenchelConjugate (topDualPairing ℝ E).flip f)
      (fenchelConjugate (topDualPairing ℝ E).flip g) ℓ ≤
      fenchelConjugate (topDualPairing ℝ E).flip (f + g) ℓ :=
    hsum_eq ▸ infimalConv_le _ _ ℓ (ψ + ℓ)
  exact ⟨ψ + ℓ, hsum_eq,
    (isExactInfimalConvAt_def _ _ ℓ (ψ + ℓ)).2 ((le_antisymm hge hle).trans hsum_eq)⟩

/-- **Moreau–Rockafellar conjugate infimal convolution theorem**: under Rockafellar's interior
local upper-boundedness qualification on a real topological vector space `E`,
`(f + g)⋆ = f⋆ □ g⋆` everywhere on `StrongDual ℝ E`. -/
theorem fenchelConjugate_add_eq_infimalConv [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f g : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M) :
    fenchelConjugate (topDualPairing ℝ E).flip (f + g) =
      infimalConv (fenchelConjugate (topDualPairing ℝ E).flip f)
        (fenchelConjugate (topDualPairing ℝ E).flip g) := by
  obtain ⟨x₀, hfx₀, hgx₀, M, hM⟩ := hqual; ext ℓ
  have hle := fenchelConjugate_add_le_infimalConv (topDualPairing ℝ E).flip hf_bot hg_bot
    ⟨x₀, hfx₀, hgx₀⟩ ℓ
  rcases eq_or_ne (fenchelConjugate (topDualPairing ℝ E).flip (f + g) ℓ) ⊤ with htop | hne_top
  · exact le_antisymm hle (htop ▸ le_top)
  · obtain ⟨η, hsum, hexact⟩ := exists_isExactInfimalConvAt_fenchelConjugate_add hf hg
      hf_bot hg_bot ⟨x₀, hfx₀, hgx₀, M, hM⟩ hne_top
    exact hsum.trans ((isExactInfimalConvAt_def _ _ ℓ η).1 hexact).symm

/-- Attainment corollary: under Rockafellar's qualification, `f⋆ □ g⋆` is exact
(`IsExactInfimalConv`) at every `ℓ : StrongDual ℝ E` where `(f + g)⋆(ℓ) ≠ ⊤`. -/
theorem isExactInfimalConv_fenchelConjugate_add [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f g : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M)
    {ℓ : StrongDual ℝ E} (hℓ : fenchelConjugate (topDualPairing ℝ E).flip (f + g) ℓ ≠ ⊤) :
    IsExactInfimalConv (fenchelConjugate (topDualPairing ℝ E).flip f)
      (fenchelConjugate (topDualPairing ℝ E).flip g) ℓ :=
  let ⟨_, _, hex⟩ := exists_isExactInfimalConvAt_fenchelConjugate_add hf hg hf_bot hg_bot hqual hℓ
  hex.isExactInfimalConv
end TopologicalVectorSpaces
/-! ### Hilbert-space specializations (`innerₗ` and `ContinuousLinearMap.adjoint`) -/
section HilbertSpecializations

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Hilbert-space subdifferential translation** via `InnerProductSpace.toDual`: for a real
Hilbert space `H`, `InnerProductSpace.toDual ℝ H y ∈ ∂f(x)` for `(topDualPairing ℝ H).flip`
if and only if `y ∈ ∂f(x)` for `innerₗ H`. -/
theorem mem_subdifferential_topDualPairing_toDual_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {x y : H} :
    InnerProductSpace.toDual ℝ H y ∈ subdifferential (topDualPairing ℝ H).flip f x ↔
      y ∈ subdifferential (innerₗ H) f x := by
  simp [mem_subdifferential_iff, LinearMap.flip_apply, topDualPairing_apply,
    InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm]

/-- **Hilbert-space Fenchel–Rockafellar strong duality** for `innerₗ` and
`ContinuousLinearMap.adjoint`: if `f : H₁ → EReal` and `g : H₂ → EReal` have convex real epigraphs,
never take `⊥`, satisfy Rockafellar's qualification at `x₀ : H₁`, and have primal infimum `≠ ⊥`,
then `(⨅ x, (f x + g (A x))) ≠ ⊤` and some `y : H₂` attains zero duality gap and maximizes the
Hilbert dual objective `-f⋆(A† y) - g⋆(-y)`. -/
theorem fenchel_rockafellar_duality_innerₗ (A : H₁ →L[ℝ] H₂) {f : H₁ → EReal} {g : H₂ → EReal}
    (hf : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : H₁, f x₀ ≠ ⊤ ∧ g (A x₀) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 (A x₀), g w ≤ M)
    (hμ_bot : (⨅ x : H₁, (f x + g (A x))) ≠ ⊥) :
    (⨅ x : H₁, (f x + g (A x))) ≠ ⊤ ∧
      (∃ y : H₂, fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint A y) ≠ ⊤ ∧
        fenchelConjugate (innerₗ H₂) g (-y) ≠ ⊤ ∧
        (⨅ x : H₁, (f x + g (A x))) =
          -fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint A y) -
            fenchelConjugate (innerₗ H₂) g (-y)) ∧
      IsGreatest ((fun y : H₂ ↦
        -fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint A y) -
          fenchelConjugate (innerₗ H₂) g (-y)) ''
        {y : H₂ | fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint A y) ≠ ⊤ ∧
          fenchelConjugate (innerₗ H₂) g (-y) ≠ ⊤}) (⨅ x : H₁, (f x + g (A x))) := by
  obtain ⟨hμ_top, ⟨ψ, hψf, hψg, hgap⟩, -⟩ :=
    fenchel_rockafellar_duality A hf hg hf_bot hg_bot hqual hμ_bot
  set y : H₂ := (InnerProductSpace.toDual ℝ H₂).symm ψ
  have hψ_eq : ψ = InnerProductSpace.toDual ℝ H₂ y :=
    ((InnerProductSpace.toDual ℝ H₂).apply_symm_apply ψ).symm
  have hyf : fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint A y) ≠ ⊤ := by
    rwa [hψ_eq, toDual_comp_eq_adjoint A y, fenchelConjugate_topDualPairing_toDual] at hψf
  have hyg : fenchelConjugate (innerₗ H₂) g (-y) ≠ ⊤ := by
    rwa [hψ_eq, ← map_neg, fenchelConjugate_topDualPairing_toDual] at hψg
  have hgap_y : (⨅ x : H₁, (f x + g (A x))) =
      -fenchelConjugate (innerₗ H₁) f (ContinuousLinearMap.adjoint A y) -
        fenchelConjugate (innerₗ H₂) g (-y) := by
    rwa [hψ_eq, toDual_comp_eq_adjoint A y, ← map_neg, fenchelConjugate_topDualPairing_toDual,
      fenchelConjugate_topDualPairing_toDual] at hgap
  have hadj_inner (x : H₁) (z : H₂) : innerₗ H₁ x ((ContinuousLinearMap.adjoint A).toLinearMap z) =
      innerₗ H₂ (A.toLinearMap x) z := by
    simp [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  refine ⟨hμ_top, ⟨y, hyf, hyg, hgap_y⟩, ⟨y, ⟨hyf, hyg⟩, hgap_y.symm⟩, ?_⟩
  rintro _ ⟨z, ⟨hzf, hzg⟩, rfl⟩
  exact weak_fenchel_duality_le_iInf (innerₗ H₁) (innerₗ H₂) A.toLinearMap
    (ContinuousLinearMap.adjoint A).toLinearMap hadj_inner hf_bot hg_bot hzf hzg

/-- **Hilbert-space Moreau–Rockafellar chain rule** for `innerₗ` and `A.adjoint`. -/
theorem subdifferential_innerₗ_add_comp_eq (A : H₁ →L[ℝ] H₂) {f : H₁ → EReal} {g : H₂ → EReal}
    (hf : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : H₂ × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : H₁, f x₀ ≠ ⊤ ∧ g (A x₀) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 (A x₀), g w ≤ M) (x : H₁) :
    subdifferential (innerₗ H₁) (fun z ↦ f z + g (A z)) x =
      subdifferential (innerₗ H₁) f x +
        ContinuousLinearMap.adjoint A '' subdifferential (innerₗ H₂) g (A x) := by
  have htvs := subdifferential_add_comp_eq A hf hg hf_bot hg_bot hqual x
  ext w; rw [← mem_subdifferential_topDualPairing_toDual_iff, htvs, Set.mem_add, Set.mem_add]
  constructor
  · rintro ⟨ℓ₁, hℓ₁, _, ⟨ψ, hψ, rfl⟩, heq⟩
    set u := (InnerProductSpace.toDual ℝ H₁).symm ℓ₁
    set z := (InnerProductSpace.toDual ℝ H₂).symm ψ
    have hu : u ∈ subdifferential (innerₗ H₁) f x := by
      rw [← mem_subdifferential_topDualPairing_toDual_iff]; simpa [u] using hℓ₁
    have hz : z ∈ subdifferential (innerₗ H₂) g (A x) := by
      rw [← mem_subdifferential_topDualPairing_toDual_iff]; simpa [z] using hψ
    refine ⟨u, hu, ContinuousLinearMap.adjoint A z, ⟨z, hz, rfl⟩, ?_⟩
    apply (InnerProductSpace.toDual ℝ H₁).injective
    rw [map_add, ← toDual_comp_eq_adjoint A z]; simpa [u, z] using heq
  · rintro ⟨u, hu, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨InnerProductSpace.toDual ℝ H₁ u, mem_subdifferential_topDualPairing_toDual_iff.2 hu,
      (InnerProductSpace.toDual ℝ H₂ z).comp A,
      ⟨InnerProductSpace.toDual ℝ H₂ z, mem_subdifferential_topDualPairing_toDual_iff.2 hz, rfl⟩,
      by rw [toDual_comp_eq_adjoint A z, ← map_add]⟩

/-- **Hilbert-space Moreau–Rockafellar subdifferential sum rule** for `innerₗ H₁`: under
Rockafellar's qualification, `∂(f + g)(x) = ∂f(x) + ∂g(x)` in `H₁`. -/
theorem subdifferential_innerₗ_add_eq {f g : H₁ → EReal}
    (hf : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : H₁, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M) (x : H₁) :
    subdifferential (innerₗ H₁) (f + g) x =
      subdifferential (innerₗ H₁) f x + subdifferential (innerₗ H₁) g x := by
  have h := subdifferential_innerₗ_add_comp_eq (ContinuousLinearMap.id ℝ H₁) hf hg hf_bot hg_bot
    (by simpa using hqual) x
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.coe_id', Set.image_id] at h; exact h

/-- **Hilbert-space conjugate infimal convolution identity** for `innerₗ H₁`: under Rockafellar's
qualification, `(f + g)⋆ = f⋆ □ g⋆` on `H₁` and the infimal convolution is exact wherever
`fenchelConjugate (innerₗ H₁) (f + g) y ≠ ⊤`. -/
theorem fenchelConjugate_innerₗ_add_eq_infimalConv {f g : H₁ → EReal}
    (hf : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : H₁, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M) :
    fenchelConjugate (innerₗ H₁) (f + g) =
        infimalConv (fenchelConjugate (innerₗ H₁) f) (fenchelConjugate (innerₗ H₁) g) ∧
      ∀ y : H₁, fenchelConjugate (innerₗ H₁) (f + g) y ≠ ⊤ →
        IsExactInfimalConv (fenchelConjugate (innerₗ H₁) f)
          (fenchelConjugate (innerₗ H₁) g) y := by
  have htvs := fenchelConjugate_add_eq_infimalConv hf hg hf_bot hg_bot hqual
  have hconv_eq (y : H₁) :
      infimalConv (fenchelConjugate (topDualPairing ℝ H₁).flip f)
        (fenchelConjugate (topDualPairing ℝ H₁).flip g) (InnerProductSpace.toDual ℝ H₁ y) =
      infimalConv (fenchelConjugate (innerₗ H₁) f) (fenchelConjugate (innerₗ H₁) g) y := by
    rw [infimalConv_apply, infimalConv_apply,
      ← (InnerProductSpace.toDual ℝ H₁).toEquiv.iInf_comp]
    refine iInf_congr fun z ↦ ?_
    change fenchelConjugate (topDualPairing ℝ H₁).flip f (InnerProductSpace.toDual ℝ H₁ z) +
        fenchelConjugate (topDualPairing ℝ H₁).flip g
          (InnerProductSpace.toDual ℝ H₁ y - InnerProductSpace.toDual ℝ H₁ z) = _
    rw [← map_sub, fenchelConjugate_topDualPairing_toDual, fenchelConjugate_topDualPairing_toDual]
  refine ⟨funext fun y ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← fenchelConjugate_topDualPairing_toDual, htvs, hconv_eq]
  · rw [← fenchelConjugate_topDualPairing_toDual] at hy
    obtain ⟨η, hsum, -⟩ := exists_isExactInfimalConvAt_fenchelConjugate_add hf hg hf_bot hg_bot
      hqual hy
    set z := (InnerProductSpace.toDual ℝ H₁).symm η
    have hη : η = InnerProductSpace.toDual ℝ H₁ z :=
      ((InnerProductSpace.toDual ℝ H₁).apply_symm_apply η).symm
    exact isExactInfimalConv_iff.2 ⟨z, by
      rw [← hconv_eq, ← htvs, hsum, hη, ← map_sub, fenchelConjugate_topDualPairing_toDual,
        fenchelConjugate_topDualPairing_toDual]⟩
end HilbertSpecializations
/-! ### Failure of Moreau–Rockafellar without interior qualification -/
section QualificationCounterexample

/-- Boundary convex functional on `ℝ`: `negSqrtRay x = -√x` for `0 ≤ x` and `⊤` for `x < 0`. -/
def negSqrtRay (x : ℝ) : EReal := if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤

/-- Explicit piecewise defining formula for `TauCeti.negSqrtRay`. -/
theorem negSqrtRay_def (x : ℝ) :
    negSqrtRay x = if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤ := (rfl)

/-- For `0 ≤ x`, `TauCeti.negSqrtRay x` evaluates to `((-Real.sqrt x : ℝ) : EReal)`. -/
@[simp, grind =] theorem negSqrtRay_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    negSqrtRay x = ((-Real.sqrt x : ℝ) : EReal) := ite_eq_left hx

/-- For `x < 0`, `TauCeti.negSqrtRay x` evaluates to `⊤`. -/
@[simp, grind =] theorem negSqrtRay_of_neg {x : ℝ} (hx : x < 0) :
    negSqrtRay x = ⊤ := ite_eq_right (not_le.2 hx)

/-- Indicator functional of `(-∞, 0]` on `ℝ`: `0` for `x ≤ 0` and `⊤` for `0 < x`. -/
def nonposIndicator (x : ℝ) : EReal := if x ≤ 0 then (0 : EReal) else ⊤

/-- Explicit piecewise defining formula for `TauCeti.nonposIndicator`. -/
theorem nonposIndicator_def (x : ℝ) :
    nonposIndicator x = if x ≤ 0 then (0 : EReal) else ⊤ := (rfl)

/-- For `x ≤ 0`, `TauCeti.nonposIndicator x` evaluates to `0`. -/
@[simp, grind =] theorem nonposIndicator_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    nonposIndicator x = 0 := ite_eq_left hx

/-- For `0 < x`, `TauCeti.nonposIndicator x` evaluates to `⊤`. -/
@[simp, grind =] theorem nonposIndicator_of_pos {x : ℝ} (hx : 0 < x) :
    nonposIndicator x = ⊤ := ite_eq_right (not_le.2 hx)

/-- `negSqrtRay` is proper (`∀ x, negSqrtRay x ≠ ⊥` and `negSqrtRay 0 = 0 ≠ ⊤`). -/
theorem isProper_negSqrtRay : IsProper negSqrtRay :=
  isProper_ite (s := Ici (0 : ℝ)) ⟨0, le_rfl⟩ (fun x ↦ -Real.sqrt x)

/-- `nonposIndicator` is proper (`∀ x, nonposIndicator x ≠ ⊥` and `nonposIndicator 0 = 0 ≠ ⊤`). -/
theorem isProper_nonposIndicator : IsProper nonposIndicator :=
  isProper_ite (s := Iic (0 : ℝ)) ⟨0, le_rfl⟩ (fun _ ↦ 0)

/-- `negSqrtRay` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_negSqrtRay : LowerSemicontinuous negSqrtRay := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · simp [isClosed_univ]
  rcases eq_or_ne y ⊥ with rfl | hy_bot
  · have hemp : negSqrtRay ⁻¹' Iic ⊥ = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false, negSqrtRay_def]
      split_ifs <;> simp
    rw [hemp]; exact isClosed_empty
  lift y to ℝ using ⟨hy_top, hy_bot⟩
  have hpre : negSqrtRay ⁻¹' Iic (y : EReal) = Ici 0 ∩ {x : ℝ | -Real.sqrt x ≤ y} := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_Ici, mem_ofPred_eq, negSqrtRay_def]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, EReal.coe_le_coe_iff]; exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
    · simp [hx]
  exact hpre ▸ isClosed_Ici.inter (isClosed_le Real.continuous_sqrt.neg continuous_const)

/-- `nonposIndicator` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_nonposIndicator : LowerSemicontinuous nonposIndicator := by
  have heq : nonposIndicator = erealIndicator (Iic 0) := by
    ext x; simp [nonposIndicator_def, erealIndicator_def]
  exact heq ▸ lowerSemicontinuous_erealIndicator_iff.2 isClosed_Iic

/-- `negSqrtRay` has convex real epigraph in `ℝ × ℝ`. -/
theorem convex_epigraph_negSqrtRay : Convex ℝ {p : ℝ × ℝ | negSqrtRay p.1 ≤ p.2} := by
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ -Real.sqrt x) := by
    refine ⟨convex_Ici (0 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [mem_Ici, smul_eq_mul] at hx hy ⊢
    have hcomb := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have h1 := add_nonneg (mul_nonneg ha (Real.sqrt_nonneg x)) (mul_nonneg hb (Real.sqrt_nonneg y))
    have hsq : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 ≤ a * x + b * y := by
      have hdiff := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt x - Real.sqrt y))
      calc (a * Real.sqrt x + b * Real.sqrt y) ^ 2
          = (a + b) * (a * Real.sqrt x ^ 2 + b * Real.sqrt y ^ 2) -
              a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by ring
        _ ≤ 1 * (a * x + b * y) - 0 := by rw [hab, Real.sq_sqrt hx, Real.sq_sqrt hy]; linarith
        _ = a * x + b * y := by ring
    linarith [(Real.le_sqrt h1 hcomb).2 hsq]
  exact convexOn_iff_convex_epigraph_ite.1 hconv

/-- `nonposIndicator` has convex real epigraph in `ℝ × ℝ`. -/
theorem convex_epigraph_nonposIndicator : Convex ℝ {p : ℝ × ℝ | nonposIndicator p.1 ≤ p.2} := by
  have heq : nonposIndicator = erealIndicator (Iic 0) := by
    ext x; simp [nonposIndicator_def, erealIndicator_def]
  exact heq ▸ convex_epigraph_erealIndicator_iff.2 (convex_Iic 0)

/-- The effective domains of `negSqrtRay` and `nonposIndicator` intersect only at `0`. -/
theorem dom_negSqrtRay_inter_dom_nonposIndicator :
    {x : ℝ | negSqrtRay x ≠ ⊤} ∩ {x : ℝ | nonposIndicator x ≠ ⊤} = {0} := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, negSqrtRay_def, nonposIndicator_def,
    ne_eq, ite_eq_right_iff, EReal.coe_ne_top, imp_false, not_not, EReal.zero_ne_top]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- At the boundary point `0`, `negSqrtRay` has empty subdifferential (`∂f(0) = ∅`). -/
theorem subdifferential_negSqrtRay_zero :
    subdifferential (topDualPairing ℝ ℝ).flip negSqrtRay 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun ℓ hℓ ↦ ?_
  rw [mem_subdifferential_iff] at hℓ
  set s : ℝ := ℓ 1; set x : ℝ := (|s| + 1)⁻¹ ^ 2
  have hpos_den : 0 < |s| + 1 := by positivity
  have hx_pos : 0 < x := by positivity
  have hsub := hℓ.2.2 x
  rw [negSqrtRay_of_nonneg le_rfl, negSqrtRay_of_nonneg hx_pos.le] at hsub
  simp only [Real.sqrt_zero, neg_zero, EReal.coe_zero, zero_add, LinearMap.flip_apply,
    topDualPairing_apply, sub_zero] at hsub
  have hℓx : ℓ x = x * s := by
    conv_lhs => rw [show x = x • (1 : ℝ) by simp, map_smul, smul_eq_mul]
  rw [hℓx, EReal.coe_le_coe_iff, Real.sqrt_sq (inv_nonneg.2 hpos_den.le)] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub hpos_den.le
  have h1 : (|s| + 1) * (x * s) = (|s| + 1)⁻¹ * s := by simp only [x]; field_simp [hpos_den.ne']
  have h2 : (|s| + 1) * -(|s| + 1)⁻¹ = -1 := by field_simp [hpos_den.ne']
  have hle1 : (|s| + 1)⁻¹ * s ≤ -1 := by linarith
  have hmul2 := mul_le_mul_of_nonneg_left hle1 hpos_den.le
  have h3 : (|s| + 1) * ((|s| + 1)⁻¹ * s) = s := by field_simp [hpos_den.ne']
  linarith [neg_abs_le s]

/-- At `0`, `∂(nonposIndicator)(0) = {ℓ : StrongDual ℝ ℝ | 0 ≤ ℓ 1}`. -/
theorem subdifferential_nonposIndicator_zero :
    subdifferential (topDualPairing ℝ ℝ).flip nonposIndicator 0 =
      {ℓ : StrongDual ℝ ℝ | 0 ≤ ℓ 1} := by
  ext ℓ
  simp only [mem_subdifferential_iff, nonposIndicator_of_nonpos le_rfl, ne_eq, EReal.zero_ne_bot,
    not_false_eq_true, EReal.zero_ne_top, zero_add, LinearMap.flip_apply, topDualPairing_apply,
    sub_zero, mem_ofPred_eq, true_and]
  refine ⟨fun h ↦ ?_, fun hℓ x ↦ ?_⟩
  · have h1 := h (-1)
    rw [nonposIndicator_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), map_neg, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at h1; linarith
  · by_cases hx : x ≤ 0
    · rw [nonposIndicator_of_nonpos hx, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hx1 : ℓ x = x * ℓ 1 := by
        conv_lhs => rw [show x = x • (1 : ℝ) by simp, map_smul, smul_eq_mul]
      exact hx1 ▸ mul_nonpos_of_nonpos_of_nonneg hx hℓ
    · rw [nonposIndicator_of_pos (not_le.1 hx)]; exact le_top

/-- Since `negSqrtRay + nonposIndicator` is `0` at `0` and `⊤` elsewhere, `∂(f + g)(0) = univ`. -/
theorem subdifferential_negSqrtRay_add_nonposIndicator_zero :
    subdifferential (topDualPairing ℝ ℝ).flip (negSqrtRay + nonposIndicator) 0 = univ := by
  ext ℓ
  simp only [mem_univ, iff_true, mem_subdifferential_iff, Pi.add_apply,
    negSqrtRay_of_nonneg le_rfl, nonposIndicator_of_nonpos le_rfl, Real.sqrt_zero, neg_zero,
    EReal.coe_zero, add_zero, ne_eq, EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top,
    zero_add, LinearMap.flip_apply, topDualPairing_apply, sub_zero, true_and]
  intro x; rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [negSqrtRay_of_neg hx, nonposIndicator_of_nonpos hx.le, add_zero]; exact le_top
  · simp
  · rw [negSqrtRay_of_nonneg hx.le, nonposIndicator_of_pos hx,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-- **Qualification sharpness for the Moreau–Rockafellar sum rule**: `negSqrtRay` and
`nonposIndicator` are proper, lower semicontinuous, and convex on `ℝ`, yet
`∂(negSqrtRay)(0) + ∂(nonposIndicator)(0) = ∅ ⊂ ∂(negSqrtRay + nonposIndicator)(0) = Set.univ`. -/
theorem subdifferential_negSqrtRay_ssubset_add :
    IsProper negSqrtRay ∧ IsProper nonposIndicator ∧ LowerSemicontinuous negSqrtRay ∧
      LowerSemicontinuous nonposIndicator ∧ Convex ℝ {p : ℝ × ℝ | negSqrtRay p.1 ≤ p.2} ∧
      Convex ℝ {p : ℝ × ℝ | nonposIndicator p.1 ≤ p.2} ∧
      subdifferential (topDualPairing ℝ ℝ).flip negSqrtRay 0 +
          subdifferential (topDualPairing ℝ ℝ).flip nonposIndicator 0 = ∅ ∧
      subdifferential (topDualPairing ℝ ℝ).flip negSqrtRay 0 +
          subdifferential (topDualPairing ℝ ℝ).flip nonposIndicator 0 ⊂
        subdifferential (topDualPairing ℝ ℝ).flip (negSqrtRay + nonposIndicator) 0 := by
  have hsum_empty : subdifferential (topDualPairing ℝ ℝ).flip negSqrtRay 0 +
      subdifferential (topDualPairing ℝ ℝ).flip nonposIndicator 0 = ∅ := by
    rw [subdifferential_negSqrtRay_zero, empty_add]
  refine ⟨isProper_negSqrtRay, isProper_nonposIndicator, lowerSemicontinuous_negSqrtRay,
    lowerSemicontinuous_nonposIndicator, convex_epigraph_negSqrtRay,
    convex_epigraph_nonposIndicator, hsum_empty, ?_⟩
  rw [hsum_empty, subdifferential_negSqrtRay_add_nonposIndicator_zero]
  exact empty_ssubset.2 ⟨0, mem_univ 0⟩

end QualificationCounterexample
end TauCeti
end
end
