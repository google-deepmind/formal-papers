/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.ContinuousFDeriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Legendre Mirror Duality, Extended-Real Bregman Divergences, and Bregman Proximal Maps

Finite-dimensional Legendre–Fenchel mirror duality for supercoercive Legendre kernels in
$\Gamma_0(E)$, extended-real Bregman divergences, right sublevel compactness, Bregman proximal
operators with parametric continuity, and $\Gamma_0$ / convex regularity bridges.

## Main declarations

- Conjugate & divergence: `legendreConj`, `legendreConj_def`, `legendreConj_apply`,
  `fenchelConjugate_eq_coe_legendreConj`, `erealBregmanDiv`, `erealBregmanDiv_def`,
  `erealBregmanDiv_self`, `erealBregmanDiv_eq_inner`, `erealBregmanDiv_three_point`.
- Mirror duality: `subdifferential_eq_empty_of_notMem_interior`,
  `differentiableAt_toReal_of_isLegendre`, `continuousOn_gradient_toReal_of_isLegendre`,
  `contDiffOn_one_toReal_of_isLegendre`, `subdifferential_eq_singleton_gradient_of_isLegendre`,
  `mem_subdifferential_iff_eq_gradient_of_isLegendre`, `toReal_add_legendreConj_gradient_eq`,
  `isLegendre_coe_legendreConj`, `differentiable_legendreConj_of_isLegendre`,
  `continuous_gradient_legendreConj_of_isLegendre`, `contDiff_one_legendreConj_of_isLegendre`,
  `subdifferential_fenchelConjugate_eq_singleton_gradient`, `gradient_legendreConj_mem_interior`,
  `gradient_legendreConj_comp_gradient`, `gradient_comp_gradient_legendreConj`,
  `erealBregmanDiv_eq_legendreConj_sub`, `erealBregmanDiv_eq_bregmanDivergence_legendreConj`,
  `erealBregmanDiv_nonneg_of_isLegendre`, `erealBregmanDiv_eq_zero_iff_of_isLegendre`,
  `hasGradientAt_erealBregmanDiv_left`.
- Sublevel compactness: `isCompact_bregmanRightSublevel`,
  `isCompact_gradient_image_bregmanRightSublevel`, `isBounded_gradient_image_bregmanRightSublevel`.
- Proximal operators: `existsUnique_isMinOn_legendreProxTiltedObj`, `legendreProxTilted`,
  `legendreProxTilted_spec`, `legendreProxTilted_mem_effDom`, `legendreProxTilted_mem_interior`,
  `isMinOn_legendreProxTilted`, `legendreProxTilted_eq_of_isMinOn`,
  `subdiff_mem_of_legendreProxTilted`, `legendreProxTilted_eq_of_subdiff`,
  `continuous_legendreProxTilted`, `existsUnique_isMinOn_legendreProxObj`, `legendreProx`,
  `legendreProx_mem_effDom`, `legendreProx_mem_interior`, `isMinOn_legendreProx`,
  `legendreProx_eq_of_isMinOn`, `subdiff_mem_of_legendreProx`, `legendreProx_eq_of_subdiff`,
  `legendreProxTilted_eq_legendreProx`, `legendreProxTilted_grad_sub_smul_eq`.
- Bridges & witnesses: `mem_subdifferential_of_tendsto_inGamma0`,
  `continuousOn_toReal_lineMap_of_inGamma0`, `continuousOn_gradient_of_convexOn_isOpen`,
  `erealBregmanDiv_halfNormSq`, `legendreProx_halfNormSq_zero`,
  `not_isSupercoercive_const_zero`, `not_isLegendre_const_zero`,
  `fenchelConjugate_const_zero_ne_top_iff`, `exists_unit_erealBregmanDiv_const_zero_eq_zero`,
  `not_isCompact_bregmanRightSublevel_const_zero`, `erealBregmanDiv_const_zero_one_zero`.

## References

* Philippe Casgrain, Anastasis Kratsios, *Optimizing Optimizers: Regret-optimal gradient descent
  algorithms*, arXiv:2101.00041 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsEssentiallySmooth IsLegendre IsSupercoercive)
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Real Fenchel Conjugate and Extended-Real Bregman Divergence -/

section BasicDefs
variable {E : Type*} [NormedAddCommGroup E]

/-- The real representative of the Fenchel conjugate of $\omega : E \to \overline{\mathbb{R}}$. -/
@[expose]
noncomputable def legendreConj [InnerProductSpace ℝ E] (ω : E → EReal) (u : E) : ℝ :=
  (fenchelConjugate (innerₗ E) ω u).toReal

theorem legendreConj_def [InnerProductSpace ℝ E] (ω : E → EReal) (u : E) :
    legendreConj ω u = (fenchelConjugate (innerₗ E) ω u).toReal := rfl

@[grind =] theorem legendreConj_apply [InnerProductSpace ℝ E] (ω : E → EReal) (u : E) :
    legendreConj ω u = (fenchelConjugate (innerₗ E) ω u).toReal := rfl

/-- The Bregman divergence of $\omega : E \to \overline{\mathbb{R}}$ via its real representative
$z \mapsto (\omega(z))_{\mathbb{R}}$ (guarded by domain and differentiability hypotheses). -/
@[expose]
noncomputable def erealBregmanDiv [NormedSpace ℝ E] (ω : E → EReal) (x y : E) : ℝ :=
  bregmanDivergence (fun z ↦ (ω z).toReal) x y

theorem erealBregmanDiv_def [NormedSpace ℝ E] (ω : E → EReal) (x y : E) :
    erealBregmanDiv ω x y = bregmanDivergence (fun z ↦ (ω z).toReal) x y := rfl

@[simp, grind =] theorem erealBregmanDiv_self [NormedSpace ℝ E] (ω : E → EReal) (x : E) :
    erealBregmanDiv ω x x = 0 := bregmanDivergence_self (fun z ↦ (ω z).toReal) x

/-- Inner-product expression for `erealBregmanDiv` at a point of differentiability. -/
theorem erealBregmanDiv_eq_inner [InnerProductSpace ℝ E] [CompleteSpace E] {ω : E → EReal} {y : E}
    (hy : DifferentiableAt ℝ (fun z ↦ (ω z).toReal) y) (x : E) :
    erealBregmanDiv ω x y =
      (ω x).toReal - (ω y).toReal - ⟪gradient (fun z ↦ (ω z).toReal) y, x - y⟫_ℝ := by
  rw [erealBregmanDiv_def, hy.hasGradientAt.hasFDerivAt.bregmanDivergence_eq x,
    InnerProductSpace.toDual_apply_apply]

/-- **Bregman three-point identity** for an extended-real functional differentiable at `y`, `z`. -/
theorem erealBregmanDiv_three_point [InnerProductSpace ℝ E] [CompleteSpace E] {ω : E → EReal}
    {y z : E} (hy : DifferentiableAt ℝ (fun u ↦ (ω u).toReal) y)
    (hz : DifferentiableAt ℝ (fun u ↦ (ω u).toReal) z) (x : E) :
    erealBregmanDiv ω x z = erealBregmanDiv ω x y + erealBregmanDiv ω y z +
      ⟪gradient (fun u ↦ (ω u).toReal) y - gradient (fun u ↦ (ω u).toReal) z, x - y⟫_ℝ := by
  rw [erealBregmanDiv_def, erealBregmanDiv_def, erealBregmanDiv_def,
    hy.hasGradientAt.hasFDerivAt.bregmanDivergence_three_point hz.hasGradientAt.hasFDerivAt x]
  simp only [sub_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left]
end BasicDefs

/-! ### Private Helpers -/

section PrivateHelpers
private lemma lsc_le_of_tendsto_le {E ι : Type*} [TopologicalSpace E] {l : Filter ι} [l.NeBot]
    {F : E → EReal} (hF : LowerSemicontinuous F) {u : ι → E} {a : ι → ℝ} {x₀ : E} {a₀ : ℝ}
    (hu : Tendsto u l (𝓝 x₀)) (ha : Tendsto a l (𝓝 a₀))
    (hle : ∀ᶠ k in l, F (u k) ≤ (a k : EReal)) : F x₀ ≤ (a₀ : EReal) := by
  by_contra hlt; push Not at hlt
  obtain ⟨b, hb1, hb2⟩ : ∃ b : ℝ, a₀ < b ∧ (b : EReal) < F x₀ := by
    cases hFx : F x₀ with
    | bot => rw [hFx] at hlt; exact absurd hlt (not_lt_of_ge bot_le)
    | top => exact ⟨a₀ + 1, lt_add_one a₀, EReal.coe_lt_top _⟩
    | coe r => rw [hFx, EReal.coe_lt_coe_iff] at hlt
               exact ⟨(a₀ + r) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  obtain ⟨k, hk1, hk2, hk3⟩ :=
    ((hu.eventually (hF x₀ (b : EReal) hb2)).and ((ha.eventually (gt_mem_nhds hb1)).and hle)).exists
  exact not_lt_of_ge hk3 (hk1.trans' (EReal.coe_lt_coe_iff.2 hk2))

private lemma coe_mul_ne_bot_of_pos {c : ℝ} (hc : 0 < c) {a : EReal} (ha : a ≠ ⊥) :
    (c : EReal) * a ≠ ⊥ := by
  induction a with
  | bot => exact absurd rfl ha
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => simp [EReal.coe_mul_top_of_pos hc]

private lemma coe_mul_ne_top {c : ℝ} {a : EReal} (ha : a ≠ ⊤) (hb : a ≠ ⊥) :
    (c : EReal) * a ≠ ⊤ := by
  induction a with
  | bot => exact absurd rfl hb
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  | top => exact absurd rfl ha

private lemma mem_subdifferential_smul_pos_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {c : ℝ} (hc : 0 < c) {x g : E} :
    g ∈ subdifferential (innerₗ E) (fun z ↦ (c : EReal) * f z) x ↔
      c⁻¹ • g ∈ subdifferential (innerₗ E) f x := by
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  cases hfx : f x with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe rx =>
    simp only [← EReal.coe_mul, ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top,
      true_and]
    refine forall_congr' fun x' ↦ ?_
    cases hfx' : f x' with
    | top => simp [EReal.coe_mul_top_of_pos hc]
    | bot => rw [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_add, ← EReal.coe_add]
             exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _)),
               fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _))⟩
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff, innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right]
      have hne : c ≠ 0 := hc.ne'
      exact ⟨fun h ↦ by
          have := mul_le_mul_of_nonneg_left h (inv_pos.2 hc).le; field_simp at this ⊢; linarith,
        fun h ↦ by have := mul_le_mul_of_nonneg_left h hc.le; field_simp at this ⊢; linarith⟩

private lemma hasGradientAt_and_continuousOn_of_isEssentiallySmooth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ω : E → EReal}
    (hω : InGamma0 ω) (hes : IsEssentiallySmooth ω) :
    (∀ x ∈ interior {z : E | ω z ≠ ⊤}, DifferentiableAt ℝ (fun z ↦ (ω z).toReal) x ∧
      subdifferential (innerₗ E) ω x = {gradient (fun z ↦ (ω z).toReal) x}) ∧
      ContinuousOn (gradient (fun z ↦ (ω z).toReal)) (interior {z : E | ω z ≠ ⊤}) := by
  classical
  let T : E → E := fun x ↦ if h : (subdifferential (innerₗ E) ω x).Nonempty then h.choose else 0
  have hT_mem : ∀ x ∈ interior {z : E | ω z ≠ ⊤}, T x ∈ subdifferential (innerₗ E) ω x :=
    fun x hx ↦ by
      have hne : (subdifferential (innerₗ E) ω x).Nonempty :=
        MonotoneOperator.mem_effectiveDomain_iff.mp
          (hω.interior_effDom_subset_effectiveDomain_subdifferential hx)
      dsimp only [T]
      rw [dite_eq_left hne]
      exact hne.choose_spec
  have hT_cont : ∀ x ∈ interior {z : E | ω z ≠ ⊤}, ContinuousAt T x := fun x hx ↦ by
    obtain ⟨r, hr, hK⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
    obtain ⟨R, hR⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hω.convex_epigraph hω.ne_bot
      (isCompact_closedBall x r) hK
    have hcl := TauCeti.isClosed_setOf_mem_subdifferential hω.ne_bot isClosed_closedBall
      (hK.trans interior_subset)
      ((TauCeti.convexOn_toReal hω.convex_epigraph hω.ne_bot).continuousOn_interior.mono hK)
    refine (isCompact_closedBall (0 : E) R).tendsto_nhds_of_unique_mapClusterPt
      (Filter.eventually_of_mem (closedBall_mem_nhds x hr) fun z hz ↦
        mem_closedBall_zero_iff.2 (hR z hz (T z) (hT_mem z (hK hz)))) fun g _ hg ↦ ?_
    obtain ⟨u, hTu, hu⟩ := hg.exists_seq_tendsto
    exact hes.isAtMostSingleValued_subdifferential x (hcl.mem_of_tendsto
      (f := fun n ↦ (u n, T (u n))) (by rw [nhds_prod_eq]; exact hu.prodMk hTu)
      ((hu.eventually (closedBall_mem_nhds x hr)).mono fun n hn ↦
        ⟨hn, hT_mem (u n) (hK hn)⟩)).2 (hT_mem x hx)
  have hgrad : ∀ x ∈ interior {z : E | ω z ≠ ⊤}, HasGradientAt (fun z ↦ (ω z).toReal) (T x) x :=
    fun x hx ↦ TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient (hT_cont x hx)
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) fun z hz ↦ hT_mem z hz)
  refine ⟨fun x hx ↦ ⟨(hgrad x hx).differentiableAt, ?_⟩, fun x hx ↦
    ((hT_cont x hx).congr (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
      fun z hz ↦ (hgrad z hz).gradient.symm)).continuousWithinAt⟩
  ext g; rw [mem_singleton_iff, (hgrad x hx).gradient]
  exact ⟨fun hg ↦ hes.isAtMostSingleValued_subdifferential x hg (hT_mem x hx),
    fun hg ↦ hg ▸ hT_mem x hx⟩
end PrivateHelpers

/-! ### Legendre Mirror Duality -/

section MirrorDuality
/-- Outside $\mathrm{int}(\mathrm{dom}\,\omega)$, an essentially smooth $\Gamma_0(E)$ functional
has empty subdifferential. -/
theorem subdifferential_eq_empty_of_notMem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ω : E → EReal} (hω : InGamma0 ω)
    (hes : IsEssentiallySmooth ω) {x : E} (hx : x ∉ interior {z : E | ω z ≠ ⊤}) :
    subdifferential (innerₗ E) ω x = ∅ := by
  refine eq_empty_of_forall_notMem fun g hg ↦ ?_
  have hD := TauCeti.convex_setOf_ne_top hω.convex_epigraph
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_point_open hD.interior isOpen_interior hx
  set v : E := -((InnerProductSpace.toDual ℝ E).symm ℓ)
  have hv_inner : ∀ y : E, ⟪y - x, v⟫_ℝ = ℓ x - ℓ y := fun y ↦ by
    have h1 := congrArg (fun f : StrongDual ℝ E ↦ f (y - x))
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply ℓ)
    rw [show v = -((InnerProductSpace.toDual ℝ E).symm ℓ) from rfl, inner_neg_right,
      real_inner_comm]; simp only [InnerProductSpace.toDual_apply_apply] at h1; rw [h1, map_sub]
    ring
  obtain ⟨y₀, hy₀⟩ := hes.nonempty_interior_effDom
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h0 := hv_inner y₀; rw [hv0, inner_zero_right] at h0; linarith [hℓ y₀ hy₀]
  have hv_nonpos : ∀ z : E, ω z ≠ ⊤ → ⟪z - x, v⟫_ℝ ≤ 0 := fun z hz ↦ by
    have hcl := hD.closure_interior_eq_closure_of_nonempty_interior hes.nonempty_interior_effDom
    have hclosed : IsClosed {w : E | ⟪w - x, v⟫_ℝ ≤ 0} :=
      isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
    exact (hclosed.closure_subset_iff.mpr fun w (hw : w ∈ interior {u : E | ω u ≠ ⊤}) ↦ by
      rw [mem_ofPred_eq, hv_inner w]; linarith [hℓ w hw]) (hcl.symm ▸ subset_closure hz)
  have hgv : g + v ∈ subdifferential (innerₗ E) ω x :=
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hω.ne_bot
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hg)).mpr fun z hz ↦ by
        have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hg hz
        simp only [innerₗ_apply_apply] at h1 ⊢; rw [inner_add_right]; linarith [hv_nonpos z hz]
  exact hv_ne (add_left_cancel ((hes.isAtMostSingleValued_subdifferential x hgv hg).trans
    (add_zero g).symm))

section FiniteDimMirror
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ω : E → EReal}

section LegendreOnly
variable (hω : InGamma0 ω) (hleg : IsLegendre ω)
include hω hleg

/-- Fréchet differentiability of `(ω ·).toReal` on $\mathrm{int}(\mathrm{dom}\,\omega)$. -/
theorem differentiableAt_toReal_of_isLegendre :
    ∀ x ∈ interior {z : E | ω z ≠ ⊤}, DifferentiableAt ℝ (fun z ↦ (ω z).toReal) x := fun x hx ↦
  ((hasGradientAt_and_continuousOn_of_isEssentiallySmooth hω hleg.isEssentiallySmooth).1 x hx).1

/-- Continuity of `gradient (ω ·).toReal` on $\mathrm{int}(\mathrm{dom}\,\omega)$. -/
theorem continuousOn_gradient_toReal_of_isLegendre :
    ContinuousOn (gradient (fun z ↦ (ω z).toReal)) (interior {z : E | ω z ≠ ⊤}) :=
  (hasGradientAt_and_continuousOn_of_isEssentiallySmooth hω hleg.isEssentiallySmooth).2

/-- $C^1$ regularity of `(ω ·).toReal` on $\mathrm{int}(\mathrm{dom}\,\omega)$. -/
theorem contDiffOn_one_toReal_of_isLegendre :
    ContDiffOn ℝ 1 (fun z ↦ (ω z).toReal) (interior {z : E | ω z ≠ ⊤}) := by
  intro x hx
  have h1 : ContDiffAt ℝ ((0 : ℕ) + 1) (fun z ↦ (ω z).toReal) x := by
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun y ↦ (InnerProductSpace.toDual ℝ E) (gradient (fun z ↦ (ω z).toReal) y),
      ⟨interior {z : E | ω z ≠ ⊤}, isOpen_interior.mem_nhds hx, fun y hy ↦
        (differentiableAt_toReal_of_isLegendre hω hleg y hy).hasGradientAt.hasFDerivAt⟩, ?_⟩
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨interior {z : E | ω z ≠ ⊤}, isOpen_interior.mem_nhds hx,
      (InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn
        (continuousOn_gradient_toReal_of_isLegendre hω hleg)⟩
  exact (by simpa using h1 : ContDiffAt ℝ 1 (fun z ↦ (ω z).toReal) x).contDiffWithinAt

/-- At every interior domain point $x$, $\partial\omega(x) = \{\nabla\omega(x)\}$. -/
theorem subdifferential_eq_singleton_gradient_of_isLegendre {x : E}
    (hx : x ∈ interior {z : E | ω z ≠ ⊤}) :
    subdifferential (innerₗ E) ω x = {gradient (fun z ↦ (ω z).toReal) x} :=
  ((hasGradientAt_and_continuousOn_of_isEssentiallySmooth hω hleg.isEssentiallySmooth).1 x hx).2

theorem mem_subdifferential_iff_eq_gradient_of_isLegendre {x g : E}
    (hx : x ∈ interior {z : E | ω z ≠ ⊤}) :
    g ∈ subdifferential (innerₗ E) ω x ↔ g = gradient (fun z ↦ (ω z).toReal) x := by
  rw [subdifferential_eq_singleton_gradient_of_isLegendre hω hleg hx, mem_singleton_iff]

/-- Fenchel–Young equality on $\mathrm{int}(\mathrm{dom}\,\omega)$:
$\omega(x) + \omega^\star(\nabla\omega(x)) = \langle \nabla\omega(x), x\rangle$. -/
theorem toReal_add_legendreConj_gradient_eq {x : E} (hx : x ∈ interior {z : E | ω z ≠ ⊤}) :
    (ω x).toReal + legendreConj ω (gradient (fun z ↦ (ω z).toReal) x) =
      ⟪gradient (fun z ↦ (ω z).toReal) x, x⟫_ℝ := by
  have h := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E)
    ((mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hx).mpr rfl)
  rw [innerₗ_apply_apply, real_inner_comm] at h
  exact h

/-- Dual-potential expansion:
$D_\omega(x, y) = \omega^\star(\nabla\omega(y)) - \langle x, \nabla\omega(y)\rangle + \omega(x)$. -/
theorem erealBregmanDiv_eq_legendreConj_sub {x y : E} (hy : y ∈ interior {z : E | ω z ≠ ⊤}) :
    erealBregmanDiv ω x y = legendreConj ω (gradient (fun z ↦ (ω z).toReal) y) -
      ⟪x, gradient (fun z ↦ (ω z).toReal) y⟫_ℝ + (ω x).toReal := by
  have hfy := toReal_add_legendreConj_gradient_eq hω hleg hy
  rw [erealBregmanDiv_eq_inner (differentiableAt_toReal_of_isLegendre hω hleg y hy) x,
    inner_sub_right, real_inner_comm x]; linarith

/-- Nonnegativity of `erealBregmanDiv` for a Legendre $\Gamma_0(E)$ kernel. -/
theorem erealBregmanDiv_nonneg_of_isLegendre {x y : E} (hx : x ∈ {z : E | ω z ≠ ⊤})
    (hy : y ∈ interior {z : E | ω z ≠ ⊤}) : 0 ≤ erealBregmanDiv ω x y := by
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E)
    ((mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hy).mpr rfl) hx
  rw [innerₗ_apply_apply] at hle
  rw [erealBregmanDiv_eq_inner (differentiableAt_toReal_of_isLegendre hω hleg y hy) x,
    real_inner_comm]; linarith

/-- Definiteness of `erealBregmanDiv`: $D_\omega(x, y) = 0 \iff x = y$ on domain/interior. -/
theorem erealBregmanDiv_eq_zero_iff_of_isLegendre {x y : E} (hx : x ∈ {z : E | ω z ≠ ⊤})
    (hy : y ∈ interior {z : E | ω z ≠ ⊤}) : erealBregmanDiv ω x y = 0 ↔ x = y := by
  refine ⟨fun hzero ↦ ?_, fun heq ↦ heq ▸ erealBregmanDiv_self ω y⟩
  have hsub_y := (mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hy).mpr rfl
  rw [erealBregmanDiv_eq_inner (differentiableAt_toReal_of_isLegendre hω hleg y hy) x,
    real_inner_comm] at hzero
  have hsub_x : gradient (fun z ↦ (ω z).toReal) y ∈ subdifferential (innerₗ E) ω x :=
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hω.ne_bot hx).mpr
      fun z hz ↦ by
        have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub_y hz
        simp only [innerₗ_apply_apply] at h1 ⊢
        rw [show ⟪z - y, gradient (fun w ↦ (ω w).toReal) y⟫_ℝ =
          ⟪z - x, gradient (fun w ↦ (ω w).toReal) y⟫_ℝ +
            ⟪x - y, gradient (fun w ↦ (ω w).toReal) y⟫_ℝ by rw [← inner_add_left]; congr 1; abel]
          at h1
        linarith
  exact MonotoneOperator.isDisjointlyInjective_iff.mp
    ((VariationalAnalysis.isSetStrictlyMonotone_subdifferential_iff_isDisjointlyInjective ω).mp
      (hω.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential.mp
        hleg.isEssentiallyStrictlyConvex)) hsub_x hsub_y

/-- Gradient of `z ↦ erealBregmanDiv ω z y` at interior points of $\mathrm{dom}\,\omega$. -/
theorem hasGradientAt_erealBregmanDiv_left {x y : E} (hx : x ∈ interior {z : E | ω z ≠ ⊤})
    (hy : y ∈ interior {z : E | ω z ≠ ⊤}) :
    HasGradientAt (fun z ↦ erealBregmanDiv ω z y)
      (gradient (fun z ↦ (ω z).toReal) x - gradient (fun z ↦ (ω z).toReal) y) x := by
  have hfun : (fun z ↦ erealBregmanDiv ω z y) =
      fun z ↦ ((ω z).toReal - ⟪gradient (fun w ↦ (ω w).toReal) y, z⟫_ℝ) +
        (⟪gradient (fun w ↦ (ω w).toReal) y, y⟫_ℝ - (ω y).toReal) := by
    funext z; rw [erealBregmanDiv_eq_inner (differentiableAt_toReal_of_isLegendre hω hleg y hy) z,
      inner_sub_right]; ring
  rw [hfun, hasGradientAt_iff_hasFDerivAt, map_sub]
  exact ((differentiableAt_toReal_of_isLegendre hω hleg x hx).hasGradientAt.hasFDerivAt.sub
    (InnerProductSpace.toDual ℝ E (gradient (fun w ↦ (ω w).toReal) y)).hasFDerivAt).add_const _
end LegendreOnly

/-- For a supercoercive $\Gamma_0(E)$ functional, the Fenchel conjugate is finite everywhere and
coincides with the extended-real lift of `legendreConj ω`. -/
theorem fenchelConjugate_eq_coe_legendreConj (hω : InGamma0 ω) (hsup : IsSupercoercive ω) (u : E) :
    fenchelConjugate (innerₗ E) ω u = (legendreConj ω u : EReal) := by
  rw [legendreConj_def,
    EReal.coe_toReal (hω.fenchelConjugate_ne_top_of_isSupercoercive hsup u)
      (hω.fenchelConjugate.ne_bot u)]

private lemma interior_effDom_fenchelConjugate_eq_univ (hω : InGamma0 ω)
    (hsup : IsSupercoercive ω) :
    interior {z : E | fenchelConjugate (innerₗ E) ω z ≠ ⊤} = univ := by
  rw [eq_univ_of_forall (s := {z : E | fenchelConjugate (innerₗ E) ω z ≠ ⊤})
    (hω.isSupercoercive_iff_fenchelConjugate_ne_top.mp hsup), interior_univ]

section SupercoerciveMirror
variable (hω : InGamma0 ω) (hleg : IsLegendre ω) (hsup : IsSupercoercive ω)
include hω hleg hsup

/-- The extended-real lift of `legendreConj ω` for a supercoercive Legendre kernel is Legendre
(with full effective domain). -/
theorem isLegendre_coe_legendreConj : IsLegendre (fun u : E ↦ (legendreConj ω u : EReal)) := by
  have heq : (fun u : E ↦ (legendreConj ω u : EReal)) = fenchelConjugate (innerₗ E) ω :=
    funext fun u ↦ (fenchelConjugate_eq_coe_legendreConj hω hsup u).symm
  rw [heq]
  exact hω.isLegendre_fenchelConjugate_iff.mpr hleg

/-- Global differentiability of `legendreConj ω` for a supercoercive Legendre kernel. -/
theorem differentiable_legendreConj_of_isLegendre : Differentiable ℝ (legendreConj ω) := fun u ↦
  ((hasGradientAt_and_continuousOn_of_isEssentiallySmooth hω.fenchelConjugate
    hleg.isEssentiallyStrictlyConvex).1 u
    ((interior_effDom_fenchelConjugate_eq_univ hω hsup) ▸ mem_univ u)).1

/-- Global continuity of `gradient (legendreConj ω)` for a supercoercive Legendre kernel. -/
theorem continuous_gradient_legendreConj_of_isLegendre :
    Continuous (gradient (legendreConj ω)) := by
  have hcont := (hasGradientAt_and_continuousOn_of_isEssentiallySmooth hω.fenchelConjugate
    hleg.isEssentiallyStrictlyConvex).2
  rwa [interior_effDom_fenchelConjugate_eq_univ hω hsup, continuousOn_univ] at hcont

/-- Global $C^1$ regularity of `legendreConj ω` for a supercoercive Legendre kernel. -/
theorem contDiff_one_legendreConj_of_isLegendre : ContDiff ℝ 1 (legendreConj ω) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_legendreConj_of_isLegendre hω hleg hsup, ?_⟩
  have hfun : fderiv ℝ (legendreConj ω) =
      fun u ↦ (InnerProductSpace.toDual ℝ E) (gradient (legendreConj ω) u) := by
    funext u
    exact (differentiable_legendreConj_of_isLegendre hω hleg hsup u
      ).hasGradientAt.hasFDerivAt.fderiv
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ E).continuous.comp
    (continuous_gradient_legendreConj_of_isLegendre hω hleg hsup)

/-- Singleton subdifferential of the Fenchel conjugate of a supercoercive Legendre kernel. -/
theorem subdifferential_fenchelConjugate_eq_singleton_gradient (u : E) :
    subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) ω) u =
      {gradient (legendreConj ω) u} :=
  ((hasGradientAt_and_continuousOn_of_isEssentiallySmooth hω.fenchelConjugate
    hleg.isEssentiallyStrictlyConvex).1 u
    ((interior_effDom_fenchelConjugate_eq_univ hω hsup) ▸ mem_univ u)).2

/-- The mirror map $\nabla \omega^\star$ maps $E$ into $\mathrm{int}(\mathrm{dom}\,\omega)$. -/
theorem gradient_legendreConj_mem_interior (u : E) :
    gradient (legendreConj ω) u ∈ interior {z : E | ω z ≠ ⊤} := by
  have hu := hω.mem_subdifferential_fenchelConjugate_iff.mp
    ((subdifferential_fenchelConjugate_eq_singleton_gradient hω hleg hsup u).symm ▸ mem_singleton _)
  by_contra hnot
  rw [subdifferential_eq_empty_of_notMem_interior hω hleg.isEssentiallySmooth hnot] at hu; exact hu

/-- Left inversion: $\nabla\omega^\star(\nabla\omega(x)) = x$ on the interior domain. -/
theorem gradient_legendreConj_comp_gradient {x : E} (hx : x ∈ interior {z : E | ω z ≠ ⊤}) :
    gradient (legendreConj ω) (gradient (fun z ↦ (ω z).toReal) x) = x := by
  have hx_sub := hω.mem_subdifferential_fenchelConjugate_iff.mpr
    ((mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hx).mpr rfl)
  rw [subdifferential_fenchelConjugate_eq_singleton_gradient hω hleg hsup,
    mem_singleton_iff] at hx_sub
  exact hx_sub.symm

/-- Right inversion: $\nabla \omega(\nabla \omega^\star(u)) = u$ for all $u \in E$. -/
theorem gradient_comp_gradient_legendreConj (u : E) :
    gradient (fun z ↦ (ω z).toReal) (gradient (legendreConj ω) u) = u :=
  ((mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg
    (gradient_legendreConj_mem_interior hω hleg hsup u)).mp
    (hω.mem_subdifferential_fenchelConjugate_iff.mp
      ((subdifferential_fenchelConjugate_eq_singleton_gradient hω hleg hsup u).symm ▸
        mem_singleton _))).symm

/-- Mirror symmetry: $D_\omega(x, y) = D_{\omega^\star}(\nabla\omega(y), \nabla\omega(x))$. -/
theorem erealBregmanDiv_eq_bregmanDivergence_legendreConj {x y : E}
    (hx : x ∈ interior {z : E | ω z ≠ ⊤}) (hy : y ∈ interior {z : E | ω z ≠ ⊤}) :
    erealBregmanDiv ω x y = bregmanDivergence (legendreConj ω)
      (gradient (fun z ↦ (ω z).toReal) y) (gradient (fun z ↦ (ω z).toReal) x) := by
  have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E)
    ((mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hx).mpr rfl)
  rw [innerₗ_apply_apply] at hfy
  rw [erealBregmanDiv_eq_legendreConj_sub hω hleg hy, (differentiable_legendreConj_of_isLegendre
      hω hleg hsup _).hasGradientAt.hasFDerivAt.bregmanDivergence_eq,
    InnerProductSpace.toDual_apply_apply, gradient_legendreConj_comp_gradient hω hleg hsup hx,
    inner_sub_right, legendreConj_def, legendreConj_def]; linarith

/-! ### Right Bregman Sublevel Compactness -/

private lemma isCompact_dualBregmanSublevel {q : E} (hq : q ∈ interior {z : E | ω z ≠ ⊤}) (r : ℝ) :
    IsCompact {u : E | legendreConj ω u - ⟪q, u⟫_ℝ + (ω q).toReal ≤ r} := by
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hq)
  obtain ⟨M, hM⟩ := (isCompact_closedBall q ε).exists_bound_of_continuousOn
    ((TauCeti.convexOn_toReal hω.convex_epigraph hω.ne_bot).continuousOn_interior.mono hball)
  have hfin := hω.isSupercoercive_iff_fenchelConjugate_ne_top.mp hsup
  have hgrowth : ∀ u : E, ε * ‖u‖ - M ≤ legendreConj ω u - ⟪q, u⟫_ℝ := fun u ↦ by
    have hbound : ∀ x ∈ closedBall q ε, ⟪x, u⟫_ℝ - M ≤ legendreConj ω u := fun x hx_ball ↦ by
      have hMx := (abs_le.mp (by simpa [Real.norm_eq_abs] using hM x hx_ball)).2
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) ω x u
      rw [innerₗ_apply_apply, ← EReal.coe_toReal (interior_subset (hball hx_ball)) (hω.ne_bot x),
        ← EReal.coe_toReal (hfin u) (hω.fenchelConjugate.ne_bot u), ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hsub
      rw [legendreConj_def]; linarith
    by_cases hu : u = 0
    · subst hu; simpa using hbound q (mem_closedBall_self hε.le)
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      set x : E := q + (ε / ‖u‖) • u
      have hx_ball : x ∈ closedBall q ε := by
        rw [mem_closedBall, dist_eq_norm, show x - q = (ε / ‖u‖) • u by simp [x],
          norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ε / ‖u‖), div_mul_cancel₀ _ hun.ne']
      have hxu : ⟪x, u⟫_ℝ = ⟪q, u⟫_ℝ + ε * ‖u‖ := by
        simp only [x, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hun.ne']
      linarith [hbound x hx_ball]
  have hcont : Continuous (fun u : E ↦ legendreConj ω u - ⟪q, u⟫_ℝ + (ω q).toReal) :=
    ((differentiable_legendreConj_of_isLegendre hω hleg hsup).continuous.sub
      (continuous_const.inner continuous_id)).add continuous_const
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const)
    (Metric.isBounded_iff_subset_closedBall (0 : E) |>.2 ⟨(r + M - (ω q).toReal) / ε, fun u hu ↦ by
      rw [mem_closedBall_zero_iff, le_div_iff₀ hε, mul_comm]
      linarith [hgrowth u, show legendreConj ω u - ⟪q, u⟫_ℝ + (ω q).toReal ≤ r from hu]⟩)

/-- **Right Bregman sublevel compactness** for $q \in \mathrm{int}(\mathrm{dom}\,\omega)$. -/
theorem isCompact_bregmanRightSublevel {q : E} (hq : q ∈ interior {z : E | ω z ≠ ⊤}) (r : ℝ) :
    IsCompact {z ∈ interior {w : E | ω w ≠ ⊤} | erealBregmanDiv ω q z ≤ r} := by
  have heq : {z ∈ interior {w : E | ω w ≠ ⊤} | erealBregmanDiv ω q z ≤ r} =
      (gradient (legendreConj ω)) ''
        {u : E | legendreConj ω u - ⟪q, u⟫_ℝ + (ω q).toReal ≤ r} := by
    ext z; simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun ⟨hz, hle⟩ ↦ ⟨gradient (fun w ↦ (ω w).toReal) z,
        (erealBregmanDiv_eq_legendreConj_sub hω hleg hz ▸ hle),
        gradient_legendreConj_comp_gradient hω hleg hsup hz⟩, fun ⟨u, hu, hzu⟩ ↦ ?_⟩
    subst hzu; have hz := gradient_legendreConj_mem_interior hω hleg hsup u
    exact ⟨hz, by rwa [erealBregmanDiv_eq_legendreConj_sub hω hleg hz,
      gradient_comp_gradient_legendreConj hω hleg hsup u]⟩
  rw [heq]
  exact (isCompact_dualBregmanSublevel hω hleg hsup hq r).image
    (continuous_gradient_legendreConj_of_isLegendre hω hleg hsup)

/-- Compactness of the gradient image of a right Bregman sublevel set. -/
theorem isCompact_gradient_image_bregmanRightSublevel {q : E}
    (hq : q ∈ interior {z : E | ω z ≠ ⊤}) (r : ℝ) :
    IsCompact ((gradient (fun z ↦ (ω z).toReal)) ''
      {z ∈ interior {w : E | ω w ≠ ⊤} | erealBregmanDiv ω q z ≤ r}) :=
  (isCompact_bregmanRightSublevel hω hleg hsup hq r).image_of_continuousOn
    ((continuousOn_gradient_toReal_of_isLegendre hω hleg).mono fun _ hz ↦ hz.1)

/-- Boundedness of the gradient image of a right Bregman sublevel set. -/
theorem isBounded_gradient_image_bregmanRightSublevel {q : E}
    (hq : q ∈ interior {z : E | ω z ≠ ⊤}) (r : ℝ) :
    Bornology.IsBounded ((gradient (fun z ↦ (ω z).toReal)) ''
      {z ∈ interior {w : E | ω w ≠ ⊤} | erealBregmanDiv ω q z ≤ r}) :=
  (isCompact_gradient_image_bregmanRightSublevel hω hleg hsup hq r).isBounded
end SupercoerciveMirror
end FiniteDimMirror
end MirrorDuality

/-! ### Bregman Proximal Operators and Parametric Continuity -/

section BregmanProx

private noncomputable abbrev tiltedObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ω h : E → EReal) (lam : ℝ) (t x : E) : EReal :=
  ω x + (lam : EReal) * h x - ((⟪t, x⟫_ℝ : ℝ) : EReal)

private lemma exists_uniform_coercive_tilted {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ω h : E → EReal} (hh : InGamma0 h) (hsup : IsSupercoercive ω)
    {lam : ℝ} (hlam : 0 < lam) (B M : ℝ) :
    ∃ R : ℝ, ∀ t : E, ‖t‖ ≤ B → ∀ x : E, R ≤ ‖x‖ → (M : EReal) ≤ tiltedObj ω h lam t x := by
  obtain ⟨x₁, hx₁⟩ := hh.exists_ne_top
  obtain ⟨ℓ, c, haff, -⟩ := TauCeti.exists_affine_le_of_lt hh.convex_epigraph
    hh.lowerSemicontinuous hh.ne_bot (x₀ := x₁) (t := (h x₁).toReal - 1)
    ((EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₁ (hh.ne_bot x₁)))
  obtain ⟨R₀, hR₀⟩ := hsup (max M 0 + lam * ‖ℓ‖ + B + |lam * c| + 1)
  refine ⟨max R₀ 1, fun t ht x hx ↦ ?_⟩
  have hx1 : (1 : ℝ) ≤ ‖x‖ := (le_max_right R₀ 1).trans hx
  have hωx := hR₀ x ((le_max_left R₀ 1).trans hx)
  dsimp only [tiltedObj]
  rcases eq_or_ne (ω x) ⊤ with hωt | hωf
  · rw [hωt, EReal.top_add_of_ne_bot (coe_mul_ne_bot_of_pos hlam (hh.ne_bot x)), EReal.top_sub_coe]
    exact le_top
  rcases eq_or_ne (h x) ⊤ with hht | hhf
  · rw [hht, EReal.coe_mul_top_of_pos hlam,
      EReal.add_top_of_ne_bot (ne_bot_of_gt ((EReal.bot_lt_coe _).trans_le hωx)), EReal.top_sub_coe]
    exact le_top
  have hωb : ω x ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe _).trans_le hωx)
  have hhx := haff x
  rw [← EReal.coe_toReal hωf hωb, EReal.coe_le_coe_iff] at hωx
  rw [← EReal.coe_toReal hhf (hh.ne_bot x), EReal.coe_le_coe_iff] at hhx
  rw [← EReal.coe_toReal hωf hωb, ← EReal.coe_toReal hhf (hh.ne_bot x), ← EReal.coe_mul,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hℓ : -‖ℓ‖ * ‖x‖ ≤ ℓ x := by linarith [(abs_le.mp (ℓ.le_opNorm x)).1]
  have hcs : ⟪t, x⟫_ℝ ≤ B * ‖x‖ := (le_abs_self _).trans
    ((abs_real_inner_le_norm t x).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg x)))
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : -‖ℓ‖ * ‖x‖ + c ≤ (h x).toReal) hlam.le,
    le_max_left M 0, le_max_right M 0, abs_nonneg (lam * c), neg_abs_le (lam * c)]

private lemma isMinOn_tilted_effDom_iff_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ω h : E → EReal} (hh : InGamma0 h) {lam : ℝ} (hlam : 0 < lam)
    {t x : E} : IsMinOn (tiltedObj ω h lam t) {z : E | ω z ≠ ⊤} x ↔
      IsMinOn (tiltedObj ω h lam t) univ x := by
  refine ⟨fun hm z _ ↦ ?_, fun hm z _ ↦ hm (mem_univ z)⟩
  by_cases hzω : ω z = ⊤
  · change ω x + (lam : EReal) * h x - ((⟪t, x⟫_ℝ : ℝ) : EReal) ≤
      ω z + (lam : EReal) * h z - ((⟪t, z⟫_ℝ : ℝ) : EReal)
    rw [hzω, EReal.top_add_of_ne_bot (coe_mul_ne_bot_of_pos hlam (hh.ne_bot z)), EReal.top_sub_coe]
    exact le_top
  · exact hm hzω

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The tilted Bregman proximal map returning the unique minimizer of
$x \mapsto \omega(x) + \lambda h(x) - \langle t, x\rangle$ over $\mathrm{dom}\,\omega$
(defaulting to `0` if none exists). -/
@[expose]
noncomputable def legendreProxTilted (ω h : E → EReal) (lam : ℝ) (t : E) : E := by
  classical
  exact if hex : ∃ x : E, x ∈ {z : E | ω z ≠ ⊤} ∧
      IsMinOn (fun z : E ↦ ω z + (lam : EReal) * h z - ((⟪t, z⟫_ℝ : ℝ) : EReal))
        {z : E | ω z ≠ ⊤} x then hex.choose else 0

/-- The Bregman proximal operator $\mathrm{prox}_{\lambda\varphi}^\omega(w)$ returning the unique
minimizer of $x \mapsto \varphi(x) + \lambda^{-1} D_\omega(x, w)$ over $\mathrm{dom}\,\omega$
(defaulting to `0` if none exists). -/
@[expose]
noncomputable def legendreProx (ω φ : E → EReal) (lam : ℝ) (w : E) : E := by
  classical
  exact if hex : ∃ x : E, x ∈ {z : E | ω z ≠ ⊤} ∧
      IsMinOn (fun z : E ↦ φ z + ((lam⁻¹ : ℝ) : EReal) * (erealBregmanDiv ω z w : EReal))
        {z : E | ω z ≠ ⊤} x then hex.choose else 0

private lemma subdiff_and_interior_of_isMinOn_tilted {ω h : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) (hh : InGamma0 h)
    (hdom : ({x : E | h x ≠ ⊤} ∩ interior {z : E | ω z ≠ ⊤}).Nonempty) {lam : ℝ} (hlam : 0 < lam)
    {t xp : E} (hmin : IsMinOn (tiltedObj ω h lam t) univ xp) :
    xp ∈ {z : E | h z ≠ ⊤} ∩ interior {z : E | ω z ≠ ⊤} ∧
      lam⁻¹ • (t - gradient (fun z ↦ (ω z).toReal) xp) ∈ subdifferential (innerₗ E) h xp := by
  obtain ⟨x₀, hx₀h, hx₀ω⟩ := hdom
  have hlamh := hh.smul_pos hlam
  have hx₀_lamh := coe_mul_ne_top (c := lam) hx₀h (hh.ne_bot x₀)
  have hval_top : tiltedObj ω h lam t xp ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (isMinOn_iff.mp hmin x₀ (mem_univ x₀))
    rw [tiltedObj, sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_top (EReal.add_ne_top (interior_subset hx₀ω) hx₀_lamh) (EReal.coe_ne_top _)
  have hsum_top : (lam : EReal) * h xp + ω xp ≠ ⊤ := fun htop ↦
    hval_top (by rw [add_comm] at htop; rw [tiltedObj, htop, EReal.top_sub_coe])
  have hxp_h : h xp ≠ ⊤ := fun htop ↦
    hsum_top (by rw [htop, EReal.coe_mul_top_of_pos hlam, EReal.top_add_of_ne_bot (hω.ne_bot xp)])
  have ht_sub : t ∈ subdifferential (innerₗ E) ((fun z ↦ (lam : EReal) * h z) + ω) xp := by
    have h0 : (0 : E) ∈ subdifferential (innerₗ E) (fun z ↦
        ((fun w ↦ (lam : EReal) * h w) + ω) z + ((innerₗ E z (-t) + 0 : ℝ) : EReal)) xp := by
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨hlamh.ne_bot xp, hω.ne_bot xp⟩,
          EReal.coe_ne_bot _⟩, EReal.add_ne_top hsum_top (EReal.coe_ne_top _), fun z ↦ ?_⟩
      simp only [map_zero, EReal.coe_zero, add_zero, Pi.add_apply]
      simpa only [tiltedObj, add_comm (ω _), sub_eq_add_neg, ← EReal.coe_neg, innerₗ_apply_apply,
        inner_neg_right, real_inner_comm] using isMinOn_iff.mp hmin z (mem_univ z)
    simpa only [sub_neg_eq_add, zero_add] using
      (TauCeti.mem_subdifferential_add_affine_iff (innerₗ E) (-t) 0).mp h0
  have hqual : ∃ z₀ : E, (lam : EReal) * h z₀ ≠ ⊤ ∧ ω z₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, ω w ≤ (M : EReal) := by
    refine ⟨x₀, hx₀_lamh, interior_subset hx₀ω, (ω x₀).toReal + 1, ?_⟩
    have hcont := ((TauCeti.convexOn_toReal hω.convex_epigraph hω.ne_bot).continuousOn_interior
      ).continuousAt (isOpen_interior.mem_nhds hx₀ω)
    filter_upwards [isOpen_interior.mem_nhds hx₀ω,
      hcont.eventually (gt_mem_nhds (lt_add_one (ω x₀).toReal))] with w hw_int hw_lt
    rw [← EReal.coe_toReal (interior_subset hw_int) (hω.ne_bot w), EReal.coe_le_coe_iff]
    exact hw_lt.le
  rw [TauCeti.subdifferential_innerₗ_add_eq hlamh.convex_epigraph hω.convex_epigraph
    hlamh.ne_bot hω.ne_bot hqual xp] at ht_sub
  obtain ⟨p, hp, q, hq, hpq⟩ := ht_sub
  have hxp_int : xp ∈ interior {z : E | ω z ≠ ⊤} := by
    by_contra hnot
    rw [subdifferential_eq_empty_of_notMem_interior hω hleg.isEssentiallySmooth hnot] at hq
    exact hq
  have hp_eq : p = t - gradient (fun z ↦ (ω z).toReal) xp := by
    rw [← hpq, (mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hxp_int).mp hq,
      add_sub_cancel_right]
  exact ⟨⟨hxp_h, hxp_int⟩, (mem_subdifferential_smul_pos_iff hlam).mp (hp_eq ▸ hp)⟩

section TiltedProxAPI
variable {ω h : E → EReal} (hω : InGamma0 ω) (hleg : IsLegendre ω) (hsup : IsSupercoercive ω)
  (hh : InGamma0 h) (hdom : ({x : E | h x ≠ ⊤} ∩ interior {z : E | ω z ≠ ⊤}).Nonempty)
  {lam : ℝ} (hlam : 0 < lam)
include hω hleg hsup hh hdom hlam

/-- Existence and uniqueness of the minimizer of
$x \mapsto \omega(x) + \lambda h(x) - \langle t, x\rangle$ over $\mathrm{dom}\,\omega$. -/
theorem existsUnique_isMinOn_legendreProxTiltedObj (t : E) :
    ∃! xp : E, xp ∈ {z : E | ω z ≠ ⊤} ∧
      IsMinOn (fun z : E ↦ ω z + (lam : EReal) * h z - ((⟪t, z⟫_ℝ : ℝ) : EReal))
        {z : E | ω z ≠ ⊤} xp := by
  obtain ⟨x₀, hx₀h, hx₀ω⟩ := hdom
  have hF : InGamma0 (tiltedObj ω h lam t) := by
    have hsum := hω.add_of_exists_ne_top (hh.smul_pos hlam)
      ⟨x₀, interior_subset hx₀ω, coe_mul_ne_top hx₀h (hh.ne_bot x₀)⟩
    have heq : tiltedObj ω h lam t =
        fun x ↦ (ω x + (lam : EReal) * h x) + ((⟪x, -t⟫_ℝ + 0 : ℝ) : EReal) := by
      funext x; simp [tiltedObj, sub_eq_add_neg, ← EReal.coe_neg, real_inner_comm]
    rw [heq]; exact hsum.add_affine (-t) 0
  have hcoer : VariationalAnalysis.IsCoercive (tiltedObj ω h lam t) := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]; intro M
    obtain ⟨R, hR⟩ := exists_uniform_coercive_tilted hh hsup hlam ‖t‖ M; exact ⟨R, hR t le_rfl⟩
  obtain ⟨xp, hxp_min⟩ := hF.exists_isMinOn_of_isCoercive hcoer
  obtain ⟨⟨_, hxp_int⟩, hsubp⟩ :=
    subdiff_and_interior_of_isMinOn_tilted hω hleg hh ⟨x₀, hx₀h, hx₀ω⟩ hlam hxp_min
  refine ⟨xp, ⟨interior_subset hxp_int, fun z _ ↦ hxp_min (mem_univ z)⟩, fun y ⟨_, hy_min⟩ ↦ ?_⟩
  obtain ⟨⟨_, hy_int⟩, hsub_y⟩ := subdiff_and_interior_of_isMinOn_tilted hω hleg hh ⟨x₀, hx₀h, hx₀ω⟩
    hlam ((isMinOn_tilted_effDom_iff_univ hh hlam).mp hy_min)
  by_contra hne
  have hmono_h := le_of_mul_le_mul_left (by simpa only [innerₗ_apply_apply, real_inner_smul_right]
    using TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ E) hsubp hsub_y) (inv_pos.2 hlam)
  have hlt := (hω.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential.mp
    hleg.isEssentiallyStrictlyConvex)
    ((mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hy_int).mpr rfl)
    ((mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hxp_int).mpr rfl) hne
  rw [inner_sub_right, inner_sub_right] at hmono_h; rw [inner_sub_right] at hlt; linarith

theorem legendreProxTilted_spec (t : E) :
    legendreProxTilted ω h lam t ∈ {z : E | ω z ≠ ⊤} ∧
      IsMinOn (fun z : E ↦ ω z + (lam : EReal) * h z - ((⟪t, z⟫_ℝ : ℝ) : EReal))
        {z : E | ω z ≠ ⊤} (legendreProxTilted ω h lam t) := by
  obtain ⟨xp, hxp, _⟩ := existsUnique_isMinOn_legendreProxTiltedObj hω hleg hsup hh hdom hlam t
  have hex : ∃ x : E, x ∈ {z : E | ω z ≠ ⊤} ∧ IsMinOn (tiltedObj ω h lam t) {z : E | ω z ≠ ⊤} x :=
    ⟨xp, hxp⟩
  unfold legendreProxTilted; rw [dite_eq_left hex]; exact hex.choose_spec

theorem isMinOn_legendreProxTilted (t : E) :
    IsMinOn (fun z : E ↦ ω z + (lam : EReal) * h z - ((⟪t, z⟫_ℝ : ℝ) : EReal))
      {z : E | ω z ≠ ⊤} (legendreProxTilted ω h lam t) :=
  (legendreProxTilted_spec hω hleg hsup hh hdom hlam t).2

theorem legendreProxTilted_eq_of_isMinOn {t x : E} (hxω : x ∈ {z : E | ω z ≠ ⊤})
    (hmin : IsMinOn (fun z : E ↦ ω z + (lam : EReal) * h z - ((⟪t, z⟫_ℝ : ℝ) : EReal))
      {z : E | ω z ≠ ⊤} x) : legendreProxTilted ω h lam t = x := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_legendreProxTiltedObj hω hleg hsup hh hdom hlam t
  exact (huniq _ (legendreProxTilted_spec hω hleg hsup hh hdom hlam t)).trans
    (huniq x ⟨hxω, hmin⟩).symm

private lemma tilted_props (t : E) :
    legendreProxTilted ω h lam t ∈ {z : E | h z ≠ ⊤} ∩ interior {z : E | ω z ≠ ⊤} ∧
      lam⁻¹ • (t - gradient (fun z ↦ (ω z).toReal) (legendreProxTilted ω h lam t)) ∈
        subdifferential (innerₗ E) h (legendreProxTilted ω h lam t) :=
  subdiff_and_interior_of_isMinOn_tilted hω hleg hh hdom hlam
    ((isMinOn_tilted_effDom_iff_univ hh hlam).mp
      (isMinOn_legendreProxTilted hω hleg hsup hh hdom hlam t))

theorem legendreProxTilted_mem_effDom (t : E) : legendreProxTilted ω h lam t ∈ {z : E | h z ≠ ⊤} :=
  (tilted_props hω hleg hsup hh hdom hlam t).1.1

theorem legendreProxTilted_mem_interior (t : E) :
    legendreProxTilted ω h lam t ∈ interior {z : E | ω z ≠ ⊤} :=
  (tilted_props hω hleg hsup hh hdom hlam t).1.2

theorem subdiff_mem_of_legendreProxTilted (t : E) :
    lam⁻¹ • (t - gradient (fun z ↦ (ω z).toReal) (legendreProxTilted ω h lam t)) ∈
      subdifferential (innerₗ E) h (legendreProxTilted ω h lam t) :=
  (tilted_props hω hleg hsup hh hdom hlam t).2

/-- Converse first-order optimality characterization for `legendreProxTilted`. -/
theorem legendreProxTilted_eq_of_subdiff {t x : E} (hx : x ∈ interior {z : E | ω z ≠ ⊤})
    (hsub : lam⁻¹ • (t - gradient (fun z ↦ (ω z).toReal) x) ∈ subdifferential (innerₗ E) h x) :
    legendreProxTilted ω h lam t = x := by
  have ht_sub : t ∈ subdifferential (innerₗ E) (ω + fun z ↦ (lam : EReal) * h z) x :=
    TauCeti.subdifferential_add_subset (innerₗ E) ω (fun z ↦ (lam : EReal) * h z) x
      ⟨gradient (fun z ↦ (ω z).toReal) x,
        (mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hx).mpr rfl,
        t - gradient (fun z ↦ (ω z).toReal) x, (mem_subdifferential_smul_pos_iff hlam).mpr hsub,
        add_sub_cancel _ _⟩
  have h0_sub : (0 : E) ∈ subdifferential (innerₗ E)
      (fun z ↦ (ω z + (lam : EReal) * h z) + ((innerₗ E z (-t) + 0 : ℝ) : EReal)) x :=
    (TauCeti.mem_subdifferential_add_affine_iff (innerₗ E) (-t) 0).mpr (by simpa using ht_sub)
  refine legendreProxTilted_eq_of_isMinOn hω hleg hsup hh hdom hlam (interior_subset hx)
    (isMinOn_iff.mpr fun z _ ↦ ?_)
  simpa only [map_zero, EReal.coe_zero, add_zero, sub_eq_add_neg, ← EReal.coe_neg,
    innerₗ_apply_apply, inner_neg_right, real_inner_comm] using
    TauCeti.add_le_of_mem_subdifferential (innerₗ E) h0_sub z

/-- Fixed-point characterization: at $t = \nabla\omega(x^\star) - \lambda g^\star$ with
$-g^\star \in \partial h(x^\star)$, `legendreProxTilted ω h lam t = x*`. -/
theorem legendreProxTilted_grad_sub_smul_eq {x g : E} (hx : x ∈ interior {z : E | ω z ≠ ⊤})
    (hg : -g ∈ subdifferential (innerₗ E) h x) :
    legendreProxTilted ω h lam (gradient (fun z ↦ (ω z).toReal) x - lam • g) = x := by
  refine legendreProxTilted_eq_of_subdiff hω hleg hsup hh hdom hlam hx ?_
  rwa [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/-- **Parametric continuity**: `t ↦ legendreProxTilted ω h lam t` is continuous on $E$. -/
theorem continuous_legendreProxTilted : Continuous (legendreProxTilted ω h lam) := by
  obtain ⟨x₀, hx₀h, hx₀ω⟩ := hdom
  let F : E → EReal := fun w ↦ ω w + (lam : EReal) * h w
  have hF := hω.add_of_exists_ne_top (hh.smul_pos hlam)
    ⟨x₀, interior_subset hx₀ω, coe_mul_ne_top hx₀h (hh.ne_bot x₀)⟩
  rw [continuous_iff_continuousAt]; intro t₀
  set B : ℝ := ‖t₀‖ + 1
  obtain ⟨R, hR⟩ := exists_uniform_coercive_tilted hh hsup hlam B
    ((ω x₀).toReal + lam * (h x₀).toReal + B * ‖x₀‖ + 1)
  have hball_mem : ∀ t ∈ closedBall t₀ 1, legendreProxTilted ω h lam t ∈ closedBall (0 : E) R := by
    intro t ht
    have htn : ‖t‖ ≤ B := by
      have : ‖t - t₀‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using ht
      linarith [norm_le_norm_add_norm_sub' t t₀]
    by_contra hnot
    have htop_le : (((ω x₀).toReal + lam * (h x₀).toReal + B * ‖x₀‖ + 1 : ℝ) : EReal) ≤
        F x₀ - ((⟪t, x₀⟫_ℝ : ℝ) : EReal) :=
      (hR t htn _ (le_of_lt (not_le.mp (by simpa [mem_closedBall_zero_iff] using hnot)))).trans
        (isMinOn_iff.mp (isMinOn_legendreProxTilted hω hleg hsup hh ⟨x₀, hx₀h, hx₀ω⟩ hlam t)
          x₀ (interior_subset hx₀ω))
    have hF_eq : F x₀ - ((⟪t, x₀⟫_ℝ : ℝ) : EReal) =
        (((ω x₀).toReal + lam * (h x₀).toReal - ⟪t, x₀⟫_ℝ : ℝ) : EReal) := by
      dsimp only [F]
      rw [← EReal.coe_toReal (interior_subset hx₀ω) (hω.ne_bot x₀),
        ← EReal.coe_toReal hx₀h (hh.ne_bot x₀), ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
      simp only [EReal.toReal_coe]
    rw [hF_eq, EReal.coe_le_coe_iff] at htop_le
    linarith [(abs_le.mp (abs_real_inner_le_norm t x₀)).1,
      mul_le_mul_of_nonneg_right htn (norm_nonneg x₀)]
  refine (isCompact_closedBall (0 : E) R).tendsto_nhds_of_unique_mapClusterPt
    (Filter.eventually_of_mem (closedBall_mem_nhds t₀ zero_lt_one) hball_mem) fun xb _ hxb ↦ ?_
  obtain ⟨u, hTu, hu⟩ := hxb.exists_seq_tendsto
  have hxb_min : IsMinOn (tiltedObj ω h lam t₀) univ xb := by
    rw [isMinOn_iff]; intro z _
    rcases eq_or_ne (F z) ⊤ with hz_top | hz_fin
    · change F xb - _ ≤ F z - _; rw [hz_top, EReal.top_sub_coe]; exact le_top
    · have hle_seq : ∀ n, F (legendreProxTilted ω h lam (u n)) ≤
          (((F z).toReal + ⟪u n, legendreProxTilted ω h lam (u n) - z⟫_ℝ : ℝ) : EReal) := fun n ↦ by
        have hm := isMinOn_iff.mp ((isMinOn_tilted_effDom_iff_univ hh hlam).mp
          (isMinOn_legendreProxTilted hω hleg hsup hh ⟨x₀, hx₀h, hx₀ω⟩ hlam (u n))) z (mem_univ z)
        have hFn_top : F (legendreProxTilted ω h lam (u n)) ≠ ⊤ := fun htop ↦ by
          change F _ - _ ≤ F _ - _ at hm
          rw [htop, EReal.top_sub_coe, sub_eq_add_neg, ← EReal.coe_neg] at hm
          exact (EReal.add_ne_top hz_fin (EReal.coe_ne_top _)) (top_le_iff.mp hm)
        change F _ - _ ≤ F _ - _ at hm
        rw [← EReal.coe_toReal hFn_top (hF.ne_bot _), ← EReal.coe_toReal hz_fin (hF.ne_bot z),
          ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hm
        rw [← EReal.coe_toReal hFn_top (hF.ne_bot _), EReal.coe_le_coe_iff, inner_sub_right]
        linarith
      have hFxb : F xb ≤ (((F z).toReal + ⟪t₀, xb - z⟫_ℝ : ℝ) : EReal) := lsc_le_of_tendsto_le
        hF.lowerSemicontinuous hTu (tendsto_const_nhds.add (hu.inner (hTu.sub tendsto_const_nhds)))
        (Eventually.of_forall hle_seq)
      have hFxb_top : F xb ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hFxb
      rw [← EReal.coe_toReal hFxb_top (hF.ne_bot xb), EReal.coe_le_coe_iff, inner_sub_right] at hFxb
      change F xb - ((⟪t₀, xb⟫_ℝ : ℝ) : EReal) ≤ F z - ((⟪t₀, z⟫_ℝ : ℝ) : EReal)
      rw [← EReal.coe_toReal hFxb_top (hF.ne_bot xb), ← EReal.coe_toReal hz_fin (hF.ne_bot z),
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  obtain ⟨⟨_, hxb_int⟩, _⟩ :=
    subdiff_and_interior_of_isMinOn_tilted hω hleg hh ⟨x₀, hx₀h, hx₀ω⟩ hlam hxb_min
  exact (legendreProxTilted_eq_of_isMinOn hω hleg hsup hh ⟨x₀, hx₀h, hx₀ω⟩ hlam
    (interior_subset hxb_int) (fun z _ ↦ hxb_min (mem_univ z))).symm
end TiltedProxAPI

section ProxAPI
variable {ω φ : E → EReal} (hω : InGamma0 ω) (hleg : IsLegendre ω) (hsup : IsSupercoercive ω)
  (hφ : InGamma0 φ) (hdom : ({x : E | φ x ≠ ⊤} ∩ interior {z : E | ω z ≠ ⊤}).Nonempty)
  {w : E} (hw : w ∈ interior {z : E | ω z ≠ ⊤}) {lam : ℝ} (hlam : 0 < lam)

include hω hleg hφ hw hlam in
private lemma isMinOn_legendreProxObj_iff_tilted {x : E} (hx : x ∈ {z : E | ω z ≠ ⊤}) :
    IsMinOn (fun z : E ↦ φ z + ((lam⁻¹ : ℝ) : EReal) * (erealBregmanDiv ω z w : EReal))
        {z : E | ω z ≠ ⊤} x ↔
      IsMinOn (tiltedObj ω φ lam (gradient (fun u ↦ (ω u).toReal) w)) {z : E | ω z ≠ ⊤} x := by
  have hdw := differentiableAt_toReal_of_isLegendre hω hleg w hw
  have hrel : ∀ z ∈ {u : E | ω u ≠ ⊤},
      (lam : EReal) * (φ z + ((lam⁻¹ : ℝ) : EReal) * (erealBregmanDiv ω z w : EReal)) =
        tiltedObj ω φ lam (gradient (fun u ↦ (ω u).toReal) w) z +
          ((⟪gradient (fun u ↦ (ω u).toReal) w, w⟫_ℝ - (ω w).toReal : ℝ) : EReal) := fun z hz ↦ by
    rcases eq_or_ne (φ z) ⊤ with hφt | hφf
    · rw [tiltedObj, hφt,
        EReal.top_add_of_ne_bot (by rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _),
        EReal.coe_mul_top_of_pos hlam, EReal.add_top_of_ne_bot (hω.ne_bot z), EReal.top_sub_coe,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    · rw [tiltedObj, ← EReal.coe_toReal hφf (hφ.ne_bot z), ← EReal.coe_toReal hz (hω.ne_bot z),
        erealBregmanDiv_eq_inner hdw z, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul,
        ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add,
        EReal.coe_eq_coe_iff, inner_sub_right]; field_simp [hlam.ne']; ring
  have hiff : ∀ z ∈ {u : E | ω u ≠ ⊤},
      φ x + ((lam⁻¹ : ℝ) : EReal) * (erealBregmanDiv ω x w : EReal) ≤
        φ z + ((lam⁻¹ : ℝ) : EReal) * (erealBregmanDiv ω z w : EReal) ↔
      tiltedObj ω φ lam (gradient (fun u ↦ (ω u).toReal) w) x ≤
        tiltedObj ω φ lam (gradient (fun u ↦ (ω u).toReal) w) z := fun z hz ↦ by
    rw [← EReal.coe_mul_le_coe_mul_iff hlam, hrel x hx, hrel z hz]
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right
  exact ⟨fun hm z hz ↦ (hiff z hz).mp (hm hz), fun hm z hz ↦ (hiff z hz).mpr (hm hz)⟩

include hω hleg hsup hφ hdom hw hlam
/-- Existence and uniqueness of the minimizer of
$\min_{x \in \mathrm{dom}\,\omega} \{\varphi(x) + \lambda^{-1} D_\omega(x, w)\}$. -/
theorem existsUnique_isMinOn_legendreProxObj :
    ∃! xp : E, xp ∈ {z : E | ω z ≠ ⊤} ∧
      IsMinOn (fun z : E ↦ φ z + ((lam⁻¹ : ℝ) : EReal) * (erealBregmanDiv ω z w : EReal))
        {z : E | ω z ≠ ⊤} xp := by
  obtain ⟨xp, ⟨hxpω, hxp_min⟩, huniq⟩ := existsUnique_isMinOn_legendreProxTiltedObj hω hleg hsup
    hφ hdom hlam (gradient (fun u ↦ (ω u).toReal) w)
  exact ⟨xp, ⟨hxpω, (isMinOn_legendreProxObj_iff_tilted hω hleg hφ hw hlam hxpω).mpr hxp_min⟩,
    fun y ⟨hyω, hy_min⟩ ↦
      huniq y ⟨hyω, (isMinOn_legendreProxObj_iff_tilted hω hleg hφ hw hlam hyω).mp hy_min⟩⟩

private lemma legendreProx_eq_tilted :
    legendreProx ω φ lam w = legendreProxTilted ω φ lam (gradient (fun u ↦ (ω u).toReal) w) := by
  obtain ⟨xp, hxp, _⟩ := existsUnique_isMinOn_legendreProxObj hω hleg hsup hφ hdom hw hlam
  have hex : ∃ x : E, x ∈ {z : E | ω z ≠ ⊤} ∧
      IsMinOn (fun z : E ↦ φ z + ((lam⁻¹ : ℝ) : EReal) * (erealBregmanDiv ω z w : EReal))
        {z : E | ω z ≠ ⊤} x := ⟨xp, hxp⟩
  have hp_spec : legendreProx ω φ lam w ∈ {z : E | ω z ≠ ⊤} ∧
      IsMinOn (fun z : E ↦ φ z + ((lam⁻¹ : ℝ) : EReal) * (erealBregmanDiv ω z w : EReal))
        {z : E | ω z ≠ ⊤} (legendreProx ω φ lam w) := by
    unfold legendreProx; rw [dite_eq_left hex]; exact hex.choose_spec
  exact (legendreProxTilted_eq_of_isMinOn hω hleg hsup hφ hdom hlam hp_spec.1
    ((isMinOn_legendreProxObj_iff_tilted hω hleg hφ hw hlam hp_spec.1).mp hp_spec.2)).symm

theorem legendreProx_mem_effDom : legendreProx ω φ lam w ∈ {z : E | φ z ≠ ⊤} :=
  legendreProx_eq_tilted hω hleg hsup hφ hdom hw hlam ▸
    legendreProxTilted_mem_effDom hω hleg hsup hφ hdom hlam _

theorem legendreProx_mem_interior : legendreProx ω φ lam w ∈ interior {z : E | ω z ≠ ⊤} :=
  legendreProx_eq_tilted hω hleg hsup hφ hdom hw hlam ▸
    legendreProxTilted_mem_interior hω hleg hsup hφ hdom hlam _

theorem isMinOn_legendreProx :
    IsMinOn (fun z : E ↦ φ z + ((lam⁻¹ : ℝ) : EReal) * (erealBregmanDiv ω z w : EReal))
      {z : E | ω z ≠ ⊤} (legendreProx ω φ lam w) :=
  legendreProx_eq_tilted hω hleg hsup hφ hdom hw hlam ▸
    (isMinOn_legendreProxObj_iff_tilted hω hleg hφ hw hlam
      (interior_subset (legendreProxTilted_mem_interior hω hleg hsup hφ hdom hlam _))).mpr
      (isMinOn_legendreProxTilted hω hleg hsup hφ hdom hlam _)

theorem legendreProx_eq_of_isMinOn {x : E} (hxω : x ∈ {z : E | ω z ≠ ⊤})
    (hmin : IsMinOn (fun z : E ↦ φ z + ((lam⁻¹ : ℝ) : EReal) * (erealBregmanDiv ω z w : EReal))
      {z : E | ω z ≠ ⊤} x) : legendreProx ω φ lam w = x :=
  (legendreProx_eq_tilted hω hleg hsup hφ hdom hw hlam).symm ▸
    legendreProxTilted_eq_of_isMinOn hω hleg hsup hφ hdom hlam hxω
      ((isMinOn_legendreProxObj_iff_tilted hω hleg hφ hw hlam hxω).mp hmin)

/-- First-order optimality condition:
$\lambda^{-1}(\nabla\omega(w) - \nabla\omega(x^+)) \in \partial\varphi(x^+)$. -/
theorem subdiff_mem_of_legendreProx :
    lam⁻¹ • (gradient (fun z ↦ (ω z).toReal) w -
        gradient (fun z ↦ (ω z).toReal) (legendreProx ω φ lam w)) ∈
      subdifferential (innerₗ E) φ (legendreProx ω φ lam w) :=
  legendreProx_eq_tilted hω hleg hsup hφ hdom hw hlam ▸
    subdiff_mem_of_legendreProxTilted hω hleg hsup hφ hdom hlam _

/-- Converse first-order characterization of the Bregman proximal map. -/
theorem legendreProx_eq_of_subdiff {x : E} (hx : x ∈ interior {z : E | ω z ≠ ⊤})
    (hsub : lam⁻¹ • (gradient (fun z ↦ (ω z).toReal) w - gradient (fun z ↦ (ω z).toReal) x) ∈
      subdifferential (innerₗ E) φ x) : legendreProx ω φ lam w = x :=
  (legendreProx_eq_tilted hω hleg hsup hφ hdom hw hlam).symm ▸
    legendreProxTilted_eq_of_subdiff hω hleg hsup hφ hdom hlam hx hsub

/-- Mirror-descent identification: evaluating `legendreProxTilted` at $\nabla\omega(w) - \lambda g$
yields the Bregman proximal step for $x \mapsto \langle g, x\rangle + \varphi(x)$. -/
theorem legendreProxTilted_eq_legendreProx (g : E) :
    legendreProxTilted ω φ lam (gradient (fun z ↦ (ω z).toReal) w - lam • g) =
      legendreProx ω (fun x ↦ ((⟪g, x⟫_ℝ : ℝ) : EReal) + φ x) lam w := by
  have heq : (fun x ↦ ((⟪g, x⟫_ℝ : ℝ) : EReal) + φ x) =
      fun x ↦ φ x + ((innerₗ E x g + 0 : ℝ) : EReal) := by
    funext x; rw [add_comm, add_zero, innerₗ_apply_apply, real_inner_comm]
  have hφ' : InGamma0 (fun x ↦ ((⟪g, x⟫_ℝ : ℝ) : EReal) + φ x) := by
    rw [heq]; exact hφ.add_affine g 0
  have hdom' : ({x : E | ((⟪g, x⟫_ℝ : ℝ) : EReal) + φ x ≠ ⊤} ∩
      interior {z : E | ω z ≠ ⊤}).Nonempty :=
    let ⟨x₀, hx₀φ, hx₀ω⟩ := hdom; ⟨x₀, EReal.add_ne_top (EReal.coe_ne_top _) hx₀φ, hx₀ω⟩
  set xp : E := legendreProxTilted ω φ lam (gradient (fun z ↦ (ω z).toReal) w - lam • g)
  have hsub_φ : lam⁻¹ • (gradient (fun z ↦ (ω z).toReal) w - gradient (fun z ↦ (ω z).toReal) xp) ∈
      subdifferential (innerₗ E) (fun x ↦ ((⟪g, x⟫_ℝ : ℝ) : EReal) + φ x) xp := by
    rw [heq, TauCeti.mem_subdifferential_add_affine_iff (innerₗ E) g 0]
    rw [show lam⁻¹ • (gradient (fun z ↦ (ω z).toReal) w - gradient (fun z ↦ (ω z).toReal) xp) - g =
      lam⁻¹ • (gradient (fun z ↦ (ω z).toReal) w - lam • g - gradient (fun z ↦ (ω z).toReal) xp)
      by rw [smul_sub, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]; abel]
    exact subdiff_mem_of_legendreProxTilted hω hleg hsup hφ hdom hlam _
  exact (legendreProx_eq_of_subdiff hω hleg hsup hφ' hdom' hw hlam
    (legendreProxTilted_mem_interior hω hleg hsup hφ hdom hlam _) hsub_φ).symm
end ProxAPI
end BregmanProx

/-! ### Regularity Bridges for $\Gamma_0$ and Convex Functions -/

section RegularityBridges
/-- **Closed graph of $\partial h$ for $h \in \Gamma_0(E)$**. -/
theorem mem_subdifferential_of_tendsto_inGamma0 {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {l : Filter ι} [l.NeBot] {h : E → EReal} (hh : InGamma0 h)
    {x ξ : ι → E} {x₀ ξ₀ : E} (hx : Tendsto x l (𝓝 x₀)) (hξ : Tendsto ξ l (𝓝 ξ₀))
    (hmem : ∀ᶠ k in l, ξ k ∈ subdifferential (innerₗ E) h (x k)) :
    ξ₀ ∈ subdifferential (innerₗ E) h x₀ := by
  have hbound : ∀ z : E, h z ≠ ⊤ → h x₀ ≤ (((h z).toReal - ⟪z - x₀, ξ₀⟫_ℝ : ℝ) : EReal) :=
    fun z hz ↦ lsc_le_of_tendsto_le hh.lowerSemicontinuous hx
      (tendsto_const_nhds.sub ((tendsto_const_nhds.sub hx).inner hξ))
      (hmem.mono fun k hk ↦ by
        have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hk hz
        rw [innerₗ_apply_apply] at h1
        rw [← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hk)
          (hh.ne_bot (x k)), EReal.coe_le_coe_iff]; linarith)
  obtain ⟨z₀, hz₀⟩ := hh.exists_ne_top
  have hx₀_top := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hbound z₀ hz₀)
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hh.ne_bot hx₀_top).mpr
    fun z hz ↦ ?_
  have hle := hbound z hz
  rw [← EReal.coe_toReal hx₀_top (hh.ne_bot x₀), EReal.coe_le_coe_iff] at hle
  rw [innerₗ_apply_apply]; linarith

/-- **Radial continuity along closed segments in $\mathrm{dom}\,F$** for $F \in \Gamma_0(E)$. -/
theorem continuousOn_toReal_lineMap_of_inGamma0 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → EReal} (hF : InGamma0 F) {x y : E}
    (hx : x ∈ {z : E | F z ≠ ⊤}) (hy : y ∈ {z : E | F z ≠ ⊤}) :
    ContinuousOn (fun t : ℝ ↦ (F ((1 - t) • x + t • y)).toReal) (Icc 0 1) := by
  let g : ℝ → ℝ := fun t ↦ (F ((1 - t) • x + t • y)).toReal
  have hdom_seg : ∀ t ∈ Icc (0 : ℝ) 1, F ((1 - t) • x + t • y) ≠ ⊤ := fun t ht ↦
    TauCeti.convex_setOf_ne_top hF.convex_epigraph hx hy (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)
  have hg_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) g := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hcomb : (1 - (a * t₁ + b * t₂)) • x + (a * t₁ + b * t₂) • y =
        a • ((1 - t₁) • x + t₁ • y) + b • ((1 - t₂) • x + t₂ • y) := by
      rw [show 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) by linear_combination hab.symm,
        add_smul, add_smul, smul_add, smul_add, mul_smul, mul_smul, mul_smul, mul_smul]; abel
    simpa only [g, smul_eq_mul, hcomb] using (TauCeti.convexOn_toReal hF.convex_epigraph
      hF.ne_bot).2 (hdom_seg t₁ ht₁) (hdom_seg t₂ ht₂) ha hb hab
  have hg_lsc : LowerSemicontinuousOn g (Icc (0 : ℝ) 1) := fun t ht r hr ↦ by
    have hlt : (r : EReal) < F ((1 - t) • x + t • y) := by
      rw [← EReal.coe_toReal (hdom_seg t ht) (hF.ne_bot _), EReal.coe_lt_coe_iff]; exact hr
    filter_upwards [nhdsWithin_le_nhds ((hF.lowerSemicontinuous.comp
      (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) • x + s • y)) t (r : EReal) hlt),
      self_mem_nhdsWithin] with s hs_lt hs_mem
    have hs_lt' : (r : EReal) < F ((1 - s) • x + s • y) := hs_lt
    rwa [← EReal.coe_toReal (hdom_seg s hs_mem) (hF.ne_bot _), EReal.coe_lt_coe_iff] at hs_lt'
  have hle_chord : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ (1 - t) * g 0 + t * g 1 := fun t ht ↦ by
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one] using
      hg_conv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hchord : Continuous (fun s : ℝ ↦ (1 - s) * g 0 + s * g 1) := by fun_prop
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * g 0 + t * g 1 = g t →
      ContinuousWithinAt g (Icc 0 1) t := fun t ht heq ↦
    continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr ⟨hg_lsc t ht, fun r hr ↦ by
      have hlim : Tendsto (fun s : ℝ ↦ (1 - s) * g 0 + s * g 1) (𝓝[Icc 0 1] t) (𝓝 (g t)) :=
        heq ▸ (hchord.continuousWithinAt (s := Icc 0 1) (x := t)).tendsto
      filter_upwards [hlim.eventually (gt_mem_nhds hr), self_mem_nhdsWithin] with s hs_lt hs_mem
      exact (hle_chord s hs_mem).trans_lt hs_lt⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · exact hend 0 ht (by ring)
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · exact hend 1 ht (by ring)
  exact (hg_conv.continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds (by rw [interior_Icc]; exact ⟨ht0, ht1⟩))).continuousWithinAt

/-- **Automatic continuity of the gradient of a differentiable convex function on an open set** on
any real Hilbert space. -/
theorem continuousOn_gradient_of_convexOn_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : Set E} {f : E → ℝ} (hU : IsOpen U)
    (hf : ConvexOn ℝ U f) (hdiff : ∀ x ∈ U, DifferentiableAt ℝ f x) :
    ContinuousOn (gradient f) U :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn <|
    hf.continuousOn_fderiv hU fun x hx ↦ (hdiff x hx).differentiableWithinAt
end RegularityBridges

/-! ### Nontrivial Witnesses -/

section Witnesses
/-- Explicit formula for the Bregman divergence of $\frac{1}{2}\|\cdot\|^2$. -/
theorem erealBregmanDiv_halfNormSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    erealBregmanDiv (VariationalAnalysis.halfNormSq : E → EReal) x y =
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  have heq : (fun z : E ↦ ((VariationalAnalysis.halfNormSq : E → EReal) z).toReal) =
      fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    funext z; rw [VariationalAnalysis.toReal_halfNormSq, one_div]
  rw [erealBregmanDiv_def, heq, bregmanDivergence_half_norm_sq]

/-- Positive witness: `legendreProx halfNormSq (fun _ ↦ 0) lam w = w` for every `lam > 0`. -/
theorem legendreProx_halfNormSq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {lam : ℝ} (hlam : 0 < lam) (w : E) :
    legendreProx (VariationalAnalysis.halfNormSq : E → EReal) (fun _ : E ↦ (0 : EReal)) lam w =
      w := by
  have hw_int : w ∈ interior {z : E | (VariationalAnalysis.halfNormSq : E → EReal) z ≠ ⊤} := by
    rw [eq_univ_of_forall (s := {z : E | (VariationalAnalysis.halfNormSq : E → EReal) z ≠ ⊤})
      VariationalAnalysis.halfNormSq_ne_top, interior_univ]; exact mem_univ w
  refine legendreProx_eq_of_isMinOn VariationalAnalysis.inGamma0_halfNormSq
    VariationalAnalysis.isLegendre_halfNormSq VariationalAnalysis.isSupercoercive_halfNormSq
    VariationalAnalysis.inGamma0_const_zero ⟨w, EReal.zero_ne_top, hw_int⟩ hw_int hlam
    (VariationalAnalysis.halfNormSq_ne_top w) (isMinOn_iff.mpr fun z _ ↦ ?_)
  rw [erealBregmanDiv_self, erealBregmanDiv_halfNormSq, zero_add, zero_add, ← EReal.coe_mul,
    ← EReal.coe_mul, EReal.coe_le_coe_iff, mul_zero]; positivity

/-- On any nontrivial real inner product space, the constant zero functional is not
supercoercive. -/
theorem not_isSupercoercive_const_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ¬ VariationalAnalysis.IsSupercoercive (fun _ : E ↦ (0 : EReal)) :=
  VariationalAnalysis.not_isSupercoercive_const_zero

/-- On any nontrivial real inner product space, the constant zero functional is not Legendre. -/
theorem not_isLegendre_const_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ¬ VariationalAnalysis.IsLegendre (fun _ : E ↦ (0 : EReal)) :=
  VariationalAnalysis.not_isLegendre_const_zero

/-- On any real inner product space, the effective domain of the Fenchel conjugate of the constant
zero functional is the singleton $\{0\}$. -/
theorem fenchelConjugate_const_zero_ne_top_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    fenchelConjugate (innerₗ E) (fun _ : E ↦ (0 : EReal)) u ≠ ⊤ ↔ u = 0 := by
  rw [VariationalAnalysis.fenchelConjugate_const_zero]
  by_cases hu : u = 0
  · subst hu; simp
  · rw [VariationalAnalysis.charIndicator_of_notMem (S := ({0} : Set E)) (by simpa using hu)]
    simp [hu]

/-- On any nontrivial real inner product space, there is a unit vector $e$ at which the Bregman
divergence of the constant zero functional vanishes: $D_0(e, 0) = 0$. -/
theorem exists_unit_erealBregmanDiv_const_zero_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ e : E, ‖e‖ = 1 ∧ erealBregmanDiv (fun _ : E ↦ (0 : EReal)) e 0 = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, by rw [erealBregmanDiv_def, bregmanDivergence_def]; simp⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']

/-- On any nontrivial real inner product space, the right Bregman sublevel set
$\{z \in \mathrm{int}(\mathrm{dom}\,0) : D_0(0, z) \le 0\} = E$ is noncompact. -/
theorem not_isCompact_bregmanRightSublevel_const_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ¬ IsCompact {z : E | z ∈ interior {w : E | (fun _ : E ↦ (0 : EReal)) w ≠ ⊤} ∧
      erealBregmanDiv (fun _ : E ↦ (0 : EReal)) 0 z ≤ 0} := by
  intro hcomp
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hcomp.isBounded
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set z : E := ((max R 0 + 1) / ‖v‖) • v
  have hz_mem : z ∈ {w : E | w ∈ interior {u : E | (fun _ : E ↦ (0 : EReal)) u ≠ ⊤} ∧
      erealBregmanDiv (fun _ : E ↦ (0 : EReal)) 0 w ≤ 0} := by
    refine ⟨?_, by rw [erealBregmanDiv_def, bregmanDivergence_def]; simp⟩
    rw [eq_univ_of_forall (s := {u : E | (fun _ : E ↦ (0 : EReal)) u ≠ ⊤})
      (fun _ ↦ EReal.zero_ne_top), interior_univ]
    exact mem_univ z
  have hz_le : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hz_mem
  have hz_norm : ‖z‖ = max R 0 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (max R 0 + 1) / ‖v‖),
      div_mul_cancel₀ _ hvn.ne']
  linarith [le_max_left R 0]

/-- Sharpness witness for `IsLegendre`: the zero functional on $\mathbb{R}$ lies in $\Gamma_0$,
fails `IsLegendre`, and has vanishing Bregman divergence between distinct points $1 \ne 0$. -/
theorem erealBregmanDiv_const_zero_one_zero :
    InGamma0 (fun _ : ℝ ↦ (0 : EReal)) ∧ ¬ IsLegendre (fun _ : ℝ ↦ (0 : EReal)) ∧
      erealBregmanDiv (fun _ : ℝ ↦ (0 : EReal)) 1 0 = 0 ∧ (1 : ℝ) ≠ 0 :=
  ⟨VariationalAnalysis.inGamma0_const_zero, VariationalAnalysis.not_isLegendre_const_zero,
    by rw [erealBregmanDiv_def, bregmanDivergence_def]; simp, one_ne_zero⟩
end Witnesses

end PaperLib.Optimization
