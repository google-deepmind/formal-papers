/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ConvexEnvelope
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Semicontinuity.Basic

import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Convex Envelopes over Nonconvex Domains, Carathéodory Attainment, and Polytope-Union Support

Coordinate-free theory of convex minorants and convex envelopes of real-valued functions on a
possibly nonconvex domain `S : Set E` (extended to `convexHull ℝ S`), with finite-dimensional
Carathéodory attainment, affine-minorant representation, interior subgradient existence, and global
affine-minorant attainment for Lipschitz functions on finite unions of convex polytopes.

## Main declarations

* `Convex.IsConvexMinorantOf`, `Convex.IsConvexEnvelopeOf`, `Convex.convexEnvelopeOf`,
  `Convex.isConvexMinorantOf_of_convex`, `Convex.isConvexEnvelopeOf_of_convex`,
  `Convex.convexOn_convexEnvelopeOf`, `Convex.isConvexEnvelopeOf_convexEnvelopeOf`,
  `Convex.IsConvexEnvelopeOf.eqOn_convexEnvelopeOf`.
* `Convex.exists_caratheodory_convexEnvelopeOf`, `Convex.isClosed_epigraph_convexEnvelopeOf`,
  `Convex.lowerSemicontinuousOn_convexEnvelopeOf`, `Convex.convexEnvelopeOf_eq_sSup_affine`,
  `Convex.convexEnvelopeOf_eq_sSup_affine_prod`.
* `Convex.exists_affine_minorant_eq_convexEnvelopeOf_of_mem_interior`,
  `Convex.isGreatest_affine_minorant_of_mem_interior`,
  `Convex.exists_affine_minorant_eq_convexEnvelopeOf_of_biUnion_isPolytope`,
  `Convex.isGreatest_affine_minorant_of_biUnion_isPolytope`.
* `Convex.convexEnvelopeOf_pair_zero_one`,
  `Convex.exists_affine_minorant_eq_convexEnvelopeOf_two_intervals`,
  `Convex.not_exists_affine_minorant_eq_neg_sqrt_zero`.

## References

* Adrian Göß, Jan Krause, Martina Kuchlbauer, Tobias Kuen, *On convex envelopes of bilinear
  terms over polygonal domains*, arXiv:2610.39826 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology

namespace Convex

/-! ### 1. Convex Minorants and Convex Envelope on a Possibly Nonconvex Domain -/

section NonconvexAPI

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
variable {S S₁ S₂ : Set E} {f f₁ f₂ g g₁ g₂ : E → ℝ} {c : ℝ}

/-- `g` is a convex minorant of `f` over a possibly nonconvex domain `S` if `g` is convex on
`convexHull ℝ S` and `g x ≤ f x` for all `x ∈ S`. -/
def IsConvexMinorantOf (S : Set E) (f g : E → ℝ) : Prop :=
  ConvexOn ℝ (convexHull ℝ S) g ∧ ∀ x ∈ S, g x ≤ f x

theorem isConvexMinorantOf_def (S : Set E) (f g : E → ℝ) :
    IsConvexMinorantOf S f g ↔
      ConvexOn ℝ (convexHull ℝ S) g ∧ ∀ x ∈ S, g x ≤ f x := Iff.rfl

theorem IsConvexMinorantOf.const (hc : ∀ x ∈ S, c ≤ f x) :
    IsConvexMinorantOf S f (fun _ ↦ c) := ⟨convexOn_const c (convex_convexHull ℝ S), hc⟩

theorem IsConvexMinorantOf.mono_set (hsub : S₁ ⊆ S₂) (hg : IsConvexMinorantOf S₂ f g) :
    IsConvexMinorantOf S₁ f g :=
  ⟨hg.1.subset (convexHull_mono hsub) (convex_convexHull ℝ S₁), fun x hx ↦ hg.2 x (hsub hx)⟩

theorem IsConvexMinorantOf.mono_fun (hle : ∀ x ∈ S, f₁ x ≤ f₂ x)
    (hg : IsConvexMinorantOf S f₁ g) : IsConvexMinorantOf S f₂ g :=
  ⟨hg.1, fun x hx ↦ (hg.2 x hx).trans (hle x hx)⟩

theorem IsConvexMinorantOf.congr (hf : Set.EqOn f₁ f₂ S)
    (hg : Set.EqOn g₁ g₂ (convexHull ℝ S)) (h₁ : IsConvexMinorantOf S f₁ g₁) :
    IsConvexMinorantOf S f₂ g₂ :=
  ⟨h₁.1.congr hg, fun x hx ↦ by rw [← hg (subset_convexHull ℝ S hx), ← hf hx]; exact h₁.2 x hx⟩

/-- When `S` is convex, `IsConvexMinorantOf S f g` reduces to `IsConvexMinorantOn S f g`. -/
theorem isConvexMinorantOf_of_convex (hS : Convex ℝ S) :
    IsConvexMinorantOf S f g ↔ IsConvexMinorantOn S f g := by
  rw [isConvexMinorantOf_def, isConvexMinorantOn_def, hS.convexHull_eq]

@[simp] theorem isConvexMinorantOf_empty (f g : E → ℝ) : IsConvexMinorantOf (∅ : Set E) f g :=
  ⟨⟨convex_convexHull ℝ ∅, fun _ hx ↦ by simp at hx⟩, fun _ hx ↦ hx.elim⟩

/-- `g` is the convex envelope of `f` over `S` if `g` is a convex minorant of `f` over `S`
dominating every other convex minorant pointwise on `convexHull ℝ S`. -/
def IsConvexEnvelopeOf (S : Set E) (f g : E → ℝ) : Prop :=
  IsConvexMinorantOf S f g ∧ ∀ h, IsConvexMinorantOf S f h → ∀ x ∈ convexHull ℝ S, h x ≤ g x

theorem isConvexEnvelopeOf_def (S : Set E) (f g : E → ℝ) :
    IsConvexEnvelopeOf S f g ↔ IsConvexMinorantOf S f g ∧
      ∀ h, IsConvexMinorantOf S f h → ∀ x ∈ convexHull ℝ S, h x ≤ g x := Iff.rfl

theorem isConvexEnvelopeOf_iff (S : Set E) (f g : E → ℝ) :
    IsConvexEnvelopeOf S f g ↔ (ConvexOn ℝ (convexHull ℝ S) g ∧ ∀ x ∈ S, g x ≤ f x) ∧
      ∀ h, ConvexOn ℝ (convexHull ℝ S) h → (∀ x ∈ S, h x ≤ f x) →
        ∀ x ∈ convexHull ℝ S, h x ≤ g x := by
  simp only [isConvexEnvelopeOf_def, isConvexMinorantOf_def, and_imp]

/-- When `S` is convex, `IsConvexEnvelopeOf S f g` reduces to `IsConvexEnvelopeOn S f g`. -/
theorem isConvexEnvelopeOf_of_convex (hS : Convex ℝ S) :
    IsConvexEnvelopeOf S f g ↔ IsConvexEnvelopeOn S f g := by
  simp only [isConvexEnvelopeOf_def, isConvexEnvelopeOn_def, isConvexMinorantOf_of_convex hS,
    hS.convexHull_eq]

@[simp] theorem isConvexEnvelopeOf_empty (f g : E → ℝ) : IsConvexEnvelopeOf (∅ : Set E) f g := by
  simp [isConvexEnvelopeOf_def]

theorem IsConvexEnvelopeOf.eqOn (h₁ : IsConvexEnvelopeOf S f g₁)
    (h₂ : IsConvexEnvelopeOf S f g₂) : Set.EqOn g₁ g₂ (convexHull ℝ S) :=
  fun x hx ↦ le_antisymm (h₂.2 g₁ h₁.1 x hx) (h₁.2 g₂ h₂.1 x hx)

theorem IsConvexEnvelopeOf.congr (hf : Set.EqOn f₁ f₂ S)
    (hg : Set.EqOn g₁ g₂ (convexHull ℝ S)) (h₁ : IsConvexEnvelopeOf S f₁ g₁) :
    IsConvexEnvelopeOf S f₂ g₂ :=
  ⟨h₁.1.congr hf hg, fun k hk x hx ↦ hg hx ▸ h₁.2 k (hk.congr hf.symm (Set.eqOn_refl k _)) x hx⟩

theorem IsConvexEnvelopeOf.mono_fun (h₁ : IsConvexEnvelopeOf S f₁ g₁)
    (h₂ : IsConvexEnvelopeOf S f₂ g₂) (hle : ∀ x ∈ S, f₁ x ≤ f₂ x) :
    ∀ x ∈ convexHull ℝ S, g₁ x ≤ g₂ x := h₂.2 g₁ (h₁.1.mono_fun hle)

theorem IsConvexEnvelopeOf.mono_set (hsub : S₁ ⊆ S₂) (h₁ : IsConvexEnvelopeOf S₁ f g₁)
    (h₂ : IsConvexEnvelopeOf S₂ f g₂) : ∀ x ∈ convexHull ℝ S₁, g₂ x ≤ g₁ x :=
  h₁.2 g₂ (h₂.1.mono_set hsub)

/-- The canonical convex envelope of `f` over a possibly nonconvex domain `S`, defined pointwise
as the supremum of all convex minorants of `f` over `S`. -/
noncomputable def convexEnvelopeOf (S : Set E) (f : E → ℝ) (x : E) : ℝ :=
  sSup {y : ℝ | ∃ g, IsConvexMinorantOf S f g ∧ g x = y}

theorem convexEnvelopeOf_def (S : Set E) (f : E → ℝ) (x : E) :
    convexEnvelopeOf S f x = sSup {y : ℝ | ∃ g, IsConvexMinorantOf S f g ∧ g x = y} := rfl

theorem convexEnvelopeOf_congr (hf : Set.EqOn f₁ f₂ S) (x : E) :
    convexEnvelopeOf S f₁ x = convexEnvelopeOf S f₂ x := by
  simp only [convexEnvelopeOf_def]; congr 1; ext y
  exact exists_congr fun g ↦ and_congr_left fun _ ↦
    ⟨fun hg ↦ hg.congr hf (Set.eqOn_refl g _), fun hg ↦ hg.congr hf.symm (Set.eqOn_refl g _)⟩

end NonconvexAPI

section NonconvexEnvelopeProps

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {S S₁ S₂ : Set E} {f f₁ f₂ g : E → ℝ}

/-- Jensen upper bound for a convex minorant over a possibly nonconvex domain `S`. -/
theorem IsConvexMinorantOf.le_sum_of_convexComb {ι : Type*} (hg : IsConvexMinorantOf S f g)
    {s : Finset ι} {w : ι → ℝ} {p : ι → E} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hp : ∀ i ∈ s, p i ∈ S) : g (∑ i ∈ s, w i • p i) ≤ ∑ i ∈ s, w i * f (p i) :=
  (hg.1.map_sum_le hw hsum fun i hi ↦ subset_convexHull ℝ S (hp i hi)).trans <|
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hg.2 (p i) (hp i hi)) (hw i hi)

private lemma bddAbove_minorant_values {x : E} (hx : x ∈ convexHull ℝ S) :
    BddAbove {y : ℝ | ∃ g, IsConvexMinorantOf S f g ∧ g x = y} := by
  classical
  rw [convexHull_eq_union_convexHull_finite_subsets] at hx
  obtain ⟨t, hts, hxt⟩ := by simpa only [mem_iUnion, exists_prop] using hx
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hxt
  exact ⟨∑ p ∈ t, w p * f p, fun _ ⟨g, hg, heq⟩ ↦
    heq ▸ hg.le_sum_of_convexComb hw0 hw1 fun p hp ↦ hts (Finset.mem_coe.mpr hp)⟩

private lemma nonempty_minorant_values (hb : BddBelow (f '' S)) (x : E) :
    {y : ℝ | ∃ g, IsConvexMinorantOf S f g ∧ g x = y}.Nonempty :=
  let ⟨m, hm⟩ := hb
  ⟨m, fun _ ↦ m, IsConvexMinorantOf.const fun y hy ↦ hm ⟨y, hy, rfl⟩, rfl⟩

/-- At every `x ∈ S`, if `f` is bounded below on `S`, then `convexEnvelopeOf S f x ≤ f x`. -/
theorem convexEnvelopeOf_le_of_mem (hb : BddBelow (f '' S)) {x : E} (hx : x ∈ S) :
    convexEnvelopeOf S f x ≤ f x :=
  csSup_le (nonempty_minorant_values hb x) fun _ ⟨_, hg, heq⟩ ↦ heq ▸ hg.2 x hx

theorem le_convexEnvelopeOf_of_mem (hg : IsConvexMinorantOf S f g) {x : E}
    (hx : x ∈ convexHull ℝ S) : g x ≤ convexEnvelopeOf S f x :=
  le_csSup (bddAbove_minorant_values hx) ⟨g, hg, rfl⟩

/-- `convexEnvelopeOf S f` is convex on `convexHull ℝ S` whenever `f` is bounded below on `S`. -/
theorem convexOn_convexEnvelopeOf (hb : BddBelow (f '' S)) :
    ConvexOn ℝ (convexHull ℝ S) (convexEnvelopeOf S f) :=
  ⟨convex_convexHull ℝ S, fun _ hx _ hy _ _ ha hb_nn hab ↦
    csSup_le (nonempty_minorant_values hb _) fun _ ⟨_, hg, hgx⟩ ↦ hgx ▸
      (hg.1.2 hx hy ha hb_nn hab).trans <| add_le_add
        (mul_le_mul_of_nonneg_left (le_convexEnvelopeOf_of_mem hg hx) ha)
        (mul_le_mul_of_nonneg_left (le_convexEnvelopeOf_of_mem hg hy) hb_nn)⟩

/-- If `f` is bounded below on `S`, then `convexEnvelopeOf S f` is the convex envelope of `f`. -/
theorem isConvexEnvelopeOf_convexEnvelopeOf (hb : BddBelow (f '' S)) :
    IsConvexEnvelopeOf S f (convexEnvelopeOf S f) :=
  ⟨⟨convexOn_convexEnvelopeOf hb, fun _ hx ↦ convexEnvelopeOf_le_of_mem hb hx⟩,
    fun _ hg _ hx ↦ le_convexEnvelopeOf_of_mem hg hx⟩

/-- Any convex envelope `g` of `f` over `S` agrees with `convexEnvelopeOf S f` on
`convexHull ℝ S`. -/
theorem IsConvexEnvelopeOf.eqOn_convexEnvelopeOf (hg : IsConvexEnvelopeOf S f g) :
    Set.EqOn g (convexEnvelopeOf S f) (convexHull ℝ S) := fun x hx ↦
  (show IsGreatest {y : ℝ | ∃ k, IsConvexMinorantOf S f k ∧ k x = y} (g x) from
    ⟨⟨g, hg.1, rfl⟩, fun _ ⟨k, hk, heq⟩ ↦ heq ▸ hg.2 k hk x hx⟩).csSup_eq.symm

@[simp] theorem convexEnvelopeOf_singleton (f : E → ℝ) (x : E) :
    convexEnvelopeOf ({x} : Set E) f x = f x :=
  le_antisymm (convexEnvelopeOf_le_of_mem ⟨f x, by simp⟩ (mem_singleton x))
    (le_convexEnvelopeOf_of_mem
      (IsConvexMinorantOf.const fun _ hy ↦ (mem_singleton_iff.mp hy).symm ▸ le_rfl)
      (subset_convexHull ℝ _ (mem_singleton x)))

theorem convexEnvelopeOf_mono_fun (hb₁ : BddBelow (f₁ '' S)) (hle : ∀ x ∈ S, f₁ x ≤ f₂ x)
    {x : E} (hx : x ∈ convexHull ℝ S) : convexEnvelopeOf S f₁ x ≤ convexEnvelopeOf S f₂ x :=
  csSup_le_csSup (bddAbove_minorant_values hx) (nonempty_minorant_values hb₁ x)
    fun _ ⟨g, hg, heq⟩ ↦ ⟨g, hg.mono_fun hle, heq⟩

theorem convexEnvelopeOf_mono_set (hsub : S₁ ⊆ S₂) (hb₂ : BddBelow (f '' S₂))
    {x : E} (hx : x ∈ convexHull ℝ S₁) : convexEnvelopeOf S₂ f x ≤ convexEnvelopeOf S₁ f x :=
  csSup_le_csSup (bddAbove_minorant_values hx) (nonempty_minorant_values hb₂ x)
    fun _ ⟨g, hg, heq⟩ ↦ ⟨g, hg.mono_set hsub, heq⟩

theorem convexEnvelopeOf_le_sum_of_convexComb {ι : Type*} (hb : BddBelow (f '' S))
    {s : Finset ι} {w : ι → ℝ} {p : ι → E} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hp : ∀ i ∈ s, p i ∈ S) :
    convexEnvelopeOf S f (∑ i ∈ s, w i • p i) ≤ ∑ i ∈ s, w i * f (p i) :=
  (isConvexEnvelopeOf_convexEnvelopeOf hb).1.le_sum_of_convexComb hw hsum hp

end NonconvexEnvelopeProps

/-- Every continuous affine minorant `ℓ y + c ≤ f y` on `S` is a convex minorant over `S`. -/
theorem isConvexMinorantOf_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {ℓ : StrongDual ℝ E} {c : ℝ} (h : ∀ y ∈ S, ℓ y + c ≤ f y) :
    IsConvexMinorantOf S f (fun y ↦ ℓ y + c) :=
  ⟨⟨convex_convexHull ℝ S, fun x _ y _ a b _ _ hab ↦ by
    simp only [map_add, map_smul, smul_eq_mul]
    rw [show a * (ℓ x + c) + b * (ℓ y + c) = a * ℓ x + b * ℓ y + (a + b) * c by ring, hab,
      one_mul]⟩, h⟩

/-! ### 2. Carathéodory Attainment and Affine-Minorant Representation -/

section CaratheodoryAndAffine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma lowerSemicontinuousOn_mul_nonneg {X : Type*} [TopologicalSpace X] {K : Set X}
    {a b : X → ℝ} (ha : ContinuousOn a K) (ha0 : ∀ u ∈ K, 0 ≤ a u)
    (hb : LowerSemicontinuousOn b K) (hb0 : ∀ u ∈ K, 0 ≤ b u) :
    LowerSemicontinuousOn (fun u ↦ a u * b u) K := fun u hu r hr ↦ by
  dsimp only at hr
  by_cases hr0 : r < 0
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact hr0.trans_le (mul_nonneg (ha0 v hv) (hb0 v hv))
  · push Not at hr0
    have hau : 0 < a u := lt_of_le_of_ne (ha0 u hu) fun h0 ↦ by rw [← h0, zero_mul] at hr; linarith
    obtain ⟨t, ht1, ht2⟩ :=
      exists_between ((div_lt_iff₀ hau).2 (by simpa [mul_comm] using hr : r < b u * a u))
    have ht : 0 < t := lt_of_le_of_lt (div_nonneg hr0 hau.le) ht1
    have hrt : r / t < a u := (div_lt_iff₀ ht).2 (by linarith [(div_lt_iff₀ hau).1 ht1])
    filter_upwards [(ha u hu).eventually (Ioi_mem_nhds hrt), hb u hu t ht2] with v hv1 hv2
    exact (div_mul_cancel₀ _ ht.ne').symm.trans_lt <|
      mul_lt_mul' hv1.le hv2 ht.le (lt_of_le_of_lt (div_nonneg hr0 ht.le) hv1)

private lemma exists_pos_of_sum_zero {α : Type*} {t : Finset α} {g : α → ℝ}
    (hsum : ∑ e ∈ t, g e = 0) (hne : ∃ e ∈ t, g e ≠ 0) : ∃ e ∈ t, 0 < g e := by
  by_contra hall; push Not at hall; obtain ⟨e₁, he₁, hge₁⟩ := hne
  have := Finset.sum_lt_sum (f := g) (g := fun _ ↦ (0 : ℝ)) hall
    ⟨e₁, he₁, lt_of_le_of_ne (hall e₁ he₁) hge₁⟩
  simp only [Finset.sum_const_zero] at this; linarith

private lemma sum_extend_embedding {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (emb : α ↪ β) (u : α → M) (v : β → M)
    (h0 : ∀ i, i ∉ Set.range emb → v i = 0) (heq : ∀ a, v (emb a) = u a) :
    ∑ i, v i = ∑ a, u a :=
  (Fintype.sum_of_injective emb emb.injective u v h0 fun a ↦ (heq a).symm).symm

private lemma reduce_convexComb_le_finrank_succ {S : Set E} {f : E → ℝ} {ι : Type*} [Fintype ι]
    {v : ι → ℝ} {q : ι → E} (hv0 : ∀ j, 0 ≤ v j) (hv1 : ∑ j, v j = 1) (hq : ∀ j, q j ∈ S) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (p : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ S) ∧
        (∑ i, w i • p i = ∑ j, v j • q j) ∧ (∑ i, w i * f (p i) ≤ ∑ j, v j * f (q j)) := by
  classical
  set x : E := ∑ j, v j • q j
  have hred : ∀ (t : Finset E), (↑t : Set E) ⊆ S → ∀ (a : E → ℝ),
      (∀ e ∈ t, 0 ≤ a e) → (∑ e ∈ t, a e = 1) → (∑ e ∈ t, a e • e = x) →
        ∃ (t' : Finset E) (b : E → ℝ), (↑t' : Set E) ⊆ S ∧ t'.card ≤ Module.finrank ℝ E + 1 ∧
          (∀ e ∈ t', 0 ≤ b e) ∧ (∑ e ∈ t', b e = 1) ∧ (∑ e ∈ t', b e • e = x) ∧
          (∑ e ∈ t', b e * f e ≤ ∑ e ∈ t, a e * f e) := by
    intro t; induction t using Finset.strongInduction with | H t ih =>
    intro htS a ha0 ha1 hax
    by_cases hcard : t.card ≤ Module.finrank ℝ E + 1
    · exact ⟨t, a, htS, hcard, ha0, ha1, hax, le_rfl⟩
    · have hnot : ¬ AffineIndependent ℝ ((↑) : t → E) := fun hind ↦ hcard <| by
        simpa [Fintype.card_coe] using
          hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      obtain ⟨g, hg_c, hg_s, e₁, he₁, hge₁⟩ :=
        exists_nontrivial_relation_sum_zero_of_not_affine_ind hnot
      have hex_g : ∃ g' : E → ℝ, (∑ e ∈ t, g' e • e = 0) ∧ (∑ e ∈ t, g' e = 0) ∧
          (0 ≤ ∑ e ∈ t, g' e * f e) ∧ ∃ e ∈ t, 0 < g' e := by
        by_cases hgf : 0 ≤ ∑ e ∈ t, g e * f e
        · exact ⟨g, hg_c, hg_s, hgf, exists_pos_of_sum_zero hg_s ⟨e₁, he₁, hge₁⟩⟩
        · have hng_s : ∑ e ∈ t, (-g e) = 0 := by simp [hg_s]
          exact ⟨fun e ↦ -g e, by simp [neg_smul, Finset.sum_neg_distrib, hg_c], hng_s,
            by simp only [neg_mul, Finset.sum_neg_distrib]; linarith,
            exists_pos_of_sum_zero (g := fun e ↦ -g e) hng_s ⟨e₁, he₁, neg_ne_zero.mpr hge₁⟩⟩
      obtain ⟨g', hg'_c, hg'_s, hg'f, e₀, he₀, hge₀⟩ := hex_g
      obtain ⟨i₀, hi₀_m, hi₀_min⟩ := (t.filter fun e ↦ 0 < g' e).exists_min_image
        (fun e ↦ a e / g' e) ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hge₀⟩⟩
      obtain ⟨hi₀_t, hgi₀⟩ := Finset.mem_filter.mp hi₀_m
      let lam : ℝ := a i₀ / g' i₀; have hlam_nn : 0 ≤ lam := div_nonneg (ha0 i₀ hi₀_t) hgi₀.le
      let k : E → ℝ := fun e ↦ a e - lam * g' e
      have hk_i₀ : k i₀ = 0 := by simp [k, lam, div_mul_cancel₀ _ hgi₀.ne']
      have hk0 : ∀ e ∈ t.erase i₀, 0 ≤ k e := fun e he ↦ by
        have het := Finset.mem_of_mem_erase he
        by_cases hge : 0 < g' e
        · have := (le_div_iff₀ hge).mp (hi₀_min e (Finset.mem_filter.mpr ⟨het, hge⟩))
          dsimp only [k]; linarith
        · push Not at hge; dsimp only [k]
          nlinarith [ha0 e het, mul_nonpos_of_nonneg_of_nonpos hlam_nn hge]
      have hk1 : ∑ e ∈ t.erase i₀, k e = 1 := by
        rw [← zero_add (∑ e ∈ t.erase i₀, k e), ← hk_i₀, Finset.add_sum_erase _ k hi₀_t]
        simp only [k, Finset.sum_sub_distrib, ha1, ← Finset.mul_sum, hg'_s, mul_zero, sub_zero]
      have hkx : ∑ e ∈ t.erase i₀, k e • e = x := by
        rw [← zero_add (∑ e ∈ t.erase i₀, k e • e), ← zero_smul ℝ i₀, ← hk_i₀,
          Finset.add_sum_erase t (fun e ↦ k e • e) hi₀_t]
        simp only [k, sub_smul, mul_smul, Finset.sum_sub_distrib, hax, ← Finset.smul_sum,
          hg'_c, smul_zero, sub_zero]
      have hkf : ∑ e ∈ t.erase i₀, k e * f e ≤ ∑ e ∈ t, a e * f e := by
        rw [← zero_add (∑ e ∈ t.erase i₀, k e * f e), ← zero_mul (f i₀), ← hk_i₀,
          Finset.add_sum_erase t (fun e ↦ k e * f e) hi₀_t]
        have hdiff : ∑ e ∈ t, k e * f e = ∑ e ∈ t, a e * f e - lam * ∑ e ∈ t, g' e * f e := by
          simp only [k, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hdiff]; nlinarith [mul_nonneg hlam_nn hg'f]
      obtain ⟨t', b, ht'S, ht'c, hb0, hb1, hbx, hbf⟩ := ih (t.erase i₀) (Finset.erase_ssubset hi₀_t)
        ((Finset.coe_subset.mpr (Finset.erase_subset i₀ t)).trans htS) k hk0 hk1 hkx
      exact ⟨t', b, ht'S, ht'c, hb0, hb1, hbx, hbf.trans hkf⟩
  let t : Finset E := Finset.univ.image q
  let a : E → ℝ := fun e ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ q j = e), v j
  have hmaps : ∀ j ∈ (Finset.univ : Finset ι), q j ∈ t :=
    fun j _ ↦ Finset.mem_image_of_mem q (Finset.mem_univ j)
  have htS : (↑t : Set E) ⊆ S := fun e he ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); exact hq j
  have hax : ∑ e ∈ t, a e • e = x :=
    (Finset.sum_congr rfl fun e _ ↦ by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    ).trans (Finset.sum_fiberwise_of_maps_to hmaps (fun j ↦ v j • q j))
  have haf : ∑ e ∈ t, a e * f e = ∑ j, v j * f (q j) :=
    (Finset.sum_congr rfl fun e _ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    ).trans (Finset.sum_fiberwise_of_maps_to hmaps (fun j ↦ v j * f (q j)))
  obtain ⟨t', b, ht'S, ht'c, hb0, hb1, hbx, hbf⟩ := hred t htS a
    (fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ hv0 j)
    ((Finset.sum_fiberwise_of_maps_to hmaps v).trans hv1) hax
  obtain ⟨e₀, he₀⟩ : t'.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hb1
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card t' ≤ Fintype.card (Fin (Module.finrank ℝ E + 1)) by
      rw [Fintype.card_coe, Fintype.card_fin]; exact ht'c)
  let w := Function.extend emb (fun e : t' ↦ b e.val) 0
  let p := Function.extend emb (fun e : t' ↦ e.val) (fun _ ↦ e₀)
  refine ⟨w, p, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_, ?_⟩
  · by_cases hi : ∃ e : t', emb e = i
    · obtain ⟨e, rfl⟩ := hi; simpa [w, emb.injective.extend_apply] using hb0 e.val e.property
    · simp [w, Function.extend_apply' _ _ _ hi]
  · rw [← hb1, ← Finset.sum_coe_sort t' b]
    exact sum_extend_embedding emb (fun e : t' ↦ b e.val) w
      (fun i hi ↦ Function.extend_apply' _ _ _ hi) fun e ↦ emb.injective.extend_apply _ _ e
  · by_cases hi : ∃ e : t', emb e = i
    · obtain ⟨e, rfl⟩ := hi
      simpa [p, emb.injective.extend_apply] using ht'S (Finset.mem_coe.mpr e.property)
    · simpa [p, Function.extend_apply' _ _ _ hi] using ht'S (Finset.mem_coe.mpr he₀)
  · rw [← hbx, ← Finset.sum_coe_sort t' (fun e ↦ b e • e)]
    exact sum_extend_embedding emb (fun e : t' ↦ b e.val • e.val) (fun i ↦ w i • p i)
      (fun i hi ↦ by simp [w, Function.extend_apply' _ _ _ hi])
      fun e ↦ by simp [w, p, emb.injective.extend_apply]
  · exact (show ∑ i, w i * f (p i) = ∑ e ∈ t', b e * f e by
      rw [← Finset.sum_coe_sort t' (fun e ↦ b e * f e)]
      exact sum_extend_embedding emb (fun e : t' ↦ b e.val * f e.val) (fun i ↦ w i * f (p i))
        (fun i hi ↦ by simp [w, Function.extend_apply' _ _ _ hi])
        fun e ↦ by simp [w, p, emb.injective.extend_apply]).symm ▸ hbf.trans_eq haf

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma lowerSemicontinuousOn_weighted_sum {m : ℕ} {S : Set E} {f : E → ℝ}
    (hf : LowerSemicontinuousOn f S) (hb : BddBelow (f '' S))
    {K : Set ((Fin m → ℝ) × (Fin m → E))}
    (hK : ∀ u ∈ K, (∀ i, 0 ≤ u.1 i) ∧ (∀ i, u.2 i ∈ S) ∧ ∑ i, u.1 i = 1) :
    LowerSemicontinuousOn (fun u : (Fin m → ℝ) × (Fin m → E) ↦ ∑ i, u.1 i * f (u.2 i)) K := by
  obtain ⟨c, hc⟩ := hb
  have hsum_lsc : ∀ s : Finset (Fin m), LowerSemicontinuousOn
      (fun u : (Fin m → ℝ) × (Fin m → E) ↦ ∑ i ∈ s, u.1 i * (f (u.2 i) - c)) K := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuousOn_const.lowerSemicontinuousOn
    | insert a s ha ih =>
      exact (funext fun u ↦ Finset.sum_insert ha :
          (fun u : (Fin m → ℝ) × (Fin m → E) ↦ ∑ i ∈ insert a s, u.1 i * (f (u.2 i) - c)) =
          fun u ↦ u.1 a * (f (u.2 a) - c) + ∑ i ∈ s, u.1 i * (f (u.2 i) - c)) ▸
        (lowerSemicontinuousOn_mul_nonneg ((continuous_apply a).comp continuous_fst).continuousOn
          (fun u hu ↦ (hK u hu).1 a)
          ((hf.comp ((continuous_apply a).comp continuous_snd).continuousOn
            (fun u hu ↦ (hK u hu).2.1 a)).add (continuousOn_const (c := -c)).lowerSemicontinuousOn)
          (fun u hu ↦ sub_nonneg.mpr (hc ⟨_, (hK u hu).2.1 a, rfl⟩))).add ih
  have hshift := (hsum_lsc Finset.univ).add (continuousOn_const (c := c)).lowerSemicontinuousOn
  have heq : ∀ u ∈ K, (∑ i, u.1 i * (f (u.2 i) - c)) + c = ∑ i, u.1 i * f (u.2 i) := fun u hu ↦ by
    have hsum : ∑ i, u.1 i * (f (u.2 i) - c) = (∑ i, u.1 i * f (u.2 i)) - c * ∑ i, u.1 i := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsum, (hK u hu).2.2, mul_one, sub_add_cancel]
  intro u hu r hr
  filter_upwards [hshift u hu r (by simpa [heq u hu] using hr), self_mem_nhdsWithin] with v hv1 hvK
  simpa [heq v hvK] using hv1

/-- **Carathéodory attainment for the convex envelope**: for compact `S` and
`LowerSemicontinuousOn f S`, every `x ∈ convexHull ℝ S` admits `finrank ℝ E + 1` weights and points
in `S` attaining `convexEnvelopeOf S f x`. -/
theorem exists_caratheodory_convexEnvelopeOf {S : Set E} {f : E → ℝ} (hS : IsCompact S)
    (hf : LowerSemicontinuousOn f S) {x : E} (hx : x ∈ convexHull ℝ S) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (p : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ S) ∧
        (∑ i, w i • p i = x) ∧ (∑ i, w i * f (p i) = convexEnvelopeOf S f x) := by
  classical
  let m : ℕ := Module.finrank ℝ E + 1
  let K : E → Set ((Fin m → ℝ) × (Fin m → E)) := fun z ↦
    ((univ.pi fun _ ↦ Icc (0 : ℝ) 1) ×ˢ (univ.pi fun _ ↦ S)) ∩
      {u | ∑ i, u.1 i = 1 ∧ ∑ i, u.1 i • u.2 i = z}
  have hK_compact (z : E) : IsCompact (K z) :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ hS)).inter_right <|
      (isClosed_eq (by fun_prop) continuous_const).inter <|
        isClosed_eq (by fun_prop) continuous_const
  have hK_nonempty {z : E} (hz : z ∈ convexHull ℝ S) : (K z).Nonempty := by
    rw [convexHull_eq_union_convexHull_finite_subsets] at hz
    obtain ⟨t, hts, hzt⟩ := by simpa only [mem_iUnion, exists_prop] using hz
    obtain ⟨v, hv0, hv1, rfl⟩ := Finset.mem_convexHull'.mp hzt
    obtain ⟨w, p, hw0, hw1, hpS, hwp, -⟩ := reduce_convexComb_le_finrank_succ (f := f)
      (ι := t) (v := fun j ↦ v j.val) (q := fun j ↦ j.val) (fun j ↦ hv0 j.val j.property)
      (by rw [Finset.sum_coe_sort t v]; exact hv1) (fun j ↦ hts (Finset.mem_coe.mpr j.property))
    exact ⟨(w, p), ⟨fun i _ ↦ ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ ↦ hw0 j)
      (Finset.mem_univ i)⟩, fun i _ ↦ hpS i⟩, hw1,
      hwp.trans (Finset.sum_coe_sort t fun y ↦ v y • y)⟩
  let Φ : (Fin m → ℝ) × (Fin m → E) → ℝ := fun u ↦ ∑ i, u.1 i * f (u.2 i)
  have hΦ_lsc (z : E) : LowerSemicontinuousOn Φ (K z) :=
    lowerSemicontinuousOn_weighted_sum hf (hf.bddBelow_of_isCompact hS) fun u hu ↦
      ⟨fun i ↦ (hu.1.1 i (mem_univ i)).1, fun i ↦ hu.1.2 i (mem_univ i), hu.2.1⟩
  have hex_min : ∀ z ∈ convexHull ℝ S, ∃ u ∈ K z, IsMinOn Φ (K z) u := fun z hz ↦
    (hΦ_lsc z).exists_isMinOn (hK_nonempty hz) (hK_compact z)
  let g : E → ℝ := fun z ↦ if hz : z ∈ convexHull ℝ S then Φ (hex_min z hz).choose else 0
  have hg_spec : ∀ {z : E} (hz : z ∈ convexHull ℝ S),
      ∃ u ∈ K z, Φ u = g z ∧ ∀ v ∈ K z, g z ≤ Φ v := fun {z} hz ↦
    ⟨(hex_min z hz).choose, (hex_min z hz).choose_spec.1, by simp only [g, hz, ↓reduceDIte],
      fun v hv ↦ by simp only [g, hz, ↓reduceDIte]; exact (hex_min z hz).choose_spec.2 hv⟩
  have hg_le_comb : ∀ {z : E} (hz : z ∈ convexHull ℝ S) {ι : Type} [Fintype ι]
      (v : ι → ℝ) (q : ι → E), (∀ j, 0 ≤ v j) → (∑ j, v j = 1) → (∀ j, q j ∈ S) →
      (∑ j, v j • q j = z) → g z ≤ ∑ j, v j * f (q j) := fun {z} hz _ _ v q hv0 hv1 hq hvq ↦ by
    obtain ⟨w, p, hw0, hw1, hpS, hwp, hwf⟩ := reduce_convexComb_le_finrank_succ (f := f) hv0 hv1 hq
    obtain ⟨_, _, _, hmin⟩ := hg_spec hz
    exact (hmin (w, p) ⟨⟨fun i _ ↦ ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ ↦ hw0 j)
      (Finset.mem_univ i)⟩, fun i _ ↦ hpS i⟩, hw1, hwp.trans hvq⟩).trans hwf
  have hg_minorant : IsConvexMinorantOf S f g := by
    refine ⟨⟨convex_convexHull ℝ S, fun x₁ hx₁ x₂ hx₂ a b ha hb_nn hab ↦ ?_⟩, fun y hy ↦ by
      simpa using hg_le_comb (subset_convexHull ℝ S hy) (ι := Fin 1) (fun _ ↦ 1) (fun _ ↦ y)
        (fun _ ↦ zero_le_one) (by simp) (fun _ ↦ hy) (by simp)⟩
    obtain ⟨u₁, hu₁K, hu₁eq, _⟩ := hg_spec hx₁; obtain ⟨u₂, hu₂K, hu₂eq, _⟩ := hg_spec hx₂
    let v : Fin m ⊕ Fin m → ℝ := Sum.elim (fun i ↦ a * u₁.1 i) (fun i ↦ b * u₂.1 i)
    let q : Fin m ⊕ Fin m → E := Sum.elim u₁.2 u₂.2
    have hobj : ∑ j, v j * f (q j) = a * g x₁ + b * g x₂ := by
      rw [Fintype.sum_sum_type]
      simp only [v, q, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum, ← hu₁eq, ← hu₂eq]
      rfl
    simp only [smul_eq_mul]; rw [← hobj]
    exact hg_le_comb ((convex_convexHull ℝ S) hx₁ hx₂ ha hb_nn hab) v q
      (Sum.rec (fun i ↦ mul_nonneg ha (hu₁K.1.1 i (mem_univ i)).1)
        (fun i ↦ mul_nonneg hb_nn (hu₂K.1.1 i (mem_univ i)).1))
      (by rw [Fintype.sum_sum_type]; simp only [v, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
        hu₁K.2.1, hu₂K.2.1, mul_one]; exact hab)
      (Sum.rec (fun i ↦ hu₁K.1.2 i (mem_univ i)) (fun i ↦ hu₂K.1.2 i (mem_univ i)))
      (by rw [Fintype.sum_sum_type]; simp only [v, q, Sum.elim_inl, Sum.elim_inr, mul_smul,
        ← Finset.smul_sum, hu₁K.2.2, hu₂K.2.2])
  obtain ⟨u, huK, hueq, _⟩ := hg_spec hx
  refine ⟨u.1, u.2, fun i ↦ (huK.1.1 i (mem_univ i)).1, huK.2.1,
    fun i ↦ huK.1.2 i (mem_univ i), huK.2.2, le_antisymm ?_ ?_⟩
  · change Φ u ≤ convexEnvelopeOf S f x; rw [hueq]; exact le_convexEnvelopeOf_of_mem hg_minorant hx
  · rw [← huK.2.2]
    exact convexEnvelopeOf_le_sum_of_convexComb (hf.bddBelow_of_isCompact hS)
      (fun i _ ↦ (huK.1.1 i (mem_univ i)).1) huK.2.1 (fun i _ ↦ huK.1.2 i (mem_univ i))

/-- The epigraph of `convexEnvelopeOf S f` over `convexHull ℝ S` is closed in `E × ℝ`. -/
theorem isClosed_epigraph_convexEnvelopeOf {S : Set E} {f : E → ℝ} (hS : IsCompact S)
    (hf : LowerSemicontinuousOn f S) :
    IsClosed {p : E × ℝ | p.1 ∈ convexHull ℝ S ∧ convexEnvelopeOf S f p.1 ≤ p.2} := by
  classical
  let m : ℕ := Module.finrank ℝ E + 1; have hbdd := hf.bddBelow_of_isCompact hS
  rw [← isSeqClosed_iff_isClosed]; intro seq p hseq hlim
  refine ⟨hS.convexHull.isClosed.mem_of_tendsto (continuous_fst.continuousAt.tendsto.comp hlim)
    (Eventually.of_forall fun n ↦ (hseq n).1), ?_⟩
  choose w q hw0 hw1 hqS hcomb hval using
    fun n : ℕ ↦ exists_caratheodory_convexEnvelopeOf hS hf (hseq n).1
  let K₀ : Set ((Fin m → ℝ) × (Fin m → E)) :=
    ((univ.pi fun _ ↦ Icc (0 : ℝ) 1) ×ˢ (univ.pi fun _ ↦ S)) ∩ {u | ∑ i, u.1 i = 1}
  have hK₀ : IsCompact K₀ :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ hS)).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have hmemK₀ : ∀ n, (w n, q n) ∈ K₀ := fun n ↦
    ⟨⟨fun i _ ↦ ⟨hw0 n i, hw1 n ▸ Finset.single_le_sum (fun j _ ↦ hw0 n j) (Finset.mem_univ i)⟩,
      fun i _ ↦ hqS n i⟩, hw1 n⟩
  obtain ⟨u, huK₀, φ, hφ_mono, hφ_lim⟩ := hK₀.tendsto_subseq hmemK₀
  have hu_comb : ∑ i, u.1 i • u.2 i = p.1 := by
    have hcont : Continuous (fun v : (Fin m → ℝ) × (Fin m → E) ↦ ∑ i, v.1 i • v.2 i) := by fun_prop
    refine tendsto_nhds_unique ((hcont.continuousAt (x := u)).tendsto.comp hφ_lim) ?_
    exact (show ((fun v : (Fin m → ℝ) × (Fin m → E) ↦ ∑ i, v.1 i • v.2 i) ∘
        (fun n ↦ (w n, q n)) ∘ φ) = fun n ↦ (seq (φ n)).1 from funext fun n ↦ hcomb (φ n)) ▸
      (continuous_fst.continuousAt.tendsto.comp hlim).comp hφ_mono.tendsto_atTop
  let Φ : (Fin m → ℝ) × (Fin m → E) → ℝ := fun v ↦ ∑ i, v.1 i * f (v.2 i)
  have hΦ_lsc : LowerSemicontinuousOn Φ K₀ :=
    lowerSemicontinuousOn_weighted_sum hf hbdd fun v hv ↦
      ⟨fun i ↦ (hv.1.1 i (mem_univ i)).1, fun i ↦ hv.1.2 i (mem_univ i), hv.2⟩
  have hΦu_le : Φ u ≤ p.2 := by
    by_contra hlt; push Not at hlt; obtain ⟨t, ht1, ht2⟩ := exists_between hlt
    have hev1 : ∀ᶠ n in atTop, t < Φ (w (φ n), q (φ n)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall fun n ↦ hmemK₀ (φ n))).eventually (hΦ_lsc u huK₀ t ht2)
    have hev2 : ∀ᶠ n in atTop, (seq (φ n)).2 < t :=
      ((continuous_snd.continuousAt.tendsto.comp hlim).comp hφ_mono.tendsto_atTop).eventually
        (Iio_mem_nhds ht1)
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    have hle_n : Φ (w (φ n), q (φ n)) ≤ (seq (φ n)).2 := by
      dsimp only [Φ]; rw [hval (φ n)]; exact (hseq (φ n)).2
    linarith
  rw [← hu_comb]
  exact (convexEnvelopeOf_le_sum_of_convexComb hbdd (fun i _ ↦ (huK₀.1.1 i (mem_univ i)).1) huK₀.2
    (fun i _ ↦ huK₀.1.2 i (mem_univ i))).trans hΦu_le

/-- `convexEnvelopeOf S f` is lower semicontinuous on `convexHull ℝ S`. -/
theorem lowerSemicontinuousOn_convexEnvelopeOf {S : Set E} {f : E → ℝ} (hS : IsCompact S)
    (hf : LowerSemicontinuousOn f S) :
    LowerSemicontinuousOn (convexEnvelopeOf S f) (convexHull ℝ S) :=
  (lowerSemicontinuousOn_iff_isClosed_epigraph hS.convexHull.isClosed).2
    (isClosed_epigraph_convexEnvelopeOf hS hf)

/-- **Affine-minorant representation**: for compact `S` and `LowerSemicontinuousOn f S`, at every
`x ∈ convexHull ℝ S`, `convexEnvelopeOf S f x` equals the supremum of continuous affine minorants
`ℓ x + c` with `∀ y ∈ S, ℓ y + c ≤ f y`. -/
theorem convexEnvelopeOf_eq_sSup_affine {S : Set E} {f : E → ℝ} (hS : IsCompact S)
    (hf : LowerSemicontinuousOn f S) {x : E} (hx : x ∈ convexHull ℝ S) :
    convexEnvelopeOf S f x =
      sSup {r : ℝ | ∃ (ℓ : StrongDual ℝ E) (c : ℝ), (∀ y ∈ S, ℓ y + c ≤ f y) ∧ ℓ x + c = r} := by
  classical
  have hbdd := hf.bddBelow_of_isCompact hS
  let gE : E → EReal := fun z ↦
    if z ∈ convexHull ℝ S then (convexEnvelopeOf S f z : EReal) else ⊤
  have hbot : ∀ z, gE z ≠ ⊥ := fun z ↦ by dsimp only [gE]; split_ifs <;> simp
  have hgE_conv : Convex ℝ {p : E × ℝ | gE p.1 ≤ p.2} :=
    (show {p : E × ℝ | gE p.1 ≤ p.2} =
        {p : E × ℝ | p.1 ∈ convexHull ℝ S ∧ convexEnvelopeOf S f p.1 ≤ p.2} by
      ext ⟨z, r⟩; simp only [mem_ofPred_eq, gE]; by_cases hz : z ∈ convexHull ℝ S <;> simp [hz]) ▸
      (convexOn_convexEnvelopeOf hbdd).convex_epigraph
  have hgE_lsc : LowerSemicontinuous gE := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
    induction y with
    | bot => rw [show gE ⁻¹' Iic ⊥ = ∅ by ext z; simp [hbot z]]; exact isClosed_empty
    | top => rw [show gE ⁻¹' Iic ⊤ = univ by ext z; simp]; exact isClosed_univ
    | coe r =>
      exact (show gE ⁻¹' Iic (r : EReal) = (fun z : E ↦ (z, r)) ⁻¹'
          {p : E × ℝ | p.1 ∈ convexHull ℝ S ∧ convexEnvelopeOf S f p.1 ≤ p.2} by
        ext z; simp only [mem_preimage, mem_Iic, mem_ofPred_eq, gE]
        by_cases hz : z ∈ convexHull ℝ S <;> simp [hz]) ▸
        (isClosed_epigraph_convexEnvelopeOf hS hf).preimage (continuous_id.prodMk continuous_const)
  symm
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_
    (fun _ ⟨ℓ, c, hle, heq⟩ ↦ heq ▸ le_convexEnvelopeOf_of_mem (isConvexMinorantOf_affine hle) hx)
    fun t ht ↦ ?_
  · obtain ⟨m, hm⟩ := hbdd
    exact ⟨m, 0, m, fun y hy ↦ by simpa using hm ⟨y, hy, rfl⟩, by simp⟩
  · obtain ⟨s, hts, hsx⟩ := exists_between ht
    obtain ⟨ℓ, c, hle, heq⟩ := TauCeti.exists_affine_le_of_lt hgE_conv hgE_lsc hbot
      (show (s : EReal) < gE x by simp only [gE, hx, ↓reduceIte, EReal.coe_lt_coe_iff]; exact hsx)
    refine ⟨s, ⟨ℓ, c, fun y hy ↦ ?_, heq⟩, hts⟩
    have h1 := hle y
    simp only [gE, subset_convexHull ℝ S hy, ↓reduceIte, EReal.coe_le_coe_iff] at h1
    exact h1.trans (convexEnvelopeOf_le_of_mem hbdd hy)

/-- Coordinate specialization of `convexEnvelopeOf_eq_sSup_affine` to `ℝ × ℝ`. -/
theorem convexEnvelopeOf_eq_sSup_affine_prod {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hS : IsCompact S) (hf : LowerSemicontinuousOn f S) {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ S) :
    convexEnvelopeOf S f p =
      sSup {r : ℝ | ∃ a b c : ℝ,
        (∀ q ∈ S, a * q.1 + b * q.2 + c ≤ f q) ∧ a * p.1 + b * p.2 + c = r} := by
  rw [convexEnvelopeOf_eq_sSup_affine hS hf hp]; congr 1; ext r
  have heval (ℓ : StrongDual ℝ (ℝ × ℝ)) (q : ℝ × ℝ) : ℓ q = ℓ (1, 0) * q.1 + ℓ (0, 1) * q.2 := by
    have hdec : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hdec]
    simp only [map_add, map_smul, smul_eq_mul]; ring
  exact ⟨fun ⟨ℓ, c, hle, hr⟩ ↦ ⟨ℓ (1, 0), ℓ (0, 1), c,
      fun q hq ↦ by linarith [heval ℓ q, hle q hq], by linarith [heval ℓ p]⟩,
    fun ⟨a, b, c, hle, hr⟩ ↦
      ⟨a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ, c,
        fun q hq ↦ by simpa [smul_eq_mul] using hle q hq, by simpa [smul_eq_mul] using hr⟩⟩

end CaratheodoryAndAffine

/-! ### 3. Subgradient and Affine-Minorant Maximum Attainment -/

section Attainment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Interior-point attainment**: for compact `S`, `LowerSemicontinuousOn f S`, and
`x ∈ interior (convexHull ℝ S)`, some continuous affine minorant on `S` attains
`convexEnvelopeOf S f x`. -/
theorem exists_affine_minorant_eq_convexEnvelopeOf_of_mem_interior {S : Set E} {f : E → ℝ}
    (hS : IsCompact S) (hf : LowerSemicontinuousOn f S) {x : E}
    (hx : x ∈ interior (convexHull ℝ S)) :
    ∃ (ℓ : StrongDual ℝ E) (c : ℝ),
      (∀ y ∈ S, ℓ y + c ≤ f y) ∧ ℓ x + c = convexEnvelopeOf S f x := by
  classical
  have hbdd : BddBelow (f '' S) := hf.bddBelow_of_isCompact hS
  have hconv := convexOn_convexEnvelopeOf hbdd
  obtain ⟨ℓ, hℓ⟩ := TauCeti.nonempty_subdifferential_ite hconv hx
    (hconv.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx))
  refine ⟨ℓ, convexEnvelopeOf S f x - ℓ x, fun y hy ↦ ?_, by ring⟩
  have hsub := (TauCeti.mem_subdifferential_ite_iff _ (interior_subset hx)).1 hℓ y
    (subset_convexHull ℝ S hy)
  change convexEnvelopeOf S f x + ℓ (y - x) ≤ convexEnvelopeOf S f y at hsub
  rw [map_sub] at hsub; linarith [convexEnvelopeOf_le_of_mem hbdd hy]

/-- At every `x ∈ interior (convexHull ℝ S)`, `convexEnvelopeOf S f x` is the greatest continuous
affine-minorant value. -/
theorem isGreatest_affine_minorant_of_mem_interior {S : Set E} {f : E → ℝ} (hS : IsCompact S)
    (hf : LowerSemicontinuousOn f S) {x : E} (hx : x ∈ interior (convexHull ℝ S)) :
    IsGreatest {r : ℝ | ∃ (ℓ : StrongDual ℝ E) (c : ℝ),
        (∀ y ∈ S, ℓ y + c ≤ f y) ∧ ℓ x + c = r} (convexEnvelopeOf S f x) :=
  let ⟨ℓ, c, hle, heq⟩ := exists_affine_minorant_eq_convexEnvelopeOf_of_mem_interior hS hf hx
  ⟨⟨ℓ, c, hle, heq⟩, fun _ ⟨_, _, hle', heq'⟩ ↦
    heq' ▸ le_convexEnvelopeOf_of_mem (isConvexMinorantOf_affine hle') (interior_subset hx)⟩

private lemma exists_supporting_dual_of_mem_intrinsicInterior {F : Set E} {g : E → ℝ}
    (hg : ConvexOn ℝ F g) {x₀ : E} (hx₀ : x₀ ∈ intrinsicInterior ℝ F) :
    ∃ ℓ₀ : StrongDual ℝ E, ∀ y ∈ F, g x₀ + ℓ₀ (y - x₀) ≤ g y := by
  classical
  have hx₀F : x₀ ∈ F := intrinsicInterior_subset hx₀
  let V : Submodule ℝ E := vectorSpan ℝ F; let U : Set V := {v : V | x₀ + (v : E) ∈ F}
  have hcomb (v₁ v₂ : V) (a b : ℝ) (hab : a + b = 1) :
      x₀ + (a • (v₁ : E) + b • (v₂ : E)) = a • (x₀ + (v₁ : E)) + b • (x₀ + (v₂ : E)) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  have h0U_int : (0 : V) ∈ interior U := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hx₀; rw [mem_interior_iff_mem_nhds]
    have hcont : Continuous (fun v : V ↦ x₀ + (v : E)) :=
      continuous_const.add continuous_subtypeVal
    filter_upwards [(by simpa using (hcont.continuousAt (x := (0 : V))).tendsto :
        Tendsto (fun v : V ↦ x₀ + (v : E)) (𝓝 (0 : V)) (𝓝 x₀)).eventually hx₀.2] with v hv
    exact hv <| by
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction
        (show (v : E) ∈ (affineSpan ℝ F).direction by rw [direction_affineSpan]; exact v.property)
        (subset_affineSpan ℝ F hx₀F)
  let gV : V → ℝ := fun v ↦ g (x₀ + (v : E))
  have hgV : ConvexOn ℝ U gV :=
    ⟨fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ by
        change x₀ + (a • (v₁ : E) + b • (v₂ : E)) ∈ F
        rw [hcomb v₁ v₂ a b hab]; exact hg.1 hv₁ hv₂ ha hb hab,
      fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ by
        dsimp only [gV]; simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
        rw [hcomb v₁ v₂ a b hab]; exact hg.2 hv₁ hv₂ ha hb hab⟩
  obtain ⟨ℓV, hℓV⟩ := TauCeti.nonempty_subdifferential_ite hgV h0U_int
    (hgV.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds h0U_int))
  obtain ⟨ℓ₀, hℓ₀_ext, -⟩ := exists_extension_norm_eq V ℓV
  refine ⟨ℓ₀, fun y hy ↦ ?_⟩
  let v : V := ⟨y - x₀, vsub_mem_vectorSpan ℝ hy hx₀F⟩
  have hsub := (TauCeti.mem_subdifferential_ite_iff _ (interior_subset h0U_int)).1 hℓV v
    (by change x₀ + (y - x₀) ∈ F; simpa using hy)
  change gV 0 + ℓV (v - 0) ≤ gV v at hsub
  simp only [sub_zero, gV, Submodule.coe_zero, add_zero] at hsub
  rw [hℓ₀_ext v]; simpa [v] using hsub

omit [FiniteDimensional ℝ E] in
private lemma exists_hoffman_bound_polytope {T Q F : Set E} (hT : IsPolytope T) (hTQ : T ⊆ Q)
    (hTF_ne : (T ∩ F).Nonempty) {h : StrongDual ℝ E} {d : ℝ}
    (hh_nn : ∀ y ∈ Q, 0 ≤ h y + d) (hF_eq : F = {y ∈ Q | h y + d = 0}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ T, ∃ z ∈ T ∩ F, ‖y - z‖ ≤ C * (h y + d) := by
  classical
  obtain ⟨V, rfl⟩ := hT
  let V₀ : Finset E := V.filter fun v ↦ h v + d = 0
  let V₁ : Finset E := V.filter fun v ↦ h v + d ≠ 0
  have hV_sub : ∀ v ∈ V, v ∈ Q := fun v hv ↦ hTQ (subset_convexHull ℝ (V : Set E) hv)
  have haff_sum (w : E → ℝ) (hw1 : ∑ v ∈ V, w v = 1) :
      h (∑ v ∈ V, w v • v) + d = ∑ v ∈ V, w v * (h v + d) := by
    rw [show h (∑ v ∈ V, w v • v) + d = h (∑ v ∈ V, w v • v) + (∑ v ∈ V, w v) * d by
      rw [hw1, one_mul]]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← mul_add]
  obtain ⟨v₀, hv₀⟩ : V₀.Nonempty := by
    obtain ⟨z₀, hz₀T, hz₀F⟩ := hTF_ne; obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hz₀T
    have hsum_val : ∑ v ∈ V, w v * (h v + d) = 0 := (haff_sum w hw1).symm.trans (hF_eq ▸ hz₀F).2
    obtain ⟨v₀, hv₀V, hwv₀⟩ : ∃ v ∈ V, 0 < w v := by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero fun v hv ↦ le_antisymm (hall v hv) (hw0 v hv); linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦
      mul_nonneg (hw0 v hv) (hh_nn v (hV_sub v hv))).mp hsum_val v₀ hv₀V
    exact ⟨v₀, Finset.mem_filter.mpr ⟨hv₀V, (mul_eq_zero.mp hzero).resolve_left hwv₀.ne'⟩⟩
  have hV₁_pos : ∀ v ∈ V₁, 0 < h v + d := fun v hv ↦
    lt_of_le_of_ne (hh_nn v (hV_sub v (Finset.mem_filter.mp hv).1))
      (Ne.symm (Finset.mem_filter.mp hv).2)
  let C : ℝ := ∑ v ∈ V₁, ‖v - v₀‖ / (h v + d)
  refine ⟨C, Finset.sum_nonneg fun v hv ↦ div_nonneg (norm_nonneg _) (hV₁_pos v hv).le,
    fun y hy ↦ ?_⟩
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hy
  let z : E := (∑ v ∈ V₀, w v • v) + (∑ v ∈ V₁, w v) • v₀
  have hV_disj : Disjoint V₀ V₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hV_union : V₀ ∪ V₁ = V := by
    ext v; simp only [V₀, V₁, Finset.mem_union, Finset.mem_filter]; tauto
  have hv₀V : v₀ ∈ V := (Finset.mem_filter.mp hv₀).1
  have hfilt₀ : V.filter (· ∈ V₀) = V₀ := by ext v; simp [V₀]
  have hz_mem_T : z ∈ convexHull ℝ (V : Set E) := by
    rw [Finset.mem_convexHull']
    refine ⟨fun v ↦ (if v ∈ V₀ then w v else 0) + (if v = v₀ then ∑ u ∈ V₁, w u else 0),
      fun v hv ↦ add_nonneg (by split_ifs; exacts [hw0 v hv, le_rfl])
        (by split_ifs; exacts [Finset.sum_nonneg fun u hu ↦
          hw0 u (Finset.mem_filter.mp hu).1, le_rfl]), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilt₀]
      simp only [Finset.sum_ite_eq' V v₀, hv₀V, ↓reduceIte]
      rw [← Finset.sum_union hV_disj, hV_union, hw1]
    · simp_rw [add_smul]; rw [Finset.sum_add_distrib]
      simp only [ite_smul, zero_smul, ← Finset.sum_filter, hfilt₀,
        Finset.sum_ite_eq' V v₀, hv₀V, ↓reduceIte]; rfl
  have hz_mem_F : z ∈ F := by
    rw [hF_eq]; refine ⟨hTQ hz_mem_T, ?_⟩
    have hsum_V₀ : ∑ v ∈ V₀, w v * h v = -(∑ v ∈ V₀, w v) * d := by
      rw [Finset.sum_congr rfl fun v hv ↦ by
        rw [show h v = -d by linarith [(Finset.mem_filter.mp hv).2]],
        ← Finset.sum_mul, mul_neg, neg_mul]
    have hv₀_val : h v₀ = -d := by linarith [(Finset.mem_filter.mp hv₀).2]
    have hsum_w : ∑ v ∈ V₀, w v + ∑ v ∈ V₁, w v = 1 := by
      rw [← Finset.sum_union hV_disj, hV_union, hw1]
    dsimp only [z]; simp only [map_add, map_sum, map_smul, smul_eq_mul, hsum_V₀, hv₀_val]
    linear_combination -d * hsum_w
  refine ⟨z, ⟨hz_mem_T, hz_mem_F⟩, ?_⟩
  have hdiff : (∑ v ∈ V, w v • v) - z = ∑ v ∈ V₁, w v • (v - v₀) := by
    rw [← hV_union, Finset.sum_union hV_disj]; dsimp only [z]
    rw [add_sub_add_left_eq_sub, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ (smul_sub _ _ _).symm
  have hval : h (∑ v ∈ V, w v • v) + d = ∑ v ∈ V₁, w v * (h v + d) := by
    rw [haff_sum w hw1, ← hV_union, Finset.sum_union hV_disj,
      Finset.sum_eq_zero (fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2, mul_zero]), zero_add]
  rw [hdiff, hval]
  calc ‖∑ v ∈ V₁, w v • (v - v₀)‖
      ≤ ∑ v ∈ V₁, ‖w v • (v - v₀)‖ := norm_sum_le _ _
    _ = ∑ v ∈ V₁, w v * ‖v - v₀‖ := Finset.sum_congr rfl fun v hv ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw0 v (Finset.mem_filter.mp hv).1)]
    _ ≤ ∑ v ∈ V₁, (w v * (h v + d)) * C := Finset.sum_le_sum fun v hv ↦ by
        have hpos := hV₁_pos v hv
        have hmul : ‖v - v₀‖ ≤ (h v + d) * C := by
          have := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun u ↦ ‖u - v₀‖ / (h u + d))
              (fun u hu ↦ div_nonneg (norm_nonneg _) (hV₁_pos u hu).le) hv) hpos.le
          rwa [mul_div_cancel₀ _ hpos.ne'] at this
        have := mul_le_mul_of_nonneg_left hmul (hw0 v (Finset.mem_filter.mp hv).1); linarith
    _ = C * ∑ v ∈ V₁, w v * (h v + d) := by rw [← Finset.sum_mul, mul_comm]

/-- **Global affine-minorant attainment on a finite union of polytopes**: for a Lipschitz function
on a finite union `S = ⋃ T ∈ Ts, T` of nonempty convex polytopes, every `x₀ ∈ convexHull ℝ S`
(including boundary points) admits a supporting affine minorant attaining `convexEnvelopeOf S f x₀`.
-/
theorem exists_affine_minorant_eq_convexEnvelopeOf_of_biUnion_isPolytope
    {Ts : Finset (Set E)} (hTs : ∀ T ∈ Ts, T.Nonempty ∧ IsPolytope T)
    {f : E → ℝ} {K : NNReal} (hf : LipschitzOnWith K f (⋃ T ∈ Ts, T))
    {x₀ : E} (hx₀ : x₀ ∈ convexHull ℝ (⋃ T ∈ Ts, T)) :
    ∃ (ℓ : StrongDual ℝ E) (c : ℝ),
      (∀ y ∈ ⋃ T ∈ Ts, T, ℓ y + c ≤ f y) ∧
        ℓ x₀ + c = convexEnvelopeOf (⋃ T ∈ Ts, T) f x₀ := by
  classical
  set S : Set E := ⋃ T ∈ Ts, T; set Q : Set E := convexHull ℝ S
  have hbdd : BddBelow (f '' S) :=
    hf.continuousOn.lowerSemicontinuousOn.bddBelow_of_isCompact <|
      Ts.isCompact_biUnion fun T hT ↦ (hTs T hT).2.isCompact
  have hQ_poly : IsPolytope Q := by
    choose V hV using fun T (hT : T ∈ Ts) ↦ (hTs T hT).2
    let Vtot : Finset E := Ts.attach.biUnion fun T ↦ V T.val T.property
    refine ⟨Vtot, Subset.antisymm (convexHull_min (fun v hv ↦ ?_) (convex_convexHull ℝ S))
      (convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ (Vtot : Set E)))⟩
    · obtain ⟨⟨T, hT⟩, -, hvT⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
      refine subset_convexHull ℝ S (mem_biUnion hT ?_)
      rw [← hV T hT]; exact subset_convexHull ℝ (V T hT : Set E) (Finset.mem_coe.mpr hvT)
    · obtain ⟨T, hT, hyT⟩ := mem_iUnion₂.mp hy; rw [← hV T hT] at hyT
      exact convexHull_mono (fun v hv ↦ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨⟨T, hT⟩, Finset.mem_attach _ _, Finset.mem_coe.mp hv⟩)) hyT
  set F : Set E := minimalFace Q x₀
  have hF_face : IsFace Q F := isFace_minimalFace hQ_poly hx₀
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_supporting_dual_of_mem_intrinsicInterior
    ((convexOn_convexEnvelopeOf hbdd).subset (minimalFace_subset_self hx₀)
      (hF_face.convex (convex_convexHull ℝ S)))
    (mem_intrinsicInterior_minimalFace hQ_poly hx₀)
  obtain ⟨h', hh'⟩ := hF_face (minimalFace_nonempty Q x₀)
  let h : StrongDual ℝ E := -h'; let d : ℝ := h' x₀
  have hx₀F : x₀ ∈ F := mem_minimalFace Q x₀
  have hx₀_max : ∀ y ∈ Q, h' y ≤ h' x₀ := (hh' ▸ hx₀F).2
  have hh_nn : ∀ y ∈ Q, 0 ≤ h y + d := fun y hy ↦ by
    change 0 ≤ -h' y + h' x₀; linarith [hx₀_max y hy]
  have hF_eq : F = {y ∈ Q | h y + d = 0} := by
    rw [hh']; ext y; refine and_congr_right fun hyQ ↦ ⟨fun hmax ↦ ?_, fun h0 z hzQ ↦ ?_⟩
    · change -h' y + h' x₀ = 0; linarith [hx₀_max y hyQ, hmax x₀ hx₀]
    · change -h' y + h' x₀ = 0 at h0; linarith [hx₀_max z hzQ]
  have hx₀_h0 : h x₀ + d = 0 := (hF_eq ▸ hx₀F).2
  have hex_MT : ∀ T ∈ Ts, ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ T, convexEnvelopeOf S f x₀ + ℓ₀ (y - x₀) - M * (h y + d) ≤ f y := by
    intro T hT
    have hT_S : T ⊆ S := fun y hy ↦ mem_iUnion₂.mpr ⟨T, hT, hy⟩
    have hT_sub : T ⊆ Q := hT_S.trans (subset_convexHull ℝ S)
    by_cases hTF : (T ∩ F).Nonempty
    · obtain ⟨C, hC_nn, hHoff⟩ := exists_hoffman_bound_polytope (hTs T hT).2 hT_sub hTF hh_nn hF_eq
      refine ⟨((K : ℝ) + ‖ℓ₀‖) * C, mul_nonneg (add_nonneg K.coe_nonneg (norm_nonneg ℓ₀)) hC_nn,
        fun y hyT ↦ ?_⟩
      obtain ⟨z, ⟨hzT, hzF⟩, hdist⟩ := hHoff y hyT
      have hlip : f z - f y ≤ (K : ℝ) * ‖y - z‖ := by
        have h1 := hf.dist_le_mul z (hT_S hzT) y (hT_S hyT)
        rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at h1; exact (le_abs_self _).trans h1
      have hℓ_bd : ℓ₀ (y - z) ≤ ‖ℓ₀‖ * ‖y - z‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using ℓ₀.le_opNorm (y - z))
      have hbase := (hℓ₀ z hzF).trans (convexEnvelopeOf_le_of_mem hbdd (hT_S hzT))
      have hsplit : ℓ₀ (y - x₀) = ℓ₀ (z - x₀) + ℓ₀ (y - z) := by rw [← map_add]; congr 1; abel
      have hprod := mul_le_mul_of_nonneg_left hdist (add_nonneg K.coe_nonneg (norm_nonneg ℓ₀))
      nlinarith
    · obtain ⟨y₁, hy₁T, hy₁_min⟩ := (hTs T hT).2.isCompact.exists_isMinOn (hTs T hT).1
        (h.continuous.add continuous_const).continuousOn
      have hδ_pos : 0 < h y₁ + d := lt_of_le_of_ne (hh_nn y₁ (hT_sub hy₁T)) fun h0 ↦
        hTF ⟨y₁, hy₁T, hF_eq ▸ ⟨hT_sub hy₁T, h0.symm⟩⟩
      obtain ⟨y₂, hy₂T, hy₂_max⟩ := (hTs T hT).2.isCompact.exists_isMaxOn (hTs T hT).1 <|
        (continuousOn_const.add
          (ℓ₀.continuous.comp (continuous_id.sub continuous_const)).continuousOn).sub
          (hf.continuousOn.mono hT_S)
      let gap : ℝ := convexEnvelopeOf S f x₀ + ℓ₀ (y₂ - x₀) - f y₂
      let M : ℝ := max 0 (gap / (h y₁ + d))
      refine ⟨M, le_max_left _ _, fun y hyT ↦ ?_⟩
      have hy_gap : convexEnvelopeOf S f x₀ + ℓ₀ (y - x₀) - f y ≤ gap := hy₂_max hyT
      have h1 : gap ≤ M * (h y₁ + d) := by
        have := mul_le_mul_of_nonneg_right (le_max_right 0 (gap / (h y₁ + d))) hδ_pos.le
        rwa [div_mul_cancel₀ _ hδ_pos.ne'] at this
      have h2 : gap ≤ M * (h y + d) :=
        h1.trans (mul_le_mul_of_nonneg_left (hy₁_min hyT) (le_max_left _ _))
      linarith
  choose M_fn hM_nn hM_le using hex_MT
  let M : ℝ := ∑ T ∈ Ts.attach, M_fn T.val T.property
  refine ⟨ℓ₀ - M • h, convexEnvelopeOf S f x₀ - ℓ₀ x₀ - M * d, fun y hyS ↦ ?_, ?_⟩
  · obtain ⟨T, hT, hyT⟩ := mem_iUnion₂.mp hyS
    have h1 := hM_le T hT y hyT; rw [map_sub] at h1
    have h2 : M_fn T hT * (h y + d) ≤ M * (h y + d) := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun T' _ ↦ hM_nn T'.val T'.property) (Finset.mem_attach Ts ⟨T, hT⟩))
      (hh_nn y (subset_convexHull ℝ S hyS))
    simp only [sub_apply, smul_apply, smul_eq_mul]; linarith
  · simp only [sub_apply, smul_apply, smul_eq_mul]; linear_combination -M * hx₀_h0

/-- For a Lipschitz function on a finite union of nonempty polytopes `S = ⋃ T ∈ Ts, T`, at every
`x₀ ∈ convexHull ℝ S`, `convexEnvelopeOf S f x₀` is the greatest affine-minorant value. -/
theorem isGreatest_affine_minorant_of_biUnion_isPolytope
    {Ts : Finset (Set E)} (hTs : ∀ T ∈ Ts, T.Nonempty ∧ IsPolytope T)
    {f : E → ℝ} {K : NNReal} (hf : LipschitzOnWith K f (⋃ T ∈ Ts, T))
    {x₀ : E} (hx₀ : x₀ ∈ convexHull ℝ (⋃ T ∈ Ts, T)) :
    IsGreatest {r : ℝ | ∃ (ℓ : StrongDual ℝ E) (c : ℝ),
        (∀ y ∈ ⋃ T ∈ Ts, T, ℓ y + c ≤ f y) ∧ ℓ x₀ + c = r}
      (convexEnvelopeOf (⋃ T ∈ Ts, T) f x₀) :=
  let ⟨ℓ, c, hle, heq⟩ :=
    exists_affine_minorant_eq_convexEnvelopeOf_of_biUnion_isPolytope hTs hf hx₀
  ⟨⟨ℓ, c, hle, heq⟩, fun _ ⟨_, _, hle', heq'⟩ ↦
    heq' ▸ le_convexEnvelopeOf_of_mem (isConvexMinorantOf_affine hle') hx₀⟩

end Attainment

/-! ### 4. Concrete `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness (nonconvex two-point domain)**: on `{0, 1} ⊆ ℝ`, `convexEnvelopeOf` is the
linear interpolant `(1 - x) * f 0 + x * f 1` for all `x ∈ [0, 1]`. -/
theorem convexEnvelopeOf_pair_zero_one (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    convexEnvelopeOf ({(0 : ℝ), 1} : Set ℝ) f x = (1 - x) * f 0 + x * f 1 := by
  have hconv_eq : convexHull ℝ ({(0 : ℝ), 1} : Set ℝ) = Set.Icc (0 : ℝ) 1 := by
    rw [convexHull_pair, segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]
  have hmin : IsConvexMinorantOf ({(0 : ℝ), 1} : Set ℝ) f (fun t ↦ (1 - t) * f 0 + t * f 1) :=
    ⟨⟨convex_convexHull ℝ _, fun u _ v _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]
      rw [show 1 - (a * u + b * v) = a * (1 - u) + b * (1 - v) by linarith]; linarith⟩,
      fun y hy ↦ by rcases hy with rfl | rfl <;> norm_num⟩
  have hge : convexEnvelopeOf ({(0 : ℝ), 1} : Set ℝ) f x ≤ (1 - x) * f 0 + x * f 1 := by
    simpa [smul_eq_mul] using convexEnvelopeOf_le_sum_of_convexComb (S := ({(0 : ℝ), 1} : Set ℝ))
      (f := f) ⟨min (f 0) (f 1), by rintro _ ⟨y, rfl | rfl, rfl⟩ <;> simp⟩
      (s := ({(0 : Fin 2), 1} : Finset (Fin 2)))
      (w := fun i ↦ if i = 0 then 1 - x else x) (p := fun i ↦ if i = 0 then (0 : ℝ) else 1)
      (fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simp [sub_nonneg.mpr hx.2]
        · rw [Finset.mem_singleton.mp hi']; simp [hx.1])
      (by simp) (fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simp
        · rw [Finset.mem_singleton.mp hi']; simp)
  exact le_antisymm hge (le_convexEnvelopeOf_of_mem hmin (hconv_eq ▸ hx))

/-- **Positive witness (finite polytope union)**: on `[0, 1] ∪ [2, 3] ⊆ ℝ`, `|y - 1|` attains its
convex envelope via an affine minorant at every `x₀ ∈ convexHull ℝ S`. -/
theorem exists_affine_minorant_eq_convexEnvelopeOf_two_intervals {x₀ : ℝ}
    (hx₀ : x₀ ∈ convexHull ℝ
      (⋃ T ∈ ({Set.Icc (0 : ℝ) 1, Set.Icc (2 : ℝ) 3} : Finset (Set ℝ)), T)) :
    ∃ (ℓ : StrongDual ℝ ℝ) (c : ℝ),
      (∀ y ∈ ⋃ T ∈ ({Set.Icc (0 : ℝ) 1, Set.Icc (2 : ℝ) 3} : Finset (Set ℝ)), T,
        ℓ y + c ≤ |y - 1|) ∧
      ℓ x₀ + c = convexEnvelopeOf
        (⋃ T ∈ ({Set.Icc (0 : ℝ) 1, Set.Icc (2 : ℝ) 3} : Finset (Set ℝ)), T)
        (fun y ↦ |y - 1|) x₀ :=
  exists_affine_minorant_eq_convexEnvelopeOf_of_biUnion_isPolytope (K := 1) (fun T hT ↦ by
    rcases Finset.mem_insert.mp hT with rfl | hT'
    · exact ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩,
        by rw [← segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]; exact isPolytope_segment 0 1⟩
    · rw [Finset.mem_singleton.mp hT']
      exact ⟨⟨2, left_mem_Icc.mpr (by norm_num)⟩,
        by rw [← segment_eq_Icc (by norm_num : (2 : ℝ) ≤ 3)]; exact isPolytope_segment 2 3⟩)
    (lipschitzOnWith_iff_dist_le_mul.2 fun x _ y _ ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      exact (abs_abs_sub_abs_le_abs_sub (x - 1) (y - 1)).trans_eq (congrArg abs (by ring))) hx₀

/-- **Sharpness witness (Lipschitzness cannot be dropped at boundary points)**: on `[0, 1]`,
`f(y) = -Real.sqrt y` admits no affine minorant on `[0, 1]` attaining `convexEnvelopeOf` at `0`. -/
theorem not_exists_affine_minorant_eq_neg_sqrt_zero :
    ¬ ∃ (ℓ : StrongDual ℝ ℝ) (c : ℝ),
      (∀ y ∈ Set.Icc (0 : ℝ) 1, ℓ y + c ≤ -Real.sqrt y) ∧
        ℓ 0 + c = convexEnvelopeOf (Set.Icc (0 : ℝ) 1) (fun y ↦ -Real.sqrt y) 0 := by
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun y ↦ -Real.sqrt y) :=
    ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ by
      have hsq : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
        rw [Real.le_sqrt (by positivity) (by nlinarith [hx.1, hy.1])]
        set u := Real.sqrt x; set v := Real.sqrt y
        rw [← Real.sq_sqrt hx.1, ← Real.sq_sqrt hy.1]
        nlinarith [show a * (1 - a) = a * b by rw [show 1 - a = b by linarith],
          show b * (1 - b) = a * b by rw [show 1 - b = a by linarith]; ring,
          mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
      simp only [smul_eq_mul]; linarith⟩
  have henv0 : convexEnvelopeOf (Set.Icc (0 : ℝ) 1) (fun y ↦ -Real.sqrt y) 0 = 0 := by
    have hI :=
      (isConvexEnvelopeOf_of_convex (convex_Icc 0 1)).2 (IsConvexEnvelopeOn.of_convexOn hconv)
    simpa using (hI.eqOn_convexEnvelopeOf
      (subset_convexHull ℝ _ (left_mem_Icc.mpr zero_le_one))).symm
  rintro ⟨ℓ, c, hle, h0⟩
  rw [henv0, map_zero, zero_add] at h0; subst h0
  let m : ℝ := ℓ 1; let t : ℝ := min 1 ((|m| + 1)⁻¹ ^ 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (sq_pos_of_pos (inv_pos.mpr (by positivity)))
  have hbound := hle t ⟨ht_pos.le, min_le_left _ _⟩
  rw [add_zero, show ℓ t = m * t by
    simpa [m, smul_eq_mul, mul_comm] using map_smul ℓ t (1 : ℝ)] at hbound
  have hsqrt_t : Real.sqrt t ≤ (|m| + 1)⁻¹ :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (inv_nonneg.mpr (by positivity)))
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hmul : m * t = m * Real.sqrt t * Real.sqrt t := by
    rw [mul_assoc, Real.mul_self_sqrt ht_pos.le]
  have hcontra : -1 < m * Real.sqrt t := by
    have h1 : |m * Real.sqrt t| ≤ |m| * (|m| + 1)⁻¹ := by
      rw [abs_mul, abs_of_pos hsqrt_pos]; exact mul_le_mul_of_nonneg_left hsqrt_t (abs_nonneg m)
    have h2 : |m| * (|m| + 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity : (0 : ℝ) < |m| + 1)]; linarith
    linarith [neg_le_abs (m * Real.sqrt t)]
  nlinarith

end Witnesses

end Convex
