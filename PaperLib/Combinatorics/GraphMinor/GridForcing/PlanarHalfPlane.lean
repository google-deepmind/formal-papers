module

public import PaperLib.Combinatorics.RibbonGraph.Contraction
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Topology.Path.Arc
import TauCeti.Data.Fin.Basic

/-!
# Disjoint-Component Planarity and Half-Plane Planar Drawing of Genus-Zero Ribbon Graphs

This module proves two (under standard Lean axioms) topological planarity results in `ℂ` for finite
simple graphs:

1. **Connected-component assembly (`SimpleGraph.isTopologicallyPlanar_of_connectedComponents`)**:
   a finite simple graph `H` is topologically planar whenever each connected component
   `H.induce C.supp` is topologically planar, proved by bounding each component drawing inside a
   compact vertical strip via `IsCompact.exists_isMaxOn` and translating components into pairwise
   disjoint horizontal strips via `Homeomorph.addRight` and `IsPlanarDrawing.map_homeomorph`.
2. **Half-plane ribbon-graph drawing (`isTopologicallyPlanar_of_dartEulerChar_eq_two`)**:
   any connected finite simple graph `H` with `Nonempty H.Dart` admitting a rotation system
   `(ρ, α)` of dart Euler characteristic `TauCeti.dartEulerChar ρ α = 2` is topologically planar.
   Using `TauCeti.SpanningTreeContraction ρ α`, the tree involution `τ = α' * μ` is noncrossing; a
   lower-half-plane ribbon-tree drawing is built by induction on `involutionEdgeCount τ` (peeling
   an innermost chord at each step), and the noncrossing chord matching `μ` is routed in the upper
   half-plane by pairwise disjoint 45-degree tent arches.

## Main declarations
* `SimpleGraph.isTopologicallyPlanar_of_connectedComponents`
* `SimpleGraph.isTopologicallyPlanar_of_dartEulerChar_eq_two`
-/

@[expose] public section

namespace SimpleGraph

open Complex Equiv Equiv.Perm Function Set TauCeti

/-! ### 1. Piecewise-linear complex geometry and path-concatenation primitives -/

section ComplexGeomHelpers

private def mkC (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

@[simp] private lemma mkC_re (x y : ℝ) : (mkC x y).re = x := by simp [mkC]

@[simp] private lemma mkC_im (x y : ℝ) : (mkC x y).im = y := by simp [mkC]

private lemma mkC_inj {x₁ y₁ x₂ y₂ : ℝ} : mkC x₁ y₁ = mkC x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  simp [Complex.ext_iff, mkC]

private lemma continuous_mkC {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t ↦ mkC (f t) (g t)) :=
  (Complex.continuous_ofReal.comp hf).add ((Complex.continuous_ofReal.comp hg).mul continuous_const)

private def segPath (p q : ℂ) : _root_.Path p q where
  toFun t := p + ((t : ℝ) : ℂ) * (q - p)
  continuous_toFun := continuous_const.add
    ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const)
  source' := by simp
  target' := by simp

private lemma segPath_re (p q : ℂ) (t : unitInterval) :
    (segPath p q t).re = p.re + (t : ℝ) * (q.re - p.re) := by simp [segPath]

private lemma segPath_im (p q : ℂ) (t : unitInterval) :
    (segPath p q t).im = p.im + (t : ℝ) * (q.im - p.im) := by simp [segPath]

private lemma segPath_injective {p q : ℂ} (hpq : p ≠ q) : Injective (segPath p q) := fun _ _ hst ↦
  Subtype.ext (Complex.ofReal_inj.mp
    (mul_right_cancel₀ (sub_ne_zero.mpr hpq.symm) (add_left_cancel hst)))

private lemma segPath_im_lt {p q : ℂ} {y : ℝ} (hp : p.im < y) (hq : q.im ≤ y)
    {t : unitInterval} (ht : (t : ℝ) < 1) : (segPath p q t).im < y := by
  rw [segPath_im]; have := t.property.1; nlinarith

private lemma segPath_im_gt {p q : ℂ} {y : ℝ} (hp : y ≤ p.im) (hq : y < q.im)
    {t : unitInterval} (ht : 0 < (t : ℝ)) : y < (segPath p q t).im := by
  rw [segPath_im]; have := t.property.2; nlinarith

private lemma segPath_re_mem_Ioo {p q : ℂ} {a b : ℝ} (hp : p.re ∈ Ioo a b) (hq : q.re ∈ Ioo a b)
    (t : unitInterval) : (segPath p q t).re ∈ Ioo a b := by
  rw [segPath_re]; have ht0 : 0 ≤ (t : ℝ) := t.property.1; have ht1 : (t : ℝ) ≤ 1 := t.property.2
  rcases eq_or_lt_of_le ht0 with h0 | h0
  · rw [← h0]; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩

private lemma segPath_disj_fan {p q₁ q₂ : ℂ} {y : ℝ} (hp : p.im < y)
    (hq₁ : q₁.im = y) (hq₂ : q₂.im = y) (hne : q₁.re ≠ q₂.re) :
    Disjoint (segPath p q₁ '' Ioo (0 : unitInterval) 1)
      (segPath p q₂ '' Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr ?_; rintro _ ⟨s, hs, rfl⟩ ⟨t, _, heq⟩
  have him := congrArg Complex.im heq; have hre := congrArg Complex.re heq
  rw [segPath_im, segPath_im, hq₁, hq₂] at him; rw [segPath_re, segPath_re] at hre
  have hst : (s : ℝ) = (t : ℝ) := by nlinarith
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1; rw [← hst] at hre; exact hne (by nlinarith)

private def tentPath (a b : ℝ) : _root_.Path (mkC a 0) (mkC b 0) where
  toFun t := mkC (a + (t : ℝ) * (b - a)) ((b - a) * min (t : ℝ) (1 - (t : ℝ)))
  continuous_toFun := continuous_mkC
    (continuous_const.add (continuous_subtypeVal.mul continuous_const))
    (continuous_const.mul
      (continuous_subtypeVal.min (continuous_const.sub continuous_subtypeVal)))
  source' := by simp [mkC]
  target' := by simp [mkC]

private lemma tentPath_re (a b : ℝ) (t : unitInterval) :
    (tentPath a b t).re = a + (t : ℝ) * (b - a) := by simp [tentPath]

private lemma tentPath_im (a b : ℝ) (t : unitInterval) :
    (tentPath a b t).im = (b - a) * min (t : ℝ) (1 - (t : ℝ)) := by simp [tentPath]

private lemma tentPath_im_eq_min_re {a b : ℝ} (hab : a < b) (t : unitInterval) :
    (tentPath a b t).im = min ((tentPath a b t).re - a) (b - (tentPath a b t).re) := by
  rw [tentPath_im, tentPath_re, mul_min_of_nonneg _ _ (by linarith)]; congr 1 <;> ring

private lemma tentPath_injective {a b : ℝ} (hab : a < b) : Injective (tentPath a b) := by
  intro _ _ hst; have hre := congrArg Complex.re hst; rw [tentPath_re, tentPath_re] at hre
  exact Subtype.ext (by nlinarith)

private lemma tentPath_im_pos {a b : ℝ} (hab : a < b) {t : unitInterval}
    (ht : t ∈ Ioo (0 : unitInterval) 1) : 0 < (tentPath a b t).im := by
  rw [tentPath_im]; have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
  exact mul_pos (by linarith) (lt_min ht0 (by linarith))

private lemma tentPath_re_mem_Ioo {a b : ℝ} (hab : a < b) {t : unitInterval}
    (ht : t ∈ Ioo (0 : unitInterval) 1) : (tentPath a b t).re ∈ Ioo a b := by
  rw [tentPath_re]; have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
  exact ⟨by nlinarith, by nlinarith⟩

private lemma tentPath_disj_of_noncrossing {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hnc : b₁ < a₂ ∨ b₂ < a₁ ∨ (a₁ < a₂ ∧ b₂ < b₁) ∨ (a₂ < a₁ ∧ b₁ < b₂)) :
    Disjoint (tentPath a₁ b₁ '' Ioo (0 : unitInterval) 1)
      (tentPath a₂ b₂ '' Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr ?_; rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
  have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
  have hx₁ := tentPath_re_mem_Ioo h₁ hs; have hx₂ := tentPath_re_mem_Ioo h₂ ht
  rw [tentPath_im_eq_min_re h₁ s, tentPath_im_eq_min_re h₂ t, hre] at him
  rcases hnc with h | h | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · linarith [hx₁.2, hx₂.1]
  · linarith [hx₂.2, hx₁.1]
  · have hlt : min ((tentPath a₁ b₁ s).re - a₂) (b₂ - (tentPath a₁ b₁ s).re) <
        min ((tentPath a₁ b₁ s).re - a₁) (b₁ - (tentPath a₁ b₁ s).re) :=
      lt_min (min_lt_of_left_lt (by linarith)) (min_lt_of_right_lt (by linarith))
    linarith
  · have hlt : min ((tentPath a₁ b₁ s).re - a₁) (b₁ - (tentPath a₁ b₁ s).re) <
        min ((tentPath a₁ b₁ s).re - a₂) (b₂ - (tentPath a₁ b₁ s).re) :=
      lt_min (min_lt_of_left_lt (by linarith)) (min_lt_of_right_lt (by linarith))
    linarith

private lemma path_trans_injective {x y z : ℂ} {γ₁ : _root_.Path x y} {γ₂ : _root_.Path y z}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hinter : range γ₁ ∩ range γ₂ = {y}) :
    Injective (γ₁.trans γ₂) := by
  intro s t hst
  rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have h := congrArg Subtype.val (hγ₁ hst); exact Subtype.ext (by linarith)
  · have hm : γ₁ ⟨2 * (s : ℝ), _⟩ = y :=
      mem_singleton_iff.mp (hinter.subset ⟨mem_range_self _, ⟨_, hst.symm⟩⟩)
    have hs1 : 2 * (s : ℝ) = 1 := congrArg Subtype.val (hγ₁ (hm.trans γ₁.target.symm))
    have ht0 : 2 * (t : ℝ) - 1 = 0 :=
      congrArg Subtype.val (hγ₂ ((hst.symm.trans hm).trans γ₂.source.symm))
    exact Subtype.ext (by linarith)
  · have hm : γ₁ ⟨2 * (t : ℝ), _⟩ = y :=
      mem_singleton_iff.mp (hinter.subset ⟨mem_range_self _, ⟨_, hst⟩⟩)
    have ht1 : 2 * (t : ℝ) = 1 := congrArg Subtype.val (hγ₁ (hm.trans γ₁.target.symm))
    have hs0 : 2 * (s : ℝ) - 1 = 0 :=
      congrArg Subtype.val (hγ₂ ((hst.trans hm).trans γ₂.source.symm))
    exact Subtype.ext (by linarith)
  · have h := congrArg Subtype.val (hγ₂ hst); exact Subtype.ext (by linarith)

private lemma path_trans_image_Ioo {x y z : ℂ} (γ₁ : _root_.Path x y) (γ₂ : _root_.Path y z) :
    (γ₁.trans γ₂) '' Ioo (0 : unitInterval) 1 =
      (γ₁ '' Ioo (0 : unitInterval) 1 ∪ {y}) ∪ γ₂ '' Ioo (0 : unitInterval) 1 := by
  ext p; simp only [mem_image, mem_Ioo, mem_union, mem_singleton_iff]; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0; have ht1' : (t : ℝ) < 1 := ht1
    rw [_root_.Path.trans_apply]; split_ifs with hhalf
    · rcases lt_or_eq_of_le hhalf with hlt | heq
      · exact Or.inl (Or.inl ⟨⟨2 * (t : ℝ), by linarith, by linarith⟩,
          ⟨show (0 : ℝ) < 2 * (t : ℝ) by linarith, show 2 * (t : ℝ) < 1 by linarith⟩, rfl⟩)
      · refine Or.inl (Or.inr ?_)
        have h1 : (⟨2 * (t : ℝ), by linarith, by linarith⟩ : unitInterval) = 1 :=
          Subtype.ext (by dsimp; linarith)
        rw [h1, γ₁.target]
    · push Not at hhalf
      exact Or.inr ⟨⟨2 * (t : ℝ) - 1, by linarith, by linarith⟩,
        ⟨show (0 : ℝ) < 2 * (t : ℝ) - 1 by linarith, show 2 * (t : ℝ) - 1 < 1 by linarith⟩, rfl⟩
  · rintro ((⟨s, ⟨hs0, hs1⟩, rfl⟩ | rfl) | ⟨s, ⟨hs0, hs1⟩, rfl⟩)
    · have hs0' : (0 : ℝ) < (s : ℝ) := hs0; have hs1' : (s : ℝ) < 1 := hs1
      refine ⟨⟨(s : ℝ) / 2, by linarith, by linarith⟩,
        ⟨show (0 : ℝ) < (s : ℝ) / 2 by linarith, show (s : ℝ) / 2 < 1 by linarith⟩, ?_⟩
      have hle : (s : ℝ) / 2 ≤ 1 / 2 := by linarith
      rw [_root_.Path.trans_apply]; simp only [hle, ↓reduceDIte]
      congr 1; exact Subtype.ext (by dsimp; ring)
    · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩, ?_⟩
      have hle : (1 / 2 : ℝ) ≤ 1 / 2 := le_refl _
      rw [_root_.Path.trans_apply]; simp only [hle, ↓reduceDIte]
      have h1 : (⟨2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩ : unitInterval) = 1 :=
        Subtype.ext (by norm_num)
      rw [h1, γ₁.target]
    · have hs0' : (0 : ℝ) < (s : ℝ) := hs0; have hs1' : (s : ℝ) < 1 := hs1
      refine ⟨⟨((s : ℝ) + 1) / 2, by linarith, by linarith⟩,
        ⟨show (0 : ℝ) < ((s : ℝ) + 1) / 2 by linarith,
          show ((s : ℝ) + 1) / 2 < 1 by linarith⟩, ?_⟩
      have hgt : ¬ ((s : ℝ) + 1) / 2 ≤ 1 / 2 := by linarith
      rw [_root_.Path.trans_apply]; simp only [hgt, ↓reduceDIte]
      congr 1; exact Subtype.ext (by dsimp; ring)

private lemma path_symm_image_Ioo {x y : ℂ} (γ : _root_.Path x y) :
    γ.symm '' Ioo (0 : unitInterval) 1 = γ '' Ioo (0 : unitInterval) 1 := by
  ext p; simp only [mem_image, mem_Ioo, _root_.Path.symm_apply]; refine ⟨?_, ?_⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0; have ht1' : (t : ℝ) < 1 := ht1
    exact ⟨unitInterval.symm t,
      ⟨show (0 : ℝ) < 1 - (t : ℝ) by linarith, show 1 - (t : ℝ) < 1 by linarith⟩, rfl⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0; have ht1' : (t : ℝ) < 1 := ht1
    exact ⟨unitInterval.symm t,
      ⟨show (0 : ℝ) < 1 - (t : ℝ) by linarith, show 1 - (t : ℝ) < 1 by linarith⟩,
      by simp [unitInterval.symm_symm]⟩

private lemma path_range_inter_of_im_sep {x y z : ℂ} {γ₁ : _root_.Path x y} {γ₂ : _root_.Path y z}
    {y₀ : ℝ} (hy : y.im = y₀)
    (h₁ : ∀ t : unitInterval, (t : ℝ) < 1 → (γ₁ t).im < y₀)
    (h₂ : ∀ t : unitInterval, 0 < (t : ℝ) → y₀ < (γ₂ t).im) :
    range γ₁ ∩ range γ₂ = {y} := by
  refine Subset.antisymm ?_ (by rintro _ rfl; exact ⟨γ₁.target_mem_range, γ₂.source_mem_range⟩)
  rintro _ ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
  by_cases hs : (s : ℝ) < 1
  · have hlt := h₁ s hs
    by_cases ht : 0 < (t : ℝ)
    · linarith [h₂ t ht, congrArg Complex.im hst]
    · have ht0 : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht) t.property.1)
      rw [ht0, γ₂.source] at hst; linarith [congrArg Complex.im hst]
  · have hs1 : s = 1 := Subtype.ext (le_antisymm s.property.2 (not_lt.mp hs))
    rw [hs1, γ₁.target]; exact mem_singleton y

private lemma path_trans_segPath_im_lt {a b c : ℂ} (γ₁ : _root_.Path a b) {y₀ y : ℝ}
    (hb : b.im = y₀) (hc : c.im ≤ y) (h₁ : ∀ t : unitInterval, (t : ℝ) < 1 → (γ₁ t).im < y₀)
    (hy : y₀ < y) {t : unitInterval} (ht : (t : ℝ) < 1) : (γ₁.trans (segPath b c) t).im < y := by
  rw [_root_.Path.trans_apply]; split_ifs with hh
  · by_cases hlt : 2 * (t : ℝ) < 1
    · linarith [h₁ ⟨2 * (t : ℝ), by linarith [t.property.1], by linarith⟩ hlt]
    · have h1 : (⟨2 * (t : ℝ), by linarith [t.property.1], by linarith⟩ : unitInterval) = 1 :=
        Subtype.ext (by change 2 * (t : ℝ) = 1; linarith)
      rw [h1, γ₁.target, hb]; linarith
  · have ht' : (⟨2 * (t : ℝ) - 1, by linarith [not_le.mp hh], by linarith [t.property.2]⟩ :
        unitInterval).val < 1 := by dsimp; linarith
    exact segPath_im_lt (by linarith) hc ht'

end ComplexGeomHelpers

/-! ### 2. Topological planarity from connected components -/

section ConnectedComponentsPlanarity

/-- A finite simple graph `H` is topologically planar whenever every connected component
`H.induce C.supp` is topologically planar. -/
theorem isTopologicallyPlanar_of_connectedComponents {V : Type*} [Finite V] {H : SimpleGraph V}
    (hC : ∀ C : H.ConnectedComponent, (H.induce C.supp).IsTopologicallyPlanar) :
    H.IsTopologicallyPlanar := by
  classical
  let Comp := H.ConnectedComponent
  have : Finite Comp := Finite.of_surjective H.connectedComponentMk fun C ↦
    let ⟨x, hx⟩ := C.nonempty_supp; ⟨x, (C.mem_supp_iff x).mp hx⟩
  let _ : Fintype Comp := Fintype.ofFinite Comp
  let idx : Comp ≃ Fin (Fintype.card Comp) := Fintype.equivFin Comp
  let νC (C : Comp) : C.supp → ℂ := (isTopologicallyPlanar_iff.mp (hC C)).choose
  let γC (C : Comp) :
      ∀ ⦃u v : C.supp⦄, (H.induce C.supp).Adj u v → _root_.Path (νC C u) (νC C v) :=
    (isTopologicallyPlanar_iff.mp (hC C)).choose_spec.choose
  have hDC (C : Comp) : (H.induce C.supp).IsPlanarDrawing (νC C) (γC C) :=
    (isTopologicallyPlanar_iff.mp (hC C)).choose_spec.choose_spec
  have hbound : ∀ C : Comp, ∃ B : ℝ, 1 ≤ B ∧
      (∀ v : C.supp, |(νC C v).re| ≤ B) ∧
      (∀ ⦃u v : C.supp⦄ (h : (H.induce C.supp).Adj u v) (t : unitInterval),
        |(γC C h t).re| ≤ B) := by
    intro C
    let _ : Fintype C.supp := Fintype.ofFinite C.supp
    have hedge_max : ∀ {u v : C.supp} (h : (H.induce C.supp).Adj u v),
        ∃ b : ℝ, 0 ≤ b ∧ ∀ t : unitInterval, |(γC C h t).re| ≤ b := fun h ↦ by
      have hcont : Continuous (fun t : unitInterval ↦ |(γC C h t).re|) :=
        continuous_abs.comp (Complex.continuous_re.comp (γC C h).continuous)
      obtain ⟨t₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
      exact ⟨|(γC C h t₀).re|, abs_nonneg _, fun t ↦ hmax (Set.mem_univ t)⟩
    let eb (u v : C.supp) : ℝ :=
      if h : (H.induce C.supp).Adj u v then (hedge_max h).choose else 0
    have heb0 (u v : C.supp) : 0 ≤ eb u v := by
      dsimp only [eb]; split_ifs with h; exacts [(hedge_max h).choose_spec.1, le_refl 0]
    let B : ℝ := 1 + ∑ v : C.supp, |(νC C v).re| + ∑ u : C.supp, ∑ v : C.supp, eb u v
    have hs1 : 0 ≤ ∑ v : C.supp, |(νC C v).re| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hs2 : 0 ≤ ∑ u : C.supp, ∑ v : C.supp, eb u v :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ heb0 u v
    refine ⟨B, by linarith, fun v ↦ ?_, fun {u v} h t ↦ ?_⟩
    · have hv : |(νC C v).re| ≤ ∑ w : C.supp, |(νC C w).re| :=
        Finset.single_le_sum (f := fun w : C.supp ↦ |(νC C w).re|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v)
      linarith
    · have h1 : |(γC C h t).re| ≤ eb u v := by
        simpa only [eb, h, ↓reduceDIte] using (hedge_max h).choose_spec.2 t
      have h2 : eb u v ≤ ∑ v' : C.supp, eb u v' :=
        Finset.single_le_sum (f := fun v' : C.supp ↦ eb u v')
          (fun v' _ ↦ heb0 u v') (Finset.mem_univ v)
      have h3 : ∑ v' : C.supp, eb u v' ≤ ∑ u' : C.supp, ∑ v' : C.supp, eb u' v' :=
        Finset.single_le_sum (f := fun u' : C.supp ↦ ∑ v' : C.supp, eb u' v')
          (fun u' _ ↦ Finset.sum_nonneg fun v' _ ↦ heb0 u' v') (Finset.mem_univ u)
      linarith
  let B (C : Comp) : ℝ := (hbound C).choose
  have hB1 (C : Comp) : 1 ≤ B C := (hbound C).choose_spec.1
  have hBv (C : Comp) (v : C.supp) : |(νC C v).re| ≤ B C := (hbound C).choose_spec.2.1 v
  have hBe (C : Comp) {u v : C.supp} (h : (H.induce C.supp).Adj u v) (t : unitInterval) :
      |(γC C h t).re| ≤ B C := (hbound C).choose_spec.2.2 h t
  let M : ℝ := 1 + ∑ C : Comp, B C
  have hM_gt (C : Comp) : B C < M := by
    have hle : B C ≤ ∑ D : Comp, B D :=
      Finset.single_le_sum (f := B) (fun D _ ↦ by linarith [hB1 D]) (Finset.mem_univ C)
    linarith
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ D : Comp, B D := Finset.sum_nonneg fun D _ ↦ by linarith [hB1 D]
    linarith
  let shift (C : Comp) : ℂ ≃ₜ ℂ := Homeomorph.addRight (((3 * ((idx C).val : ℝ) * M : ℝ) : ℂ))
  let νS (C : Comp) : C.supp → ℂ := shift C ∘ νC C
  let γS (C : Comp) :
      ∀ ⦃u v : C.supp⦄, (H.induce C.supp).Adj u v → _root_.Path (νS C u) (νS C v) :=
    fun _ _ h ↦ (γC C h).map (shift C).continuous
  have hDS (C : Comp) : (H.induce C.supp).IsPlanarDrawing (νS C) (γS C) :=
    (hDC C).map_homeomorph (shift C)
  have hstrip_v (C : Comp) (v : C.supp) :
      3 * ((idx C).val : ℝ) * M - M < (νS C v).re ∧
        (νS C v).re < 3 * ((idx C).val : ℝ) * M + M := by
    have hre : (νS C v).re = (νC C v).re + 3 * ((idx C).val : ℝ) * M := by simp [νS, shift]
    have := abs_le.mp (hBv C v); have := hM_gt C; exact ⟨by linarith, by linarith⟩
  have hstrip_e (C : Comp) {u v : C.supp} (h : (H.induce C.supp).Adj u v) (t : unitInterval) :
      3 * ((idx C).val : ℝ) * M - M < (γS C h t).re ∧
        (γS C h t).re < 3 * ((idx C).val : ℝ) * M + M := by
    have hre : (γS C h t).re = (γC C h t).re + 3 * ((idx C).val : ℝ) * M := by
      change (shift C (γC C h t)).re = _; simp [shift]
    have := abs_le.mp (hBe C h t); have := hM_gt C; exact ⟨by linarith, by linarith⟩
  have hstrip_disj : ∀ {C₁ C₂ : Comp} {z : ℂ},
      3 * ((idx C₁).val : ℝ) * M - M < z.re → z.re < 3 * ((idx C₁).val : ℝ) * M + M →
      3 * ((idx C₂).val : ℝ) * M - M < z.re → z.re < 3 * ((idx C₂).val : ℝ) * M + M →
      C₁ = C₂ := by
    intro C₁ C₂ z h1l h1u h2l h2u
    by_contra hne
    have hne_val : (idx C₁).val ≠ (idx C₂).val := fun h ↦ hne (idx.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have : ((idx C₁).val : ℝ) + 1 ≤ ((idx C₂).val : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have : ((idx C₂).val : ℝ) + 1 ≤ ((idx C₁).val : ℝ) := by exact_mod_cast hgt
      nlinarith
  let mkMem (v : V) : v ∈ (H.connectedComponentMk v).supp :=
    (ConnectedComponent.mem_supp_iff _ v).mpr rfl
  let ν (v : V) : ℂ := νS (H.connectedComponentMk v) ⟨v, mkMem v⟩
  have hν_eq : ∀ {C : Comp} {v : V} (hv : v ∈ C.supp), ν v = νS C ⟨v, hv⟩ := by
    intro C v hv; have hCeq : H.connectedComponentMk v = C := (C.mem_supp_iff v).mp hv
    subst hCeq; rfl
  let γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v) := fun u v h ↦
    let C := H.connectedComponentMk u
    let hu : u ∈ C.supp := mkMem u
    let hv : v ∈ C.supp := (C.mem_supp_iff v).mpr (ConnectedComponent.eq.mpr h.symm.reachable)
    (γS C (show (H.induce C.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)).cast (hν_eq hu) (hν_eq hv)
  have hγ_eq : ∀ {C : Comp} {u v : V} (hu : u ∈ C.supp) (hv : v ∈ C.supp) (h : H.Adj u v)
      (t : unitInterval), γ h t = γS C (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) h t := by
    intro C u v hu _ h t
    have hCeq : H.connectedComponentMk u = C := (C.mem_supp_iff u).mp hu
    subst hCeq; rfl
  refine IsPlanarDrawing.of_unsymmetrized (ν := ν) ?_ γ ?_ ?_ ?_
  · intro u v heq
    have h1 := hstrip_v (H.connectedComponentMk u) ⟨u, mkMem u⟩
    have h2 := hstrip_v (H.connectedComponentMk v) ⟨v, mkMem v⟩
    have h2' : 3 * ((idx (H.connectedComponentMk v)).val : ℝ) * M - M < (ν u).re ∧
        (ν u).re < 3 * ((idx (H.connectedComponentMk v)).val : ℝ) * M + M := by
      rw [heq]; exact h2
    have hCeq : H.connectedComponentMk u = H.connectedComponentMk v :=
      hstrip_disj h1.1 h1.2 h2'.1 h2'.2
    have hvC : v ∈ (H.connectedComponentMk u).supp :=
      (ConnectedComponent.mem_supp_iff _ v).mpr hCeq.symm
    have h12 : νS (H.connectedComponentMk u) ⟨u, mkMem u⟩ =
        νS (H.connectedComponentMk u) ⟨v, hvC⟩ := by rw [← hν_eq (mkMem u), ← hν_eq hvC, heq]
    exact congrArg (fun z : (H.connectedComponentMk u).supp ↦ z.val) ((hDS _).injective_vertex h12)
  · intro u v h; exact (hDS _).injective_arc _
  · intro u v h w ⟨t, ht, htw⟩
    have hw_strip := hstrip_v (H.connectedComponentMk w) ⟨w, mkMem w⟩
    have he_strip := hstrip_e (H.connectedComponentMk u) (u := ⟨u, mkMem u⟩)
      (v := ⟨v, (ConnectedComponent.mem_supp_iff _ v).mpr
        (ConnectedComponent.eq.mpr h.symm.reachable)⟩) h t
    have he' : 3 * ((idx (H.connectedComponentMk u)).val : ℝ) * M - M < (ν w).re ∧
        (ν w).re < 3 * ((idx (H.connectedComponentMk u)).val : ℝ) * M + M := by
      rw [← htw]; exact he_strip
    have hCeq : H.connectedComponentMk w = H.connectedComponentMk u :=
      hstrip_disj hw_strip.1 hw_strip.2 he'.1 he'.2
    have hwC : w ∈ (H.connectedComponentMk u).supp :=
      (ConnectedComponent.mem_supp_iff _ w).mpr hCeq
    exact (hDS (H.connectedComponentMk u)).vertex_notMem_image_Ioo _ ⟨w, hwC⟩
      ⟨t, ht, htw.trans (hν_eq hwC)⟩
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨t, ht, rfl⟩ ⟨t', ht', heq⟩
    let C := H.connectedComponentMk u
    have hu : u ∈ C.supp := mkMem u
    have hv : v ∈ C.supp := (C.mem_supp_iff v).mpr (ConnectedComponent.eq.mpr h.symm.reachable)
    have h1 := hstrip_e C (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) h t
    have h2 := hstrip_e (H.connectedComponentMk u') (u := ⟨u', mkMem u'⟩)
      (v := ⟨v', (ConnectedComponent.mem_supp_iff _ v').mpr
        (ConnectedComponent.eq.mpr h'.symm.reachable)⟩) h' t'
    have h2' : 3 * ((idx (H.connectedComponentMk u')).val : ℝ) * M - M < (γ h t).re ∧
        (γ h t).re < 3 * ((idx (H.connectedComponentMk u')).val : ℝ) * M + M := by
      rw [← heq]; exact h2
    have hCeq : C = H.connectedComponentMk u' := hstrip_disj h1.1 h1.2 h2'.1 h2'.2
    have hu' : u' ∈ C.supp := (C.mem_supp_iff u').mpr hCeq.symm
    have hv' : v' ∈ C.supp :=
      (C.mem_supp_iff v').mpr ((ConnectedComponent.eq.mpr h'.symm.reachable).trans hCeq.symm)
    have hne' : s((⟨u, hu⟩ : C.supp), ⟨v, hv⟩) ≠ s((⟨u', hu'⟩ : C.supp), ⟨v', hv'⟩) := by
      intro hp; apply hne
      rcases Sym2.eq_iff.mp hp with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [show u = u' from congrArg Subtype.val h1', show v = v' from congrArg Subtype.val h2']
      · rw [show u = v' from congrArg Subtype.val h1', show v = u' from congrArg Subtype.val h2',
          Sym2.eq_swap]
    exact Set.disjoint_left.mp ((hDS C).disjoint_image_Ioo (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)
        (u' := ⟨u', hu'⟩) (v' := ⟨v', hv'⟩) h h' hne')
      ⟨t, ht, (hγ_eq hu hv h t).symm⟩ ⟨t', ht', (hγ_eq hu' hv' h' t').symm.trans heq⟩

end ConnectedComponentsPlanarity

/-! ### 3. Innermost-chord peeling for noncrossing involutions -/

section InnermostChordPeeling

private def skipEmb {N : ℕ} {l r : Fin N} (hlr : l < r)
    (i : Fin (N - (r.val - l.val))) : Fin N :=
  if hi : i.val < l.val then ⟨i.val, by have := l.isLt; omega⟩
  else ⟨i.val + (r.val - l.val), by
    have := i.isLt; have := r.isLt; have : l.val < r.val := hlr; omega⟩

private lemma skipEmb_strictMono {N : ℕ} {l r : Fin N} (hlr : l < r) :
    StrictMono (skipEmb hlr) := by
  intro i j hij
  have hij' : i.val < j.val := hij; have hlr' : l.val < r.val := hlr
  have := i.isLt; have := j.isLt; have := l.isLt; have := r.isLt
  simp only [Fin.lt_def, skipEmb]; split_ifs <;> dsimp <;> omega

private lemma skipEmb_l' {N : ℕ} {l r : Fin N} (hlr : l < r) :
    skipEmb hlr ⟨l.val, by have := r.isLt; have : l.val < r.val := hlr; omega⟩ = r := by
  ext; simp only [skipEmb, lt_irrefl, ↓reduceDIte]; have : l.val < r.val := hlr; omega

private lemma skipEmb_mem_range_iff {N : ℕ} {l r : Fin N} (hlr : l < r) (x : Fin N) :
    (∃ i, skipEmb hlr i = x) ↔ x < l ∨ r ≤ x := by
  have hlr' : l.val < r.val := hlr; have hxN := x.isLt; have hrN := r.isLt
  constructor
  · rintro ⟨i, rfl⟩; have := i.isLt; have := l.isLt
    simp only [Fin.lt_def, Fin.le_def, skipEmb]; split_ifs <;> dsimp <;> omega
  · intro hx
    by_cases hxl : x.val < l.val
    · exact ⟨⟨x.val, by omega⟩, Fin.ext (by simp [skipEmb, hxl])⟩
    · have hrx : r.val ≤ x.val := hx.elim (fun h ↦ (hxl h).elim) id
      refine ⟨⟨x.val - (r.val - l.val), by omega⟩, Fin.ext ?_⟩
      have hnot : ¬ x.val - (r.val - l.val) < l.val := by omega
      simp only [skipEmb, hnot, ↓reduceDIte]; omega

private def skipProj {N : ℕ} {l r : Fin N} (hlr : l < r)
    (x : Fin N) (hx : x < l ∨ r ≤ x) : Fin (N - (r.val - l.val)) :=
  if hxl : x.val < l.val then ⟨x.val, by have := r.isLt; have : l.val < r.val := hlr; omega⟩
  else ⟨x.val - (r.val - l.val), by
    have := x.isLt; have := r.isLt; have : l.val < r.val := hlr
    have : r.val ≤ x.val := hx.elim (fun h ↦ (hxl h).elim) id; omega⟩

private lemma skipEmb_skipProj {N : ℕ} {l r : Fin N} (hlr : l < r)
    (x : Fin N) (hx : x < l ∨ r ≤ x) : skipEmb hlr (skipProj hlr x hx) = x := by
  have hlr' : l.val < r.val := hlr
  ext; simp only [skipProj, skipEmb]
  by_cases hxl : x.val < l.val
  · simp [hxl]
  · have hrx : r.val ≤ x.val := hx.elim (fun h ↦ (hxl h).elim) id
    have hnot : ¬ x.val - (r.val - l.val) < l.val := by omega
    simp only [hxl, ↓reduceDIte, hnot]; omega

private lemma skipProj_skipEmb {N : ℕ} {l r : Fin N} (hlr : l < r)
    (i : Fin (N - (r.val - l.val))) (hx : skipEmb hlr i < l ∨ r ≤ skipEmb hlr i) :
    skipProj hlr (skipEmb hlr i) hx = i :=
  (skipEmb_strictMono hlr).injective (skipEmb_skipProj hlr (skipEmb hlr i) hx)

private lemma peel_step_combinatorics {N : ℕ} {τ : Perm (Fin N)}
    (hτ_inv : Involutive τ) (hτ_nc : τ.IsNoncrossingMatching)
    {l : Fin N} (hlr : l < τ l) (hmid : ∀ x : Fin N, l < x → x < τ l → τ x = x) :
    let r := τ l
    let N' := N - (r.val - l.val)
    let l' : Fin N' := ⟨l.val, by have := r.isLt; have : l.val < r.val := hlr; omega⟩
    ∃ (τ' : Perm (Fin N')),
      Involutive τ' ∧
      τ'.IsNoncrossingMatching ∧
      τ' l' = l' ∧
      (∀ i : Fin N', i ≠ l' → skipEmb hlr (τ' i) = τ (skipEmb hlr i)) ∧
      involutionEdgeCount τ' + 1 = involutionEdgeCount τ ∧
      (∀ i : Fin N', skipEmb hlr ((τ' * finRotate N') i) = (τ * finRotate N) (skipEmb hlr i)) ∧
      (∀ x : Fin N, (τ * finRotate N).SameCycle l x ↔ l ≤ x ∧ x < r) := by
  classical
  intro r N' l'
  have hlr' : l.val < r.val := hlr; have hrN := r.isLt; have hlN := l.isLt
  have hτr : τ r = l := hτ_inv l
  have hl'_emb : skipEmb hlr l' = r := skipEmb_l' hlr
  have hτ_closed : ∀ i : Fin N', i ≠ l' → skipEmb hlr i < l ∨ r < skipEmb hlr i := fun i hi ↦ by
    rcases (skipEmb_mem_range_iff hlr (skipEmb hlr i)).mp ⟨i, rfl⟩ with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (lt_of_le_of_ne h2 fun hreq ↦ hi
        ((skipEmb_strictMono hlr).injective (hreq.symm.trans hl'_emb.symm)))
  have hτ_img : ∀ i : Fin N', i ≠ l' → τ (skipEmb hlr i) < l ∨ r < τ (skipEmb hlr i) := by
    intro i hi; have hx := hτ_closed i hi
    by_contra hnot; push Not at hnot
    rcases eq_or_lt_of_le hnot.1 with h1 | h1
    · have h2 : skipEmb hlr i = r := by rw [← hτ_inv (skipEmb hlr i), ← h1]
      rcases hx with h | h
      · rw [h2] at h; exact lt_asymm hlr h
      · rw [h2] at h; exact lt_irrefl r h
    · rcases eq_or_lt_of_le hnot.2 with h2 | h2
      · have h3 : skipEmb hlr i = l := by rw [← hτ_inv (skipEmb hlr i), h2, hτr]
        rcases hx with h | h
        · rw [h3] at h; exact lt_irrefl l h
        · rw [h3] at h; exact lt_asymm hlr h
      · have hfix := hmid (τ (skipEmb hlr i)) h1 h2; rw [hτ_inv] at hfix
        rcases hx with h | h
        · rw [hfix] at h; exact lt_asymm h1 h
        · rw [hfix] at h; exact lt_asymm h2 h
  let f (i : Fin N') : Fin N' :=
    if hi : i = l' then l' else skipProj hlr (τ (skipEmb hlr i)) ((hτ_img i hi).imp id le_of_lt)
  have hf_ne {i : Fin N'} (hi : i ≠ l') : f i ≠ l' := fun heq ↦ by
    have h1 : skipEmb hlr (f i) = r := by rw [heq, hl'_emb]
    have h2 : skipEmb hlr (f i) = τ (skipEmb hlr i) := by
      simp only [f, hi, ↓reduceDIte, skipEmb_skipProj]
    have h3 : τ (skipEmb hlr i) = r := h2.symm.trans h1
    rcases hτ_img i hi with h | h
    · rw [h3] at h; exact lt_asymm hlr h
    · rw [h3] at h; exact lt_irrefl r h
  have hf_inv : Involutive f := fun i ↦ by
    by_cases hi : i = l'
    · subst hi; simp [f]
    · apply (skipEmb_strictMono hlr).injective
      have hfi := hf_ne hi
      have h1 : skipEmb hlr (f (f i)) = τ (skipEmb hlr (f i)) := by
        simp only [f, hfi, ↓reduceDIte, skipEmb_skipProj]
      have h2 : skipEmb hlr (f i) = τ (skipEmb hlr i) := by
        simp only [f, hi, ↓reduceDIte, skipEmb_skipProj]
      rw [h1, h2, hτ_inv]
  let τ' : Perm (Fin N') := hf_inv.toPerm f
  have hτ'_inv : Involutive τ' := hf_inv
  have hτ'_l' : τ' l' = l' := by simp [τ', f]
  have hτ'_ne (i : Fin N') (hi : i ≠ l') : skipEmb hlr (τ' i) = τ (skipEmb hlr i) := by
    simp only [τ', Involutive.coe_toPerm, f, hi, ↓reduceDIte, skipEmb_skipProj]
  have hτ'_nc : τ'.IsNoncrossingMatching := by
    let τ₀ : Perm (Fin N) := Equiv.swap l r * τ
    have hτ₀_nc : τ₀.IsNoncrossingMatching := hτ_nc.of_forall_apply_eq_or fun x ↦ by
      rcases hτ_inv.swap_mul_apply_eq_self_or l x with ⟨-, hx⟩ | ⟨-, -, hx⟩
      exacts [Or.inl hx, Or.inr hx]
    refine hτ₀_nc.of_semiconj (skipEmb_strictMono hlr) fun i ↦ ?_
    by_cases hi : i = l'
    · subst hi; rw [hτ'_l', hl'_emb]; simp [τ₀, hτr]
    · rw [hτ'_ne i hi]
      have hx := hτ_closed i hi
      have hxl : skipEmb hlr i ≠ l := hx.elim ne_of_lt fun h ↦ ne_of_gt (hlr.trans h)
      have hxr : skipEmb hlr i ≠ r := hx.elim (fun h ↦ ne_of_lt (h.trans hlr)) ne_of_gt
      have hτl : τ (skipEmb hlr i) ≠ l := fun h ↦ hxr (by rw [← hτ_inv (skipEmb hlr i), h])
      have hτr' : τ (skipEmb hlr i) ≠ r := fun h ↦ hxl (by rw [← hτ_inv (skipEmb hlr i), h, hτr])
      simp [τ₀, Equiv.swap_apply_of_ne_of_ne hτl hτr']
  have hedge : involutionEdgeCount τ' + 1 = involutionEdgeCount τ := by
    have h1 := two_mul_involutionEdgeCount hτ_inv
    have h2 := two_mul_involutionEdgeCount hτ'_inv
    let φ : {i : Fin N' // τ' i ≠ i} ⊕ Bool → {x : Fin N // τ x ≠ x} :=
      Sum.elim
        (fun i ↦ ⟨skipEmb hlr i.val, fun h ↦ i.property ((skipEmb_strictMono hlr).injective
          (by rw [hτ'_ne i.val (fun heq ↦ i.property (heq ▸ hτ'_l')), h]))⟩)
        (fun b ↦ if b then ⟨l, ne_of_gt hlr⟩ else ⟨r, by rw [hτr]; exact ne_of_lt hlr⟩)
    have hbij : Bijective φ := by
      refine ⟨?_, ?_⟩
      · rintro (i₁ | b₁) (i₂ | b₂) heq
        · exact congrArg Sum.inl (Subtype.ext ((skipEmb_strictMono hlr).injective
            (congrArg (fun z : {x : Fin N // τ x ≠ x} ↦ z.val) heq)))
        · have hx := hτ_closed i₁.val (fun h ↦ i₁.property (h ▸ hτ'_l'))
          have hv := congrArg (fun z : {x : Fin N // τ x ≠ x} ↦ z.val) heq
          cases b₂ <;>
            simp only [φ, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte] at hv
          · rcases hx with h | h <;> rw [hv] at h
            · exact (lt_asymm hlr h).elim
            · exact (lt_irrefl r h).elim
          · rcases hx with h | h <;> rw [hv] at h
            · exact (lt_irrefl l h).elim
            · exact (lt_asymm hlr h).elim
        · have hx := hτ_closed i₂.val (fun h ↦ i₂.property (h ▸ hτ'_l'))
          have hv := congrArg (fun z : {x : Fin N // τ x ≠ x} ↦ z.val) heq
          cases b₁ <;>
            simp only [φ, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte] at hv
          · rcases hx with h | h <;> rw [hv.symm] at h
            · exact (lt_asymm hlr h).elim
            · exact (lt_irrefl r h).elim
          · rcases hx with h | h <;> rw [hv.symm] at h
            · exact (lt_irrefl l h).elim
            · exact (lt_asymm hlr h).elim
        · cases b₁ <;> cases b₂
          · rfl
          · have hv := congrArg (fun z : {x : Fin N // τ x ≠ x} ↦ z.val) heq
            dsimp [φ] at hv; exact (ne_of_gt hlr hv).elim
          · have hv := congrArg (fun z : {x : Fin N // τ x ≠ x} ↦ z.val) heq
            dsimp [φ] at hv; exact (ne_of_lt hlr hv).elim
          · rfl
      · rintro ⟨x, hx⟩
        by_cases hxl : x = l
        · subst hxl; exact ⟨Sum.inr true, rfl⟩
        · by_cases hxr : x = r
          · subst hxr; exact ⟨Sum.inr false, rfl⟩
          · have hmem : x < l ∨ r ≤ x := by
              by_contra hnot; push Not at hnot
              exact hx (hmid x (lt_of_le_of_ne hnot.1 (Ne.symm hxl)) hnot.2)
            let i := skipProj hlr x hmem
            have hi : i ≠ l' := fun h ↦ by
              have h1 : skipEmb hlr i = r := by rw [h, hl'_emb]
              exact hxr ((skipEmb_skipProj hlr x hmem).symm.trans h1)
            have hτ'i : τ' i ≠ i := fun h ↦ hx (by
              have h' := congrArg (skipEmb hlr) h; rwa [hτ'_ne i hi, skipEmb_skipProj] at h')
            exact ⟨Sum.inl ⟨i, hτ'i⟩, Subtype.ext (skipEmb_skipProj hlr x hmem)⟩
    have hcard := Fintype.card_of_bijective hbij
    rw [Fintype.card_sum, Fintype.card_bool] at hcard; omega
  have hintertwine : ∀ i : Fin N',
      skipEmb hlr ((τ' * finRotate N') i) = (τ * finRotate N) (skipEmb hlr i) := by
    intro i; rw [Perm.mul_apply, Perm.mul_apply]
    have hiLt : i.val < N - (r.val - l.val) := i.isLt
    have h1 : (finRotate N' i).val = if i.val + 1 = N - (r.val - l.val) then 0 else i.val + 1 :=
      Fin.coe_finRotate_eq_ite i
    have h2 := Fin.coe_finRotate_eq_ite (skipEmb hlr i)
    have hsi : (skipEmb hlr i).val = if i.val < l.val then i.val else i.val + (r.val - l.val) := by
      simp only [skipEmb]; split_ifs <;> rfl
    rw [hsi] at h2
    by_cases hrot_eq : finRotate N' i = l'
    · have hval : (finRotate N' i).val = l.val := congrArg Fin.val hrot_eq
      have hN_eq : finRotate N (skipEmb hlr i) = l := Fin.ext (by split_ifs at h1 h2 <;> omega)
      rw [hrot_eq, hN_eq, hτ'_l', hl'_emb]
    · rw [hτ'_ne _ hrot_eq]; congr 1
      have hne_val : (finRotate N' i).val ≠ l.val := fun h ↦ hrot_eq (Fin.ext h)
      have hsri : (skipEmb hlr (finRotate N' i)).val =
          if (finRotate N' i).val < l.val then (finRotate N' i).val
          else (finRotate N' i).val + (r.val - l.val) := by
        simp only [skipEmb]; split_ifs <;> rfl
      exact Fin.ext (by rw [hsri]; split_ifs at h1 h2 ⊢ <;> omega)
  have horbit_l : ∀ x : Fin N, (τ * finRotate N).SameCycle l x ↔ l ≤ x ∧ x < r := by
    have hstep : ∀ x : Fin N, l ≤ x → x < r →
        l ≤ (τ * finRotate N) x ∧ (τ * finRotate N) x < r := by
      intro x hlx hxr; rw [Perm.mul_apply]
      have hrot := Fin.coe_finRotate_eq_ite x
      have hx1 : x.val + 1 ≠ N := by have : x.val < r.val := hxr; omega
      simp only [hx1, ↓reduceIte] at hrot
      by_cases hlast : x.val + 1 = r.val
      · have hr_eq : finRotate N x = r := Fin.ext (by omega)
        rw [hr_eq, hτr]; exact ⟨le_rfl, hlr⟩
      · have h1 : l < finRotate N x := by rw [Fin.lt_def, hrot]; have : l.val ≤ x.val := hlx; omega
        have h2 : finRotate N x < r := by rw [Fin.lt_def, hrot]; have : x.val < r.val := hxr; omega
        rw [hmid _ h1 h2]; exact ⟨le_of_lt h1, h2⟩
    have hpow : ∀ m : ℕ, m < r.val - l.val → (((τ * finRotate N) ^ m) l).val = l.val + m := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm; have hm' := ih (by omega)
        rw [pow_succ', Perm.mul_apply, Perm.mul_apply]
        have hrot := Fin.coe_finRotate_eq_ite (((τ * finRotate N) ^ m) l)
        rw [hm'] at hrot
        have hneN : l.val + m + 1 ≠ N := by omega
        simp only [hneN, ↓reduceIte] at hrot
        have h1 : l < finRotate N (((τ * finRotate N) ^ m) l) := by rw [Fin.lt_def, hrot]; omega
        have h2 : finRotate N (((τ * finRotate N) ^ m) l) < r := by rw [Fin.lt_def, hrot]; omega
        rw [hmid _ h1 h2, hrot]; omega
    intro x; refine ⟨fun hsc ↦ ?_, fun ⟨hlx, hxr⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq; rw [← hm]
      clear hm hsc x
      induction m with
      | zero => exact ⟨le_rfl, hlr⟩
      | succ m ih => rw [pow_succ', Perm.mul_apply]; exact hstep _ ih.1 ih.2
    · refine ⟨((x.val - l.val : ℕ) : ℤ), Fin.ext ?_⟩
      have hlx' : l.val ≤ x.val := hlx; have hxr' : x.val < r.val := hxr
      rw [zpow_natCast, hpow (x.val - l.val) (by omega)]; omega
  exact ⟨τ', hτ'_inv, hτ'_nc, hτ'_l', hτ'_ne, hedge, hintertwine, horbit_l⟩

end InnermostChordPeeling

/-! ### 4. Lower-half-plane ribbon tree drawing -/

section LowerHalfPlaneRibbonTree

private structure RibbonTreeDrawing {N : ℕ} (τ : Perm (Fin N)) (pos : Fin N → ℝ) (yTop : ℝ) where
  ν : Fin N → ℂ
  ν_sameCycle : ∀ {i j : Fin N}, (τ * finRotate N).SameCycle i j → ν i = ν j
  sameCycle_of_ν_eq : ∀ {i j : Fin N}, ν i = ν j → (τ * finRotate N).SameCycle i j
  ν_im_lt : ∀ i : Fin N, (ν i).im < yTop
  treeArc : ∀ (i : Fin N), τ i ≠ i → _root_.Path (ν i) (ν (τ i))
  treeArc_inj : ∀ i (hi : τ i ≠ i), Injective (treeArc i hi)
  treeArc_im_lt : ∀ i (hi : τ i ≠ i) (t : unitInterval), (treeArc i hi t).im < yTop
  treeArc_avoid_ν : ∀ i (hi : τ i ≠ i) (w : Fin N), ν w ∉ treeArc i hi '' Ioo (0 : unitInterval) 1
  treeArc_disj : ∀ i₁ (h₁ : τ i₁ ≠ i₁) i₂ (h₂ : τ i₂ ≠ i₂), i₁ ≠ i₂ → i₁ ≠ τ i₂ →
    Disjoint (treeArc i₁ h₁ '' Ioo (0 : unitInterval) 1)
      (treeArc i₂ h₂ '' Ioo (0 : unitInterval) 1)
  stub : ∀ (j : Fin N), τ j = j → _root_.Path (ν j) (mkC (pos j) yTop)
  stub_inj : ∀ j (hj : τ j = j), Injective (stub j hj)
  stub_im_lt : ∀ j (hj : τ j = j) (t : unitInterval), (t : ℝ) < 1 → (stub j hj t).im < yTop
  stub_avoid_ν : ∀ j (hj : τ j = j) (w : Fin N), ν w ∉ stub j hj '' Ioo (0 : unitInterval) 1
  stub_disj_stub : ∀ j₁ (h₁ : τ j₁ = j₁) j₂ (h₂ : τ j₂ = j₂), j₁ ≠ j₂ →
    Disjoint (stub j₁ h₁ '' Ioo (0 : unitInterval) 1)
      (stub j₂ h₂ '' Ioo (0 : unitInterval) 1)
  stub_disj_tree : ∀ j (hj : τ j = j) i (hi : τ i ≠ i),
    Disjoint (stub j hj '' Ioo (0 : unitInterval) 1)
      (treeArc i hi '' Ioo (0 : unitInterval) 1)

private lemma ribbonTree_split_ext {N' : ℕ} {τ' : Perm (Fin N')} {pos' : Fin N' → ℝ} {yTop : ℝ}
    (D : RibbonTreeDrawing τ' pos' (yTop - 1)) {i : Fin N'} (hi : τ' i = i)
    {y : ℝ} (hy : yTop - 1 < y) {z : ℂ}
    (hz : z ∈ (D.stub i hi '' Ioo (0 : unitInterval) 1 ∪ {mkC (pos' i) (yTop - 1)}) ∪
      segPath (mkC (pos' i) (yTop - 1)) (mkC (pos' i) y) '' Ioo (0 : unitInterval) 1) :
    (z.im < yTop - 1 ∧ z ∈ D.stub i hi '' Ioo (0 : unitInterval) 1) ∨
      (yTop - 1 ≤ z.im ∧ z.im < y ∧ z.re = pos' i) := by
  rcases hz with (⟨t, ht, rfl⟩ | rfl) | ⟨t, ht, rfl⟩
  · exact Or.inl ⟨D.stub_im_lt i hi t ht.2, t, ht, rfl⟩
  · exact Or.inr ⟨by simp, by simp [hy], by simp⟩
  · exact Or.inr ⟨le_of_lt (segPath_im_gt (by simp) (by simp [hy]) ht.1),
      segPath_im_lt (by simp [hy]) (by simp) ht.2, by rw [segPath_re]; simp⟩

private lemma ribbonTree_ext_disj_old {N' : ℕ} {τ' : Perm (Fin N')} {pos' : Fin N' → ℝ} {yTop : ℝ}
    (D : RibbonTreeDrawing τ' pos' (yTop - 1)) {i₁ i₂ : Fin N'} (h₁ : τ' i₁ = i₁) (h₂ : τ' i₂ ≠ i₂)
    {y : ℝ} (hy : yTop - 1 < y) :
    Disjoint ((D.stub i₁ h₁ '' Ioo (0 : unitInterval) 1 ∪ {mkC (pos' i₁) (yTop - 1)}) ∪
      segPath (mkC (pos' i₁) (yTop - 1)) (mkC (pos' i₁) y) '' Ioo (0 : unitInterval) 1)
      (D.treeArc i₂ h₂ '' Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr fun z hz₁ ⟨t₂, ht₂, h₂eq⟩ ↦ ?_
  rcases ribbonTree_split_ext D h₁ hy hz₁ with ⟨-, hs⟩ | ⟨hge, -, -⟩
  · exact Set.disjoint_left.mp (D.stub_disj_tree i₁ h₁ i₂ h₂) hs ⟨t₂, ht₂, h₂eq⟩
  · linarith [congrArg Complex.im h₂eq, D.treeArc_im_lt i₂ h₂ t₂]

private lemma ribbonTree_ext_disj_ext {N' : ℕ} {τ' : Perm (Fin N')} {pos' : Fin N' → ℝ} {yTop : ℝ}
    (hpos'_sm : StrictMono pos') (D : RibbonTreeDrawing τ' pos' (yTop - 1))
    {i₁ i₂ : Fin N'} (h₁ : τ' i₁ = i₁) (h₂ : τ' i₂ = i₂) (hne : i₁ ≠ i₂)
    {y₁ y₂ : ℝ} (hy₁ : yTop - 1 < y₁) (hy₂ : yTop - 1 < y₂) :
    Disjoint ((D.stub i₁ h₁ '' Ioo (0 : unitInterval) 1 ∪ {mkC (pos' i₁) (yTop - 1)}) ∪
      segPath (mkC (pos' i₁) (yTop - 1)) (mkC (pos' i₁) y₁) '' Ioo (0 : unitInterval) 1)
      ((D.stub i₂ h₂ '' Ioo (0 : unitInterval) 1 ∪ {mkC (pos' i₂) (yTop - 1)}) ∪
      segPath (mkC (pos' i₂) (yTop - 1)) (mkC (pos' i₂) y₂) '' Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  rcases ribbonTree_split_ext D h₁ hy₁ hz₁ with ⟨hl₁, hs₁⟩ | ⟨hg₁, -, hr₁⟩ <;>
  rcases ribbonTree_split_ext D h₂ hy₂ hz₂ with ⟨hl₂, hs₂⟩ | ⟨hg₂, -, hr₂⟩ <;> try linarith
  · exact Set.disjoint_left.mp (D.stub_disj_stub i₁ h₁ i₂ h₂ hne) hs₁ hs₂
  · exact hpos'_sm.injective.ne hne (hr₁.symm.trans hr₂)

private noncomputable def ribbonTreeDrawing_step {N : ℕ} {τ : Perm (Fin N)}
    (hτ_inv : Involutive τ) {l : Fin N} (hlr : l < τ l)
    (hmid : ∀ x : Fin N, l < x → x < τ l → τ x = x)
    {τ' : Perm (Fin (N - ((τ l).val - l.val)))}
    (hτ'_l' : τ' ⟨l.val, by have := (τ l).isLt; have : l.val < (τ l).val := hlr; omega⟩ =
      ⟨l.val, by have := (τ l).isLt; have : l.val < (τ l).val := hlr; omega⟩)
    (hτ'_ne : ∀ i : Fin (N - ((τ l).val - l.val)),
      i ≠ ⟨l.val, by have := (τ l).isLt; have : l.val < (τ l).val := hlr; omega⟩ →
        skipEmb hlr (τ' i) = τ (skipEmb hlr i))
    (hintertwine : ∀ i : Fin (N - ((τ l).val - l.val)),
      skipEmb hlr ((τ' * finRotate (N - ((τ l).val - l.val))) i) =
        (τ * finRotate N) (skipEmb hlr i))
    (horbit_l : ∀ x : Fin N, (τ * finRotate N).SameCycle l x ↔ l ≤ x ∧ x < τ l)
    {pos : Fin N → ℝ} (hpos : StrictMono pos) {yTop : ℝ}
    {pos' : Fin (N - ((τ l).val - l.val)) → ℝ} (hpos'_sm : StrictMono pos')
    (hpos'_l' : pos' ⟨l.val, by have := (τ l).isLt; have : l.val < (τ l).val := hlr; omega⟩ =
      (pos l + pos (τ l)) / 2)
    (hpos'_ne : ∀ i : Fin (N - ((τ l).val - l.val)),
      i ≠ ⟨l.val, by have := (τ l).isLt; have : l.val < (τ l).val := hlr; omega⟩ →
        pos' i = pos (skipEmb hlr i))
    (D : RibbonTreeDrawing τ' pos' (yTop - 1)) :
    RibbonTreeDrawing τ pos yTop := by
  classical
  let N' := N - ((τ l).val - l.val)
  let l' : Fin N' := ⟨l.val, by have := (τ l).isLt; have : l.val < (τ l).val := hlr; omega⟩
  have hl'_emb : skipEmb hlr l' = τ l := skipEmb_l' hlr
  have hτr : τ (τ l) = l := hτ_inv l
  have hpos_lr : pos l < pos (τ l) := hpos hlr
  let xMid : ℝ := (pos l + pos (τ l)) / 2
  have hxMid_mem : xMid ∈ Ioo (pos l) (pos (τ l)) := by
    dsimp only [xMid]; exact ⟨by linarith, by linarith⟩
  let vNew : ℂ := mkC xMid (yTop - 1 / 2)
  let ν (x : Fin N) : ℂ := if hx : x < l ∨ τ l ≤ x then D.ν (skipProj hlr x hx) else vNew
  have hν_emb (i : Fin N') : ν (skipEmb hlr i) = D.ν i := by
    have hx : skipEmb hlr i < l ∨ τ l ≤ skipEmb hlr i :=
      (skipEmb_mem_range_iff hlr _).mp ⟨i, rfl⟩
    dsimp only [ν]; simp only [hx, ↓reduceDIte, skipProj_skipEmb]
  have hν_ico {x : Fin N} (hx : l ≤ x ∧ x < τ l) : ν x = vNew := by
    have hnot : ¬ (x < l ∨ τ l ≤ x) := fun h ↦
      h.elim (not_lt_of_ge hx.1) (fun h' ↦ not_lt_of_ge h' hx.2)
    dsimp only [ν]; simp only [hnot, ↓reduceDIte]
  have hν_r : ν (τ l) = D.ν l' := (congrArg ν hl'_emb.symm).trans (hν_emb l')
  have hν_l : ν l = vNew := hν_ico ⟨le_rfl, hlr⟩
  have hpow_emb : ∀ (m : ℕ) (i : Fin N'),
      skipEmb hlr (((τ' * finRotate N') ^ m) i) = ((τ * finRotate N) ^ m) (skipEmb hlr i) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ihm =>
      intro i
      rw [pow_succ', pow_succ']
      change skipEmb hlr ((τ' * finRotate N') (((τ' * finRotate N') ^ m) i)) =
        (τ * finRotate N) (((τ * finRotate N) ^ m) (skipEmb hlr i))
      rw [hintertwine, ihm]
  have hsc_emb (i j : Fin N') :
      (τ * finRotate N).SameCycle (skipEmb hlr i) (skipEmb hlr j) ↔
        (τ' * finRotate N').SameCycle i j := by
    refine ⟨fun hsc ↦ ?_, fun hsc ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
      exact ⟨m, (skipEmb_strictMono hlr).injective (by rw [zpow_natCast, hpow_emb, hm])⟩
    · obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
      exact ⟨m, by rw [zpow_natCast, ← hpow_emb, hm]⟩
  let pMid : ℂ := mkC xMid (yTop - 1)
  let stubL' : _root_.Path (ν (τ l)) pMid :=
    (D.stub l' hτ'_l').cast hν_r (by dsimp only [pMid, xMid]; rw [hpos'_l'])
  let vertNew : _root_.Path pMid (ν l) := (segPath pMid vNew).cast rfl hν_l
  let edgeRL : _root_.Path (ν (τ l)) (ν l) := stubL'.trans vertNew
  have hedgeRL_inj : Injective edgeRL :=
    path_trans_injective (D.stub_inj l' hτ'_l')
      (segPath_injective fun h ↦ by
        have := congrArg Complex.im h; simp only [pMid, vNew, mkC_im] at this; linarith)
      (path_range_inter_of_im_sep (y₀ := yTop - 1) (by simp [pMid])
        (fun t ht ↦ D.stub_im_lt l' hτ'_l' t ht)
        (fun t ht ↦ segPath_im_gt (by simp [pMid]) (by simp only [vNew, mkC_im]; linarith) ht))
  have hedgeRL_ioo : edgeRL '' Ioo (0 : unitInterval) 1 =
      (D.stub l' hτ'_l' '' Ioo (0 : unitInterval) 1 ∪ {mkC (pos' l') (yTop - 1)}) ∪
        segPath (mkC (pos' l') (yTop - 1)) (mkC (pos' l') (yTop - 1 / 2)) ''
          Ioo (0 : unitInterval) 1 := by
    have h := path_trans_image_Ioo stubL' vertNew
    have h1 : stubL' '' Ioo (0 : unitInterval) 1 =
        D.stub l' hτ'_l' '' Ioo (0 : unitInterval) 1 := rfl
    have h2 : vertNew '' Ioo (0 : unitInterval) 1 =
        segPath pMid vNew '' Ioo (0 : unitInterval) 1 := rfl
    have hx : pos' l' = xMid := hpos'_l'
    rw [h1, h2] at h; refine h.trans ?_
    congr 1
    · simp [pMid, hx]
    · ext z; simp only [mem_image, pMid, vNew, segPath, _root_.Path.coe_mk_mk, hx]
  have hmoved_info {x : Fin N} (hx : τ x ≠ x) (hxl : x ≠ l) (hxr : x ≠ τ l) :
      (x < l ∨ τ l ≤ x) ∧ ∀ hm : x < l ∨ τ l ≤ x, skipProj hlr x hm ≠ l' ∧
        τ' (skipProj hlr x hm) ≠ skipProj hlr x hm := by
    have hmem : x < l ∨ τ l ≤ x := by
      by_contra hn; push Not at hn
      exact hx (hmid x (lt_of_le_of_ne hn.1 (Ne.symm hxl)) hn.2)
    refine ⟨hmem, fun hm ↦ ?_⟩
    have hne : skipProj hlr x hm ≠ l' := fun h ↦
      hxr ((skipEmb_skipProj hlr x hm).symm.trans (h ▸ hl'_emb))
    exact ⟨hne, fun hf ↦ hx (by
      have h' := congrArg (skipEmb hlr) hf; rwa [hτ'_ne _ hne, skipEmb_skipProj] at h')⟩
  have hfixed_info {j : Fin N} (hj : τ j = j) (hm : j < l ∨ τ l ≤ j) :
      skipProj hlr j hm ≠ l' ∧ τ' (skipProj hlr j hm) = skipProj hlr j hm := by
    have hne : skipProj hlr j hm ≠ l' := fun h ↦ by
      have hjr : j = τ l := (skipEmb_skipProj hlr j hm).symm.trans (h ▸ hl'_emb)
      have h1 : τ (τ l) = τ l := by rw [← hjr]; exact hj
      rw [hτr] at h1; exact ne_of_lt hlr h1
    exact ⟨hne, (skipEmb_strictMono hlr).injective (by rw [hτ'_ne _ hne, skipEmb_skipProj, hj])⟩
  let treeArc (x : Fin N) (hx : τ x ≠ x) : _root_.Path (ν x) (ν (τ x)) :=
    if hxl : x = l then edgeRL.symm.cast (by subst hxl; rfl) (by subst hxl; rfl)
    else if hxr : x = τ l then edgeRL.cast (by subst hxr; rfl) (by subst hxr; rw [hτr])
    else
      let h := hmoved_info hx hxl hxr; let i := skipProj hlr x h.1
      (D.treeArc i (h.2 h.1).2).cast (by rw [← hν_emb i, skipEmb_skipProj])
        (by rw [← hν_emb (τ' i), hτ'_ne i (h.2 h.1).1, skipEmb_skipProj])
  let extStub (j : Fin N) (hj : τ j = j) (hm : j < l ∨ τ l ≤ j) :
      _root_.Path (ν j) (mkC (pos j) (yTop - 1)) :=
    let i := skipProj hlr j hm; let hi := hfixed_info hj hm
    (D.stub i hi.2).cast (by rw [← hν_emb i, skipEmb_skipProj])
      (by rw [hpos'_ne i hi.1, skipEmb_skipProj])
  let stub (j : Fin N) (hj : τ j = j) : _root_.Path (ν j) (mkC (pos j) yTop) :=
    if hm : j < l ∨ τ l ≤ j then
      (extStub j hj hm).trans (segPath (mkC (pos j) (yTop - 1)) (mkC (pos j) yTop))
    else (segPath vNew (mkC (pos j) yTop)).cast (hν_ico (by push Not at hm; exact hm)) rfl
  have htree_ioo (x : Fin N) (hx : τ x ≠ x) :
      (x = l ∧ treeArc x hx '' Ioo (0 : unitInterval) 1 = edgeRL '' Ioo (0 : unitInterval) 1) ∨
      (x = τ l ∧ treeArc x hx '' Ioo (0 : unitInterval) 1 = edgeRL '' Ioo (0 : unitInterval) 1) ∨
      (∃ (i : Fin N') (hi : i ≠ l') (hτ'i : τ' i ≠ i), x = skipEmb hlr i ∧
        treeArc x hx '' Ioo (0 : unitInterval) 1 =
          D.treeArc i hτ'i '' Ioo (0 : unitInterval) 1) := by
    by_cases hxl : x = l
    · exact Or.inl ⟨hxl, by simp only [treeArc, hxl, ↓reduceDIte]; exact path_symm_image_Ioo edgeRL⟩
    · by_cases hxr : x = τ l
      · exact Or.inr (Or.inl ⟨hxr, by dsimp only [treeArc]; split_ifs; rfl⟩)
      · let h := hmoved_info hx hxl hxr
        exact Or.inr (Or.inr ⟨skipProj hlr x h.1, (h.2 h.1).1, (h.2 h.1).2,
          (skipEmb_skipProj hlr x h.1).symm, by simp only [treeArc, hxl, hxr, ↓reduceDIte]; rfl⟩)
  have hstub_ioo (j : Fin N) (hj : τ j = j) :
      (l < j ∧ j < τ l ∧
        stub j hj '' Ioo (0 : unitInterval) 1 =
          segPath vNew (mkC (pos j) yTop) '' Ioo (0 : unitInterval) 1) ∨
      (∃ (i : Fin N') (hi : i ≠ l') (hτ'i : τ' i = i), j = skipEmb hlr i ∧
        stub j hj '' Ioo (0 : unitInterval) 1 =
          (D.stub i hτ'i '' Ioo (0 : unitInterval) 1 ∪ {mkC (pos' i) (yTop - 1)}) ∪
            segPath (mkC (pos' i) (yTop - 1)) (mkC (pos' i) yTop) '' Ioo (0 : unitInterval) 1) := by
    by_cases hm : j < l ∨ τ l ≤ j
    · let i := skipProj hlr j hm; let hi := hfixed_info hj hm
      have hp : pos j = pos' i := (by rw [hpos'_ne i hi.1, skipEmb_skipProj] : pos' i = pos j).symm
      refine Or.inr ⟨i, hi.1, hi.2, (skipEmb_skipProj hlr j hm).symm, ?_⟩
      dsimp only [stub]; simp only [hm, ↓reduceDIte]
      have h := path_trans_image_Ioo (extStub j hj hm)
        (segPath (mkC (pos j) (yTop - 1)) (mkC (pos j) yTop))
      have h1 : extStub j hj hm '' Ioo (0 : unitInterval) 1 =
          D.stub i hi.2 '' Ioo (0 : unitInterval) 1 := rfl
      rw [h1] at h; exact h.trans (by rw [hp])
    · left; push Not at hm
      have hlj : l < j := lt_of_le_of_ne hm.1 fun h ↦ ne_of_lt hlr (by rw [h, hj])
      have hnot : ¬ (j < l ∨ τ l ≤ j) := fun h ↦
        h.elim (not_lt_of_ge hm.1) (fun h' ↦ not_lt_of_ge h' hm.2)
      exact ⟨hlj, hm.2, by dsimp only [stub]; simp only [hnot, ↓reduceDIte]; rfl⟩
  have hpos_out {i : Fin N'} (hi : i ≠ l') : pos (skipEmb hlr i) ∉ Ioo (pos l) (pos (τ l)) := by
    rintro ⟨h1, h2⟩
    rcases (skipEmb_mem_range_iff hlr (skipEmb hlr i)).mp ⟨i, rfl⟩ with hlt | hle
    · exact not_lt_of_gt h1 (hpos hlt)
    · exact not_lt_of_gt h2 (hpos (lt_of_le_of_ne hle fun h ↦
        hi ((skipEmb_strictMono hlr).injective (h.symm.trans hl'_emb.symm))))
  have hnew_disj_ext : ∀ {j : Fin N} (_ : l < j) (_ : j < τ l) {i : Fin N'} (hτ'i : τ' i = i)
      {y : ℝ} (hy : yTop - 1 < y) (hcase : i ≠ l' ∨ y ≤ yTop - 1 / 2),
      Disjoint (segPath vNew (mkC (pos j) yTop) '' Ioo (0 : unitInterval) 1)
        ((D.stub i hτ'i '' Ioo (0 : unitInterval) 1 ∪ {mkC (pos' i) (yTop - 1)}) ∪
          segPath (mkC (pos' i) (yTop - 1)) (mkC (pos' i) y) '' Ioo (0 : unitInterval) 1) := by
    intro j hlj hjr i hτ'i y hy hcase
    refine Set.disjoint_left.mpr fun z ⟨t₁, ht₁, hz₁⟩ hz₂ ↦ ?_
    have him := segPath_im_gt (p := vNew) (q := mkC (pos j) yTop) (y := yTop - 1 / 2)
      (by simp [vNew]) (by simp only [mkC_im]; linarith) ht₁.1
    have hre := segPath_re_mem_Ioo (p := vNew) (q := mkC (pos j) yTop)
      (by simp only [vNew, mkC_re]; exact hxMid_mem)
      (by simp only [mkC_re]; exact ⟨hpos hlj, hpos hjr⟩) t₁
    rcases ribbonTree_split_ext D hτ'i hy hz₂ with ⟨hl, -⟩ | ⟨-, hlt, hreq⟩
    · linarith [congrArg Complex.im hz₁]
    · rcases hcase with hi | hyle
      · rw [← hz₁, hpos'_ne i hi] at hreq; exact hpos_out hi (hreq ▸ hre)
      · linarith [congrArg Complex.im hz₁]
  have hν_disj_ext : ∀ {i : Fin N'} (hτ'i : τ' i = i) {y : ℝ} (hy : yTop - 1 < y)
      (hcase : i ≠ l' ∨ y ≤ yTop - 1 / 2) (w : Fin N),
      ν w ∉ (D.stub i hτ'i '' Ioo (0 : unitInterval) 1 ∪ {mkC (pos' i) (yTop - 1)}) ∪
        segPath (mkC (pos' i) (yTop - 1)) (mkC (pos' i) y) '' Ioo (0 : unitInterval) 1 := by
    intro i hτ'i y hy hcase w hw
    by_cases hm : w < l ∨ τ l ≤ w
    · simp only [ν, hm, ↓reduceDIte] at hw
      rcases ribbonTree_split_ext D hτ'i hy hw with ⟨-, hs⟩ | ⟨hge, -, -⟩
      · exact D.stub_avoid_ν i hτ'i (skipProj hlr w hm) hs
      · linarith [D.ν_im_lt (skipProj hlr w hm)]
    · rw [hν_ico (by push Not at hm; exact hm)] at hw
      rcases ribbonTree_split_ext D hτ'i hy hw with ⟨hl, -⟩ | ⟨-, hlt, hreq⟩
      · simp [vNew] at hl; linarith
      · rcases hcase with hi | hyle
        · simp only [vNew, mkC_re, hpos'_ne i hi] at hreq
          exact hpos_out hi (hreq ▸ hxMid_mem)
        · simp [vNew] at hlt; linarith
  have hRL_im_lt : ∀ s : unitInterval, (edgeRL s).im < yTop := fun s ↦ by
    by_cases hs : (s : ℝ) < 1
    · have h1 : (edgeRL s).im = (stubL'.trans (segPath pMid vNew) s).im := by
        dsimp only [edgeRL]; rw [_root_.Path.trans_apply, _root_.Path.trans_apply]
        split_ifs <;> rfl
      rw [h1]
      linarith [path_trans_segPath_im_lt stubL' (c := vNew) (y₀ := yTop - 1) (y := yTop - 1 / 2)
        (by simp [pMid]) (by simp [vNew]) (fun u hu ↦ D.stub_im_lt l' hτ'_l' u hu) (by linarith) hs]
    · have hs1 : s = 1 := Subtype.ext (le_antisymm s.property.2 (not_lt.mp hs))
      rw [hs1, edgeRL.target, hν_l]; simp [vNew]
  exact {
    ν := ν
    ν_sameCycle := fun {x y} hsc ↦ by
      by_cases hx : x < l ∨ τ l ≤ x
      · have hy : y < l ∨ τ l ≤ y := by
          by_contra hny; push Not at hny
          have hx_ico := (horbit_l x).mp (((horbit_l y).mpr hny).trans hsc.symm)
          exact hx.elim (not_lt_of_ge hx_ico.1) (fun h ↦ not_lt_of_ge h hx_ico.2)
        simp only [ν, hx, hy, ↓reduceDIte]
        exact D.ν_sameCycle (by rw [← hsc_emb, skipEmb_skipProj, skipEmb_skipProj]; exact hsc)
      · have hx_ico : l ≤ x ∧ x < τ l := by push Not at hx; exact hx
        rw [hν_ico hx_ico, hν_ico ((horbit_l y).mp (((horbit_l x).mpr hx_ico).trans hsc))]
    sameCycle_of_ν_eq := fun {x y} heq ↦ by
      by_cases hx : x < l ∨ τ l ≤ x <;> by_cases hy : y < l ∨ τ l ≤ y
      · simp only [ν, hx, hy, ↓reduceDIte] at heq
        have hsc := (hsc_emb _ _).mpr (D.sameCycle_of_ν_eq heq)
        rwa [skipEmb_skipProj, skipEmb_skipProj] at hsc
      · simp only [ν, hx, hy, ↓reduceDIte] at heq
        have him := congrArg Complex.im heq; simp only [vNew, mkC_im] at him
        linarith [D.ν_im_lt (skipProj hlr x hx)]
      · simp only [ν, hx, hy, ↓reduceDIte] at heq
        have him := congrArg Complex.im heq; simp only [vNew, mkC_im] at him
        linarith [D.ν_im_lt (skipProj hlr y hy)]
      · push Not at hx hy; exact ((horbit_l x).mpr hx).symm.trans ((horbit_l y).mpr hy)
    ν_im_lt := fun x ↦ by
      by_cases hx : x < l ∨ τ l ≤ x
      · simp only [ν, hx, ↓reduceDIte]; linarith [D.ν_im_lt (skipProj hlr x hx)]
      · simp only [ν, hx, ↓reduceDIte, vNew, mkC_im]; linarith
    treeArc := treeArc
    treeArc_inj := fun x hx ↦ by
      dsimp only [treeArc]; split_ifs with hxl hxr
      · exact _root_.Path.injective_symm_iff.mpr hedgeRL_inj
      · exact hedgeRL_inj
      · exact D.treeArc_inj _ _
    treeArc_im_lt := fun x hx t ↦ by
      dsimp only [treeArc]; split_ifs with hxl hxr
      · exact hRL_im_lt (unitInterval.symm t)
      · exact hRL_im_lt t
      · let h := hmoved_info hx hxl hxr
        exact lt_trans (D.treeArc_im_lt (skipProj hlr x h.1) (h.2 h.1).2 t) (by linarith)
    treeArc_avoid_ν := fun x hx w hw ↦ by
      rcases htree_ioo x hx with ⟨-, ho⟩ | ⟨-, ho⟩ | ⟨i, -, hτ'i, -, ho⟩
      · exact hν_disj_ext hτ'_l' (by linarith) (Or.inr le_rfl) w (by rwa [← hedgeRL_ioo, ← ho])
      · exact hν_disj_ext hτ'_l' (by linarith) (Or.inr le_rfl) w (by rwa [← hedgeRL_ioo, ← ho])
      · rw [ho] at hw
        by_cases hm : w < l ∨ τ l ≤ w
        · simp only [ν, hm, ↓reduceDIte] at hw; exact D.treeArc_avoid_ν i hτ'i _ hw
        · rw [hν_ico (by push Not at hm; exact hm)] at hw
          obtain ⟨t, -, htv⟩ := hw; have him := congrArg Complex.im htv
          simp only [vNew, mkC_im] at him; linarith [D.treeArc_im_lt i hτ'i t]
    treeArc_disj := fun x₁ h₁ x₂ h₂ hne₁ hne₂ ↦ by
      rcases htree_ioo x₁ h₁ with ⟨rfl, ho₁⟩ | ⟨rfl, ho₁⟩ | ⟨i₁, hi₁, hτ'₁, rfl, ho₁⟩ <;>
      rcases htree_ioo x₂ h₂ with ⟨rfl, ho₂⟩ | ⟨rfl, ho₂⟩ | ⟨i₂, hi₂, hτ'₂, rfl, ho₂⟩ <;>
      try exact (hne₁ rfl).elim
      · exact (hne₂ hτr.symm).elim
      · rw [ho₁, ho₂, hedgeRL_ioo]; exact ribbonTree_ext_disj_old D hτ'_l' hτ'₂ (by linarith)
      · exact (hne₂ rfl).elim
      · rw [ho₁, ho₂, hedgeRL_ioo]; exact ribbonTree_ext_disj_old D hτ'_l' hτ'₂ (by linarith)
      · rw [ho₁, ho₂, hedgeRL_ioo]; exact (ribbonTree_ext_disj_old D hτ'_l' hτ'₁ (by linarith)).symm
      · rw [ho₁, ho₂, hedgeRL_ioo]; exact (ribbonTree_ext_disj_old D hτ'_l' hτ'₁ (by linarith)).symm
      · rw [ho₁, ho₂]; exact D.treeArc_disj i₁ hτ'₁ i₂ hτ'₂
          (fun h ↦ hne₁ (congrArg (skipEmb hlr) h)) (fun h ↦ hne₂ (by rw [h, hτ'_ne i₂ hi₂]))
    stub := stub
    stub_inj := fun j hj ↦ by
      dsimp only [stub]; split_ifs with hm
      · exact path_trans_injective (D.stub_inj _ _)
          (segPath_injective fun h ↦ by have := congrArg Complex.im h; simp at this)
          (path_range_inter_of_im_sep (γ₁ := extStub j hj hm) (y₀ := yTop - 1) (by simp)
            (fun t ht ↦ D.stub_im_lt _ _ t ht) (fun t ht ↦ segPath_im_gt (by simp) (by simp) ht))
      · exact segPath_injective fun h ↦ by
          have := congrArg Complex.im h; simp only [vNew, mkC_im] at this; linarith
    stub_im_lt := fun j hj t ht ↦ by
      dsimp only [stub]; split_ifs with hm
      · exact path_trans_segPath_im_lt (extStub j hj hm) (c := mkC (pos j) yTop)
          (y₀ := yTop - 1) (y := yTop) (by simp) (by simp) (fun u hu ↦ D.stub_im_lt _ _ u hu)
          (by linarith) ht
      · exact segPath_im_lt (by simp only [vNew, mkC_im]; linarith) (by simp) ht
    stub_avoid_ν := fun j hj w hw ↦ by
      rcases hstub_ioo j hj with ⟨-, -, ho⟩ | ⟨i, hi, hτ'i, -, ho⟩
      · rw [ho] at hw; obtain ⟨t, ht, htv⟩ := hw
        have hgt := segPath_im_gt (p := vNew) (q := mkC (pos j) yTop) (y := yTop - 1 / 2)
          (by simp [vNew]) (by simp only [mkC_im]; linarith) ht.1
        have hle : (ν w).im ≤ yTop - 1 / 2 := by
          by_cases hm : w < l ∨ τ l ≤ w
          · simp only [ν, hm, ↓reduceDIte]; linarith [D.ν_im_lt (skipProj hlr w hm)]
          · simp only [ν, hm, ↓reduceDIte, vNew, mkC_im]; exact le_rfl
        linarith [congrArg Complex.im htv]
      · exact hν_disj_ext hτ'i (by linarith) (Or.inl hi) w (ho ▸ hw)
    stub_disj_stub := fun j₁ h₁ j₂ h₂ hne ↦ by
      rcases hstub_ioo j₁ h₁ with ⟨hl₁, hr₁, ho₁⟩ | ⟨i₁, hi₁, hτ'₁, rfl, ho₁⟩ <;>
      rcases hstub_ioo j₂ h₂ with ⟨hl₂, hr₂, ho₂⟩ | ⟨i₂, hi₂, hτ'₂, rfl, ho₂⟩
      · rw [ho₁, ho₂]
        exact segPath_disj_fan (y := yTop) (by simp only [vNew, mkC_im]; linarith) (by simp)
          (by simp) (by simpa using hpos.injective.ne hne)
      · rw [ho₁, ho₂]; exact hnew_disj_ext hl₁ hr₁ hτ'₂ (by linarith) (Or.inl hi₂)
      · rw [ho₁, ho₂]; exact (hnew_disj_ext hl₂ hr₂ hτ'₁ (by linarith) (Or.inl hi₁)).symm
      · rw [ho₁, ho₂]
        exact ribbonTree_ext_disj_ext hpos'_sm D hτ'₁ hτ'₂
          (fun h ↦ hne (congrArg (skipEmb hlr) h)) (by linarith) (by linarith)
    stub_disj_tree := fun j hj x hx ↦ by
      rcases hstub_ioo j hj with ⟨hl₁, hr₁, ho₁⟩ | ⟨i₁, hi₁, hτ'₁, rfl, ho₁⟩ <;>
      rcases htree_ioo x hx with ⟨rfl, ho₂⟩ | ⟨rfl, ho₂⟩ | ⟨i₂, -, hτ'₂, rfl, ho₂⟩
      · rw [ho₁, ho₂, hedgeRL_ioo]
        exact hnew_disj_ext hl₁ hr₁ hτ'_l' (by linarith) (Or.inr le_rfl)
      · rw [ho₁, ho₂, hedgeRL_ioo]
        exact hnew_disj_ext hl₁ hr₁ hτ'_l' (by linarith) (Or.inr le_rfl)
      · rw [ho₁, ho₂]; refine Set.disjoint_left.mpr fun _ ⟨t₁, ht₁, hz₁⟩ ⟨t₂, _, hz₂⟩ ↦ ?_
        linarith [segPath_im_gt (p := vNew) (q := mkC (pos j) yTop) (y := yTop - 1 / 2)
          (by simp [vNew]) (by simp only [mkC_im]; linarith) ht₁.1,
          congrArg Complex.im (hz₁.trans hz₂.symm), D.treeArc_im_lt i₂ hτ'₂ t₂]
      · rw [ho₁, ho₂, hedgeRL_ioo]
        exact ribbonTree_ext_disj_ext hpos'_sm D hτ'₁ hτ'_l' hi₁ (by linarith) (by linarith)
      · rw [ho₁, ho₂, hedgeRL_ioo]
        exact ribbonTree_ext_disj_ext hpos'_sm D hτ'₁ hτ'_l' hi₁ (by linarith) (by linarith)
      · rw [ho₁, ho₂]; exact ribbonTree_ext_disj_old D hτ'₁ hτ'₂ (by linarith)
  }

private lemma exists_ribbonTreeDrawing :
    ∀ (k : ℕ) {N : ℕ} [NeZero N] (τ : Perm (Fin N)),
      Involutive τ → τ.IsNoncrossingMatching → involutionEdgeCount τ = k →
      ∀ (pos : Fin N → ℝ), StrictMono pos → ∀ (yTop : ℝ),
        Nonempty (RibbonTreeDrawing τ pos yTop) := by
  intro k; induction k with
  | zero =>
    intro N _ τ _ _ hk pos hpos yTop
    have hτ1 : τ = 1 := (involutionEdgeCount_eq_zero_iff τ).mp hk
    let v₀ : ℂ := mkC 0 (yTop - 1)
    have hv₀_im : v₀.im < yTop := by simp [v₀]
    have hsc_all : ∀ i j : Fin N, (τ * finRotate N).SameCycle i j := fun i j ↦ by
      rw [hτ1, one_mul]
      rcases le_total i j with hij | hji
      · simpa using sameCycle_finRotate_mul_of_forall_apply_eq_self (σ := 1) hij (fun _ _ _ ↦ rfl)
      · have h := sameCycle_finRotate_mul_of_forall_apply_eq_self (σ := 1) hji (fun _ _ _ ↦ rfl)
        rw [mul_one] at h; exact h.symm
    refine ⟨{
      ν := fun _ ↦ v₀, ν_sameCycle := fun _ ↦ rfl, sameCycle_of_ν_eq := fun _ ↦ hsc_all _ _
      ν_im_lt := fun _ ↦ hv₀_im, treeArc := fun _ hi ↦ (hi (by simp [hτ1])).elim
      treeArc_inj := fun _ hi ↦ (hi (by simp [hτ1])).elim
      treeArc_im_lt := fun _ hi ↦ (hi (by simp [hτ1])).elim
      treeArc_avoid_ν := fun _ hi ↦ (hi (by simp [hτ1])).elim
      treeArc_disj := fun _ h₁ ↦ (h₁ (by simp [hτ1])).elim
      stub := fun j _ ↦ segPath v₀ (mkC (pos j) yTop)
      stub_inj := fun j _ ↦ segPath_injective fun h ↦ by
        have := congrArg Complex.im h; simp [v₀] at this
      stub_im_lt := fun j _ t ht ↦ segPath_im_lt hv₀_im (by simp) ht
      stub_avoid_ν := fun j _ _ ⟨t, ht, htv⟩ ↦ by
        have him := congrArg Complex.im htv; simp [v₀] at him
        linarith [segPath_im_gt (p := v₀) (q := mkC (pos j) yTop) (y := yTop - 1)
          (by simp [v₀]) (by simp) ht.1]
      stub_disj_stub := fun j₁ _ j₂ _ hne ↦
        segPath_disj_fan hv₀_im (by simp) (by simp) (by simpa using hpos.injective.ne hne)
      stub_disj_tree := fun _ _ _ hi ↦ (hi (by simp [hτ1])).elim }⟩
  | succ k ih =>
    intro N _ τ hτ_inv hτ_nc hk pos hpos yTop; classical
    have hτ_ne1 : τ ≠ 1 := fun h1 ↦ by
      rw [h1, involutionEdgeCount_one] at hk; exact Nat.zero_ne_add_one k hk
    obtain ⟨l, hlr, hmid⟩ := hτ_nc.exists_forall_apply_eq_self hτ_inv hτ_ne1
    have hlr' : l.val < (τ l).val := hlr; have hrN := (τ l).isLt
    let N' : ℕ := N - ((τ l).val - l.val); have : NeZero N' := ⟨by omega⟩
    let l' : Fin N' := ⟨l.val, by omega⟩
    have hl'_emb : skipEmb hlr l' = τ l := skipEmb_l' hlr
    obtain ⟨τ', hτ'_inv, hτ'_nc, hτ'_l', hτ'_ne, hedge, hintertwine, horbit_l⟩ :=
      peel_step_combinatorics hτ_inv hτ_nc hlr hmid
    let pos' (i : Fin N') : ℝ := if i = l' then (pos l + pos (τ l)) / 2 else pos (skipEmb hlr i)
    have hpos_lr : pos l < pos (τ l) := hpos hlr
    have hpos'_sm : StrictMono pos' := by
      intro i j hij; have hsm := skipEmb_strictMono hlr
      by_cases hi : i = l'
      · subst hi; simp only [pos', ↓reduceIte, ne_of_gt hij]
        have hr_lt : τ l < skipEmb hlr j := by
          calc τ l = skipEmb hlr l' := hl'_emb.symm
            _ < skipEmb hlr j := hsm hij
        linarith [hpos hr_lt]
      · by_cases hj : j = l'
        · subst hj; simp only [pos', hi, ↓reduceIte]
          have hij' : i.val < l.val := hij
          have hi_lt : skipEmb hlr i < l := by simp [Fin.lt_def, skipEmb, hij']
          linarith [hpos hi_lt]
        · simp only [pos', hi, hj, ↓reduceIte]; exact hpos (hsm hij)
    obtain ⟨D⟩ := ih τ' hτ'_inv hτ'_nc (by omega) pos' hpos'_sm (yTop - 1)
    exact ⟨ribbonTreeDrawing_step hτ_inv hlr hmid hτ'_l' hτ'_ne hintertwine horbit_l hpos hpos'_sm
      (by dsimp only [pos', l']; simp) (fun i hi ↦ by dsimp only [pos', l']; simp [hi]) D⟩

end LowerHalfPlaneRibbonTree

/-! ### 5. Half-plane planar drawing from a genus-zero rotation system -/

section DartEulerPlanarity

private lemma isPretransitive_closure_of_connected {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) {ρ α : Perm H.Dart}
    (hα : ∀ d : H.Dart, α d = d.symm)
    (hrot : ∀ d₁ d₂ : H.Dart, ρ.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst) :
    MulAction.IsPretransitive (Subgroup.closure {ρ, α}) H.Dart := by
  let G := Subgroup.closure ({ρ, α} : Set (Perm H.Dart))
  have hρG : ρ ∈ G := Subgroup.subset_closure (Set.mem_insert ρ {α})
  have hαG : α ∈ G := Subgroup.subset_closure (Set.mem_insert_of_mem ρ rfl)
  have hsame : ∀ {d₁ d₂ : H.Dart}, d₁.fst = d₂.fst → ∃ g : G, g • d₁ = d₂ := fun hfst ↦ by
    obtain ⟨k, hk⟩ := (hrot _ _).mpr hfst; exact ⟨⟨ρ ^ k, zpow_mem hρG k⟩, hk⟩
  have hwalk : ∀ {u v : V} (w : H.Walk u v) (d₁ d₂ : H.Dart),
      d₁.fst = u → d₂.fst = v → ∃ g : G, g • d₁ = d₂ := by
    intro u v w; induction w with
    | nil => intro d₁ d₂ h1 h2; exact hsame (h1.trans h2.symm)
    | @cons u x v hadj q ih =>
      intro d₁ d₂ h1 h2; let dux : H.Dart := ⟨(u, x), hadj⟩
      obtain ⟨g₁, hg₁⟩ := hsame (d₁ := d₁) (d₂ := dux) h1
      obtain ⟨g₂, hg₂⟩ := ih dux.symm d₂ rfl h2
      refine ⟨g₂ * ⟨α, hαG⟩ * g₁, ?_⟩
      change g₂.val (α (g₁.val d₁)) = d₂
      have h1' : g₁.val d₁ = dux := hg₁
      rw [h1', hα dux]; exact hg₂
  exact ⟨fun d₁ d₂ ↦ let ⟨w⟩ := hconn.preconnected d₁.fst d₂.fst; hwalk w d₁ d₂ rfl rfl⟩

private lemma permCongr_zpow_apply {X Y : Type*} (e : X ≃ Y) (g : Perm X) (k : ℤ) (x : X) :
    ((e.permCongr g ^ k) (e x)) = e ((g ^ k) x) := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply,
      Equiv.permCongr_apply, e.symm_apply_apply, ih]
  | pred n ih =>
    have hinv : (e.permCongr g)⁻¹ = e.permCongr g⁻¹ := by
      ext y; apply (e.permCongr g).injective; simp [Equiv.permCongr_apply]
    rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, hinv,
      Equiv.permCongr_apply, e.symm_apply_apply, ih]

/-- **Half-plane planar drawing of genus-zero rotation systems**: any connected finite simple graph
`H` with at least one dart admitting a rotation system `(ρ, α)` of dart Euler characteristic
`TauCeti.dartEulerChar ρ α = 2` is topologically planar. -/
theorem isTopologicallyPlanar_of_dartEulerChar_eq_two {V : Type*} {H : SimpleGraph V}
    [Fintype H.Dart] (hconn : H.Connected) (hE : Nonempty H.Dart)
    (ρ α : Equiv.Perm H.Dart)
    (hα : ∀ d : H.Dart, α d = d.symm)
    (hrot : ∀ d₁ d₂ : H.Dart, ρ.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst)
    (heuler : TauCeti.dartEulerChar ρ α = 2) :
    H.IsTopologicallyPlanar := by
  have hα_inv : Involutive α := fun d ↦ by rw [hα, hα]; exact d.symm_symm
  have hα_ne : ∀ d : H.Dart, α d ≠ d := fun d h ↦ d.adj.ne.symm (by
    have := congrArg (fun x : H.Dart ↦ x.fst) h; rwa [hα] at this)
  obtain ⟨c⟩ := nonempty_spanningTreeContraction hα_inv
    (isPretransitive_closure_of_connected hconn hα hrot)
  let N : ℕ := Fintype.card H.Dart; have : NeZero N := ⟨Fintype.card_ne_zero⟩
  let e : H.Dart ≃ Fin N := c.cyclicNumbering
  let μ : Perm (Fin N) := c.chordMatching
  let α' : Perm (Fin N) := e.permCongr α
  let ρ' : Perm (Fin N) := e.permCongr ρ
  have hμ_nc : μ.IsNoncrossingMatching :=
    c.isPlanarContraction_iff.mp (c.isPlanarContraction_iff_dartEulerChar_eq_two.mpr heuler)
  have hμ_inv : Involutive μ := c.involutive_chordMatching
  have hα'_inv : Involutive α' := fun i ↦ by
    dsimp only [α']; rw [Equiv.permCongr_apply, Equiv.permCongr_apply, e.symm_apply_apply,
      hα_inv, e.apply_symm_apply]
  have hα'_ne : ∀ i : Fin N, α' i ≠ i := fun i h ↦
    hα_ne (e.symm i) (e.injective (by simpa [α', Equiv.permCongr_apply] using h))
  have hμ_or : ∀ i : Fin N, μ i = i ∨ μ i = α' i := fun i ↦ by
    have hdef : μ i = e (c.matching (e.symm i)) := by
      rw [show μ = c.chordMatching from rfl, c.chordMatching_def, Equiv.permCongr_apply]
    rcases c.matching_apply_eq_or (e.symm i) with h | h
    · exact Or.inl (by rw [hdef, h, e.apply_symm_apply])
    · exact Or.inr (by rw [hdef, h]; rfl)
  have hμ_symm : ∀ i : Fin N, μ i = i ↔ μ (α' i) = α' i := by
    have hdir : ∀ i : Fin N, μ i = i → μ (α' i) = α' i := fun i hi ↦
      (hμ_or (α' i)).elim id fun h ↦ by
        rw [hα'_inv i] at h
        exact (hα'_ne i ((by rw [← hμ_inv (α' i), h, hi] : α' i = i))).elim
    exact fun i ↦ ⟨hdir i, fun h ↦ by simpa [hα'_inv i] using hdir (α' i) h⟩
  let τ : Perm (Fin N) := α' * μ
  have hτ_cases : ∀ i : Fin N,
      (μ i = i ∧ τ i = α' i ∧ τ i ≠ i) ∨ (μ i = α' i ∧ τ i = i ∧ μ i ≠ i) := fun i ↦ by
    rcases hμ_or i with h | h
    · exact Or.inl ⟨h, by simp [τ, h], by simp [τ, h, hα'_ne i]⟩
    · exact Or.inr ⟨h, by simp [τ, h, hα'_inv i], by rw [h]; exact hα'_ne i⟩
  have hτ_inv : Involutive τ := fun i ↦ by
    rcases hτ_cases i with ⟨hμi, hτi, -⟩ | ⟨-, hτi, -⟩
    · rw [hτi]; simp [τ, (hμ_symm i).mp hμi, hα'_inv i]
    · rw [hτi, hτi]
  have hτρ : τ * finRotate N = ρ' := by
    have hμdef : μ = e.permCongr c.matching := c.chordMatching_def
    change e.permCongr α * μ * finRotate N = e.permCongr ρ
    rw [hμdef, ← c.permCongr_cyclicNumbering_rotation, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul,
      c.mul_matching_mul_rotation hα_inv]
  have hτ_nc : τ.IsNoncrossingMatching := by
    have hτ_c := two_mul_involutionEdgeCount hτ_inv
    have hμ_c := two_mul_involutionEdgeCount hμ_inv
    have hα'_c := two_mul_involutionEdgeCount hα'_inv
    have hα'_all : Fintype.card {i : Fin N // α' i ≠ i} = N := by
      have h0 : Fintype.card {i : Fin N // ¬ α' i ≠ i} = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨i, hi⟩ ↦ hi (hα'_ne i)⟩
      have hs := Fintype.card_subtype_compl (fun i : Fin N ↦ α' i ≠ i)
      have hle : Fintype.card {i : Fin N // α' i ≠ i} ≤ N := by
        simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin N ↦ α' i ≠ i)
      rw [Fintype.card_fin] at hs; omega
    have hpart : Fintype.card {i : Fin N // τ i ≠ i} + Fintype.card {i : Fin N // μ i ≠ i} = N := by
      have heq : Fintype.card {i : Fin N // τ i ≠ i} = Fintype.card {i : Fin N // ¬ μ i ≠ i} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by
          rcases hτ_cases i with ⟨h1, -, h3⟩ | ⟨-, h2, h3⟩
          · simp [h1, h3]
          · simp [h2, h3])
      have hs := Fintype.card_subtype_compl (fun i : Fin N ↦ μ i ≠ i)
      have hle : Fintype.card {i : Fin N // μ i ≠ i} ≤ N := by
        simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin N ↦ μ i ≠ i)
      rw [Fintype.card_fin] at hs; omega
    have hbetti := c.involutionEdgeCount_matching_add
    have hμe : involutionEdgeCount μ = involutionEdgeCount c.matching :=
      c.involutionEdgeCount_chordMatching
    have hαe : involutionEdgeCount α' = involutionEdgeCount α := involutionEdgeCount_permCongr e α
    have hρe : orbitCount ρ' = orbitCount ρ := Equiv.orbitCount_permCongr e ρ
    exact (isNoncrossingMatching_iff_orbitCount_finRotate_mul hτ_inv).mpr
      (by rw [orbitCount_mul_comm, hτρ, hρe]; omega)
  let pos : Fin N → ℝ := fun j ↦ (j.val : ℝ)
  have hpos_sm : StrictMono pos := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  obtain ⟨D⟩ := exists_ribbonTreeDrawing (involutionEdgeCount τ) τ hτ_inv hτ_nc rfl pos hpos_sm 0
  classical
  have hex_dart : ∀ v : V, ∃ d : H.Dart, d.fst = v := fun v ↦ by
    obtain ⟨d₀⟩ := hE
    by_cases hv : v = d₀.fst
    · exact ⟨d₀, hv.symm⟩
    · obtain ⟨w⟩ := hconn.preconnected v d₀.fst
      cases w with | nil => exact (hv rfl).elim | @cons _ y _ hadj _ => exact ⟨⟨(v, y), hadj⟩, rfl⟩
  let dartOf (v : V) : H.Dart := (hex_dart v).choose
  have hdartOf (v : V) : (dartOf v).fst = v := (hex_dart v).choose_spec
  let νH (v : V) : ℂ := D.ν (e (dartOf v))
  have hνH_dart (d : H.Dart) : D.ν (e d) = νH d.fst := by
    obtain ⟨k, hk⟩ := (hrot d (dartOf d.fst)).mpr (hdartOf d.fst).symm
    refine D.ν_sameCycle (hτρ.symm ▸ ⟨k, ?_⟩)
    change (e.permCongr ρ ^ k) (e d) = e (dartOf d.fst); rw [permCongr_zpow_apply, hk]
  have hνH_inj : Injective νH := fun u v heq ↦ by
    obtain ⟨k, hk⟩ : ρ'.SameCycle (e (dartOf u)) (e (dartOf v)) := hτρ ▸ D.sameCycle_of_ν_eq heq
    have hsc : ρ.SameCycle (dartOf u) (dartOf v) := ⟨k, e.injective (by
      have h1 : (e.permCongr ρ ^ k) (e (dartOf u)) = e (dartOf v) := hk
      rwa [permCongr_zpow_apply] at h1)⟩
    rw [← hdartOf u, ← hdartOf v]; exact (hrot _ _).mp hsc
  let chordPath {a b : Fin N} (ha : τ a = a) (hb : τ b = b) : _root_.Path (D.ν a) (D.ν b) :=
    ((D.stub a ha).trans (tentPath (pos a) (pos b))).trans (D.stub b hb).symm
  have hchord_ioo {a b : Fin N} (ha : τ a = a) (hb : τ b = b) :
      chordPath ha hb '' Ioo (0 : unitInterval) 1 =
        (((D.stub a ha '' Ioo (0 : unitInterval) 1 ∪ {mkC (pos a) 0}) ∪
          tentPath (pos a) (pos b) '' Ioo (0 : unitInterval) 1) ∪ {mkC (pos b) 0}) ∪
          D.stub b hb '' Ioo (0 : unitInterval) 1 := by
    dsimp only [chordPath]; rw [path_trans_image_Ioo, path_trans_image_Ioo, path_symm_image_Ioo]
  have hchord_inj {a b : Fin N} (hab : a < b) (ha : τ a = a) (hb : τ b = b) (hνne : D.ν a ≠ D.ν b) :
      Injective (chordPath ha hb) := by
    have htent_ge : ∀ t : unitInterval, 0 ≤ (tentPath (pos a) (pos b) t).im := fun t ↦ by
      rw [tentPath_im]
      exact mul_nonneg (by linarith [hpos_sm hab]) (le_min t.property.1
          (by linarith [t.property.2]))
    have h1_inj : Injective ((D.stub a ha).trans (tentPath (pos a) (pos b))) := by
      refine path_trans_injective (D.stub_inj a ha) (tentPath_injective (hpos_sm hab))
        (Subset.antisymm ?_ (by rintro _ rfl; exact ⟨(D.stub a ha).target_mem_range,
          (tentPath _ _).source_mem_range⟩))
      rintro _ ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
      by_cases hs : (s : ℝ) < 1
      · linarith [D.stub_im_lt a ha s hs, htent_ge t, congrArg Complex.im hst]
      · have hs1 : s = 1 := Subtype.ext (le_antisymm s.property.2 (not_lt.mp hs))
        rw [hs1, (D.stub a ha).target]; exact mem_singleton _
    refine path_trans_injective h1_inj (_root_.Path.injective_symm_iff.mpr (D.stub_inj b hb))
      (Subset.antisymm ?_ (by rintro _ rfl; exact ⟨((D.stub a ha).trans _).target_mem_range,
        (D.stub b hb).symm.source_mem_range⟩))
    rintro _ ⟨hp1, ⟨t, rfl⟩⟩; rw [_root_.Path.trans_range] at hp1
    by_cases ht0 : t = 0
    · rw [ht0, (D.stub b hb).symm.source]; exact mem_singleton _
    · have ht_pos : (0 : ℝ) < (t : ℝ) :=
        lt_of_le_of_ne t.property.1 (fun h ↦ ht0 (Subtype.ext h.symm))
      have hst_lt : ((unitInterval.symm t : unitInterval) : ℝ) < 1 := by
        change 1 - (t : ℝ) < 1; linarith
      have him_lt : ((D.stub b hb).symm t).im < 0 := D.stub_im_lt b hb (unitInterval.symm t) hst_lt
      rcases hp1 with ⟨s, hs⟩ | ⟨s, hs⟩
      · by_cases hs1 : s = 1
        · rw [hs1, (D.stub a ha).target] at hs; linarith [congrArg Complex.im hs, mkC_im (pos a) 0]
        · by_cases hs0 : s = 0
          · rw [hs0, (D.stub a ha).source] at hs
            by_cases ht1 : t = 1
            · rw [ht1, (D.stub b hb).symm.target] at hs; exact (hνne hs).elim
            · have ht_ioo : unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 :=
                ⟨show (0 : ℝ) < 1 - (t : ℝ) by
                  linarith [lt_of_le_of_ne t.property.2 (fun h ↦ ht1 (Subtype.ext h))], hst_lt⟩
              exact (D.stub_avoid_ν b hb a ⟨unitInterval.symm t, ht_ioo, hs.symm⟩).elim
          · have hs_ioo : s ∈ Ioo (0 : unitInterval) 1 :=
              ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ s from s.property.1) (Ne.symm hs0),
                lt_of_le_of_ne (show s ≤ 1 from s.property.2) hs1⟩
            by_cases ht1 : t = 1
            · rw [ht1, (D.stub b hb).symm.target] at hs
              exact (D.stub_avoid_ν a ha b ⟨s, hs_ioo, hs⟩).elim
            · have ht_ioo : unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 :=
                ⟨show (0 : ℝ) < 1 - (t : ℝ) by
                  linarith [lt_of_le_of_ne t.property.2 (fun h ↦ ht1 (Subtype.ext h))], hst_lt⟩
              exact (Set.disjoint_left.mp (D.stub_disj_stub a ha b hb (ne_of_lt hab))
                ⟨s, hs_ioo, hs⟩ ⟨unitInterval.symm t, ht_ioo, rfl⟩).elim
      · linarith [htent_ge s, congrArg Complex.im hs]
  have hdart_symm {u v : V} (h : H.Adj u v) :
      e (⟨(u, v), h⟩ : H.Dart).symm = α' (e ⟨(u, v), h⟩) := by
    change e (⟨(u, v), h⟩ : H.Dart).symm = e (α (e.symm (e ⟨(u, v), h⟩)))
    rw [e.symm_apply_apply, hα]
  have hτ_fix_symm {i : Fin N} (hi : τ i = i) : μ i = α' i ∧ τ (α' i) = α' i := by
    have hμi : μ i = α' i := (hτ_cases i).elim (fun h1 ↦ (h1.2.2 hi).elim) (fun h2 ↦ h2.1)
    refine ⟨hμi, (hτ_cases (α' i)).elim (fun h1 ↦ ?_) (fun h2 ↦ h2.2.1)⟩
    exact (hα'_ne i (((hμ_symm i).mpr h1.1).symm.trans hμi).symm).elim
  let γH : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (νH u) (νH v) := fun u v h ↦
    let i := e ⟨(u, v), h⟩
    have hνu : D.ν i = νH u := hνH_dart ⟨(u, v), h⟩
    have hνv : D.ν (α' i) = νH v := by
      rw [← hdart_symm h]; exact hνH_dart (⟨(u, v), h⟩ : H.Dart).symm
    if hi : τ i ≠ i then
      have hτi : τ i = α' i := (hτ_cases i).elim (fun h1 ↦ h1.2.1) (fun h2 ↦ (hi h2.2.1).elim)
      (D.treeArc i hi).cast hνu.symm (by rw [← hνv, hτi])
    else
      have hτi : τ i = i := not_not.mp hi
      have hτj : τ (α' i) = α' i := (hτ_fix_symm hτi).2
      if i < α' i then (chordPath hτi hτj).cast hνu.symm hνv.symm
      else (chordPath hτj hτi).symm.cast hνu.symm hνv.symm
  have hγH_cases {u v : V} (h : H.Adj u v) :
      let i := e ⟨(u, v), h⟩
      (∃ (hi : τ i ≠ i), τ i = α' i ∧
        γH h '' Ioo (0 : unitInterval) 1 = D.treeArc i hi '' Ioo (0 : unitInterval) 1) ∨
      (∃ (a b : Fin N) (hab : a < b) (ha : τ a = a) (hb : τ b = b),
        μ a = b ∧ ({a, b} : Set (Fin N)) = {i, α' i} ∧
        γH h '' Ioo (0 : unitInterval) 1 = chordPath ha hb '' Ioo (0 : unitInterval) 1) := by
    let i := e ⟨(u, v), h⟩
    by_cases hi : τ i ≠ i
    · refine Or.inl ⟨hi, (hτ_cases i).elim (fun h1 ↦ h1.2.1) (fun h2 ↦ (hi h2.2.1).elim), ?_⟩
      ext p; simp only [mem_image, γH]; split_ifs with h1
      · rfl
      · exact (h1 hi).elim
    · right; have hτi : τ i = i := not_not.mp hi; have hfix := hτ_fix_symm hτi
      by_cases hlt : i < α' i
      · refine ⟨i, α' i, hlt, hτi, hfix.2, hfix.1, rfl, ?_⟩
        ext p; simp only [mem_image, γH]; split_ifs with h1
        · exact (hi h1).elim
        · rfl
      · have hgt : α' i < i := lt_of_le_of_ne (not_lt.mp hlt) (hα'_ne i)
        refine ⟨α' i, i, hgt, hfix.2, hτi, by rw [← hfix.1, hμ_inv], Set.pair_comm _ _, ?_⟩
        have hcoe : (γH h '' Ioo (0 : unitInterval) 1) =
            (chordPath hfix.2 hτi).symm '' Ioo (0 : unitInterval) 1 := by
          ext p; simp only [mem_image, γH]; split_ifs with h1
          · exact (hi h1).elim
          · rfl
        rw [hcoe]; exact path_symm_image_Ioo _
  have hpair_disj {u v u' v' : V} (h : H.Adj u v) (h' : H.Adj u' v') (hne : s(u, v) ≠ s(u', v')) :
      Disjoint ({e ⟨(u, v), h⟩, α' (e ⟨(u, v), h⟩)} : Set (Fin N))
        {e ⟨(u', v'), h'⟩, α' (e ⟨(u', v'), h'⟩)} := by
    refine Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne ?_
    rw [← hdart_symm h] at hx₁; rw [← hdart_symm h'] at hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h2 | h2
    · have hd := e.injective h2; rw [show u = u' from congrArg (·.fst) hd,
        show v = v' from congrArg (·.snd) hd]
    · have hd := e.injective h2; rw [show u = v' from congrArg (·.fst) hd,
        show v = u' from congrArg (·.snd) hd, Sym2.eq_swap]
    · have hd := e.injective h2; rw [show v = u' from congrArg (·.fst) hd,
        show u = v' from congrArg (·.snd) hd, Sym2.eq_swap]
    · have hd := e.injective h2; rw [show v = v' from congrArg (·.fst) hd,
        show u = u' from congrArg (·.snd) hd]
  have hchord_split : ∀ {a b : Fin N} (hab : a < b) (ha : τ a = a) (hb : τ b = b) {z : ℂ},
      z ∈ chordPath ha hb '' Ioo (0 : unitInterval) 1 →
      (z.im < 0 ∧ (z ∈ D.stub a ha '' Ioo (0 : unitInterval) 1 ∨
          z ∈ D.stub b hb '' Ioo (0 : unitInterval) 1)) ∨
      (z.im = 0 ∧ (z = mkC (pos a) 0 ∨ z = mkC (pos b) 0)) ∨
      (0 < z.im ∧ z ∈ tentPath (pos a) (pos b) '' Ioo (0 : unitInterval) 1) := by
    intro a b hab ha hb z hz; rw [hchord_ioo ha hb] at hz
    rcases hz with (((⟨t, ht, rfl⟩ | rfl) | ⟨t, ht, rfl⟩) | rfl) | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨D.stub_im_lt a ha t ht.2, Or.inl ⟨t, ht, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨by simp, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨tentPath_im_pos (hpos_sm hab) ht, t, ht, rfl⟩)
    · exact Or.inr (Or.inl ⟨by simp, Or.inr rfl⟩)
    · exact Or.inl ⟨D.stub_im_lt b hb t ht.2, Or.inr ⟨t, ht, rfl⟩⟩
  refine IsPlanarDrawing.of_unsymmetrized hνH_inj γH ?_ ?_ ?_
  · intro u v h
    let i := e ⟨(u, v), h⟩
    have hνne : D.ν i ≠ D.ν (α' i) := by
      rw [hνH_dart ⟨(u, v), h⟩, ← hdart_symm h, hνH_dart]; exact hνH_inj.ne h.ne
    dsimp only [γH]; split_ifs with hi hlt
    · exact D.treeArc_inj i hi
    · exact hchord_inj hlt _ _ hνne
    · exact _root_.Path.injective_symm_iff.mpr
        (hchord_inj (lt_of_le_of_ne (not_lt.mp hlt) (hα'_ne i)) _ _ hνne.symm)
  · intro u v h w hw
    rcases hγH_cases h with ⟨hi, -, ho⟩ | ⟨a, b, hab, ha, hb, -, -, ho⟩
    · exact D.treeArc_avoid_ν _ hi _ (ho ▸ hw)
    · rcases hchord_split hab ha hb (ho ▸ hw) with ⟨-, hs | hs⟩ | ⟨hz, -⟩ | ⟨hp, -⟩
      · exact D.stub_avoid_ν a ha _ hs
      · exact D.stub_avoid_ν b hb _ hs
      · linarith [D.ν_im_lt (e (dartOf w))]
      · linarith [D.ν_im_lt (e (dartOf w))]
  · intro u v u' v' h h' hne
    have hpd := hpair_disj h h' hne
    have htree_disj_chord : ∀ {i : Fin N} (hi : τ i ≠ i) {a b : Fin N} (hab : a < b)
        (ha : τ a = a) (hb : τ b = b),
        Disjoint (D.treeArc i hi '' Ioo (0 : unitInterval) 1)
          (chordPath ha hb '' Ioo (0 : unitInterval) 1) := by
      intro i hi a b hab ha hb
      refine Set.disjoint_left.mpr fun z ⟨t, ht, hzt⟩ hzc ↦ ?_
      rcases hchord_split hab ha hb hzc with ⟨-, hs | hs⟩ | ⟨hz, -⟩ | ⟨hp, -⟩
      · exact Set.disjoint_left.mp (D.stub_disj_tree a ha i hi) hs ⟨t, ht, hzt⟩
      · exact Set.disjoint_left.mp (D.stub_disj_tree b hb i hi) hs ⟨t, ht, hzt⟩
      · linarith [D.treeArc_im_lt i hi t, congrArg Complex.im hzt]
      · linarith [D.treeArc_im_lt i hi t, congrArg Complex.im hzt]
    rcases hγH_cases h with ⟨hi₁, -, ho₁⟩ | ⟨a₁, b₁, hab₁, ha₁, hb₁, hμ₁, hs₁, ho₁⟩ <;>
    rcases hγH_cases h' with ⟨hi₂, hτ₂, ho₂⟩ | ⟨a₂, b₂, hab₂, ha₂, hb₂, hμ₂, hs₂, ho₂⟩
    · rw [ho₁, ho₂]
      exact D.treeArc_disj _ hi₁ _ hi₂
        (fun h ↦ Set.disjoint_left.mp hpd (mem_insert _ _) (h ▸ mem_insert _ _))
        (fun h ↦ Set.disjoint_left.mp hpd (mem_insert _ _) (h ▸ hτ₂ ▸ mem_insert_of_mem _ rfl))
    · rw [ho₁, ho₂]; exact htree_disj_chord hi₁ hab₂ ha₂ hb₂
    · rw [ho₁, ho₂]; exact (htree_disj_chord hi₂ hab₁ ha₁ hb₁).symm
    · rw [ho₁, ho₂]
      have hpd' : Disjoint ({a₁, b₁} : Set (Fin N)) {a₂, b₂} := by rwa [hs₁, hs₂]
      have h12 : a₁ ≠ a₂ := fun h ↦ Set.disjoint_left.mp hpd' (mem_insert _ _) (h ▸ mem_insert _ _)
      have h1b : a₁ ≠ b₂ := fun h ↦
        Set.disjoint_left.mp hpd' (mem_insert _ _) (h ▸ mem_insert_of_mem _ rfl)
      have hb1 : b₁ ≠ a₂ := fun h ↦
        Set.disjoint_left.mp hpd' (mem_insert_of_mem _ rfl) (h ▸ mem_insert _ _)
      have hbb : b₁ ≠ b₂ := fun h ↦
        Set.disjoint_left.mp hpd' (mem_insert_of_mem _ rfl) (h ▸ mem_insert_of_mem _ rfl)
      have hnc_tent : pos b₁ < pos a₂ ∨ pos b₂ < pos a₁ ∨
          (pos a₁ < pos a₂ ∧ pos b₂ < pos b₁) ∨ (pos a₂ < pos a₁ ∧ pos b₁ < pos b₂) := by
        have hnc := isNoncrossingMatching_iff.mp hμ_nc
        rcases lt_or_gt_of_ne h12 with hlt | hgt
        · rcases lt_or_gt_of_ne hb1 with hba | hab
          · exact Or.inl (hpos_sm hba)
          · have hnot : ¬ b₁ < b₂ := by simpa [hμ₁, hμ₂] using hnc hlt (hμ₁.symm ▸ hab)
            exact Or.inr (Or.inr (Or.inl ⟨hpos_sm hlt,
              hpos_sm (lt_of_le_of_ne (not_lt.mp hnot) hbb.symm)⟩))
        · rcases lt_or_gt_of_ne h1b with hab | hba
          · have hnot : ¬ b₂ < b₁ := by simpa [hμ₁, hμ₂] using hnc hgt (hμ₂.symm ▸ hab)
            exact Or.inr (Or.inr (Or.inr ⟨hpos_sm hgt,
              hpos_sm (lt_of_le_of_ne (not_lt.mp hnot) hbb)⟩))
          · exact Or.inr (Or.inl (hpos_sm hba))
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      rcases hchord_split hab₁ ha₁ hb₁ hz₁ with ⟨_, hs₁ | hs₁⟩ | ⟨_, he₁⟩ | ⟨_, ht₁⟩ <;>
      rcases hchord_split hab₂ ha₂ hb₂ hz₂ with ⟨_, hs₂ | hs₂⟩ | ⟨_, he₂⟩ | ⟨_, ht₂⟩ <;>
      try linarith
      · exact Set.disjoint_left.mp (D.stub_disj_stub a₁ ha₁ a₂ ha₂ h12) hs₁ hs₂
      · exact Set.disjoint_left.mp (D.stub_disj_stub a₁ ha₁ b₂ hb₂ h1b) hs₁ hs₂
      · exact Set.disjoint_left.mp (D.stub_disj_stub b₁ hb₁ a₂ ha₂ hb1) hs₁ hs₂
      · exact Set.disjoint_left.mp (D.stub_disj_stub b₁ hb₁ b₂ hb₂ hbb) hs₁ hs₂
      · rcases he₁ with rfl | rfl <;> rcases he₂ with h | h
        · exact h12 (hpos_sm.injective (mkC_inj.mp h).1)
        · exact h1b (hpos_sm.injective (mkC_inj.mp h).1)
        · exact hb1 (hpos_sm.injective (mkC_inj.mp h).1)
        · exact hbb (hpos_sm.injective (mkC_inj.mp h).1)
      · exact Set.disjoint_left.mp
          (tentPath_disj_of_noncrossing (hpos_sm hab₁) (hpos_sm hab₂) hnc_tent) ht₁ ht₂

end DartEulerPlanarity

end SimpleGraph
