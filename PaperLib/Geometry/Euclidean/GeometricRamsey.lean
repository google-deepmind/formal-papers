/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.EuclideanRamsey
public import PaperLib.Geometry.Euclidean.AcutePointSet
public import PaperLib.Geometry.Euclidean.EquilateralTriangle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Geometric Ramsey Arrows, Hypercubes, and Two-Color Triangle Theorems

Metric and canonical Ramsey arrows on pseudometric spaces, Euclidean hypercubes $I^m(a)$ and
regular simplices $S_m(a)$, unconditional two-color triangle Ramsey theorems in $\mathbb{R}^3$,
and positive/negative benchmark examples.

## Main declarations

* `Metric.IsIsometricCopy`, `Metric.IsMonoSet`, `Metric.IsRainbowSet`, `Metric.HasRamseyArrow`,
  `Metric.HasCanonicalRamseyArrow`, `Metric.HasCanonicalRamsey`, `Metric.HasBoundedCanonicalRamsey`,
  `Metric.isIsometricCopy_iff_areCongruent`, `Metric.hasRamseyArrow_univ_euclidean_iff`,
  `Metric.hasBoundedCanonicalRamsey_univ_euclidean_iff`, `Isometry.isIsometricCopy_image`,
  `Metric.IsIsometricCopy.refl`, `Metric.IsIsometricCopy.symm`, `Metric.IsIsometricCopy.trans`,
  `Metric.HasCanonicalRamseyArrow.elim`, `Metric.HasCanonicalRamseyArrow.mono_left`,
  `Metric.HasCanonicalRamseyArrow.of_isometry`, `Metric.HasCanonicalRamsey.of_ramseyArrow`,
  `Metric.HasBoundedCanonicalRamsey.mono_colors`, `EuclideanSpace.HasRamseyArrow.mono_dim`,
  `EuclideanSpace.HasBoundedCanonicalRamsey.mono_dim`
* `EuclideanSpace.castLE`, `EuclideanSpace.append`, `EuclideanSpace.prodSet`,
  `EuclideanSpace.hypercubeSet`, `EuclideanSpace.simplexSet`,
  `EuclideanSpace.simplexSet_eq_regularSimplexCoord`, `EuclideanSpace.isEuclideanRamsey_simplexSet`,
  `EuclideanSpace.simplexSet_two_subset_hypercubeSet_one`,
  `EuclideanSpace.isIsometricCopy_hypercubeSet_prod`,
  `EuclideanSpace.simplexSet_card`, `EuclideanSpace.hypercubeSet_card`
* `EuclideanSpace.equilateral_twoColorRamsey_finThree`,
  `EuclideanSpace.acuteTriangle_twoColorRamsey_finThree`,
  `EuclideanSpace.rightTriangle_twoColorRamsey_finThree`

## References

* Panna Gehér, Arsenii Sagdeev, Géza Tóth, *Canonical theorems in geometric Ramsey theory*,
  arXiv:2404.11454 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped RealInnerProductSpace

/-! ### Metric and Canonical Ramsey Definitions -/

namespace Metric

section CopyAndColoring
variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- `A' ⊆ Y` is an isometric copy of `A ⊆ X` (canonically `Set.AreCongruent A A'`). -/
@[expose] def IsIsometricCopy (A : Set X) (A' : Set Y) : Prop :=
  Set.AreCongruent A A'

/-- Equivalence between `Metric.IsIsometricCopy` and `Set.AreCongruent`. -/
theorem isIsometricCopy_iff_areCongruent {A : Set X} {A' : Set Y} :
    IsIsometricCopy A A' ↔ Set.AreCongruent A A' := Iff.rfl

/-- Equivalence unfolding of `Metric.IsIsometricCopy`. -/
theorem isIsometricCopy_iff {A : Set X} {A' : Set Y} :
    IsIsometricCopy A A' ↔ ∃ f : A → A', Function.Bijective f ∧ Isometry f := by
  rw [isIsometricCopy_iff_areCongruent, Set.areCongruent_def]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e, e.bijective, fun x y ↦ (he x y).symm⟩, fun ⟨f, hb, hi⟩ ↦ ?_⟩
  exact ⟨Equiv.ofBijective f hb, fun x y ↦ (hi x y).symm⟩

/-- Definitional unfolding of `Metric.IsIsometricCopy`. -/
theorem isIsometricCopy_def (A : Set X) (A' : Set Y) :
    IsIsometricCopy A A' = (∃ f : A → A', Function.Bijective f ∧ Isometry f) :=
  propext isIsometricCopy_iff

/-- Distance-preserving characterization of `Metric.IsIsometricCopy`. -/
theorem isIsometricCopy_iff_dist {A : Set X} {A' : Set Y} :
    IsIsometricCopy A A' ↔
      ∃ f : A → A', Function.Bijective f ∧ ∀ x y : A, dist (f x) (f y) = dist x y := by
  simp_rw [isIsometricCopy_iff, isometry_iff_dist_eq]

/-- Every subset is an isometric copy of itself. -/
@[simp] theorem IsIsometricCopy.refl (A : Set X) : IsIsometricCopy A A :=
  Set.AreCongruent.refl A

/-- Symmetry of `Metric.IsIsometricCopy`. -/
theorem IsIsometricCopy.symm {A : Set X} {A' : Set Y} (h : IsIsometricCopy A A') :
    IsIsometricCopy A' A := Set.AreCongruent.symm h

/-- Transitivity of `Metric.IsIsometricCopy`. -/
theorem IsIsometricCopy.trans {A : Set X} {B : Set Y} {C : Set Z}
    (h₁ : IsIsometricCopy A B) (h₂ : IsIsometricCopy B C) : IsIsometricCopy A C :=
  Set.AreCongruent.trans h₁ h₂

/-- Isometric copies have equal `Set.ncard` cardinality. -/
theorem IsIsometricCopy.ncard_eq {A : Set X} {A' : Set Y} (h : IsIsometricCopy A A') :
    A.ncard = A'.ncard := Set.AreCongruent.ncard_eq h

/-- Isometric copies share finiteness. -/
theorem IsIsometricCopy.finite_iff {A : Set X} {A' : Set Y} (h : IsIsometricCopy A A') :
    A.Finite ↔ A'.Finite := Set.AreCongruent.finite_iff h

/-- An isometry injective on `A` produces an isometric copy `f '' A`. -/
theorem IsIsometricCopy.of_injOn {A : Set X} {f : X → Y}
    (hf : Isometry f) (hinj : Set.InjOn f A) : IsIsometricCopy A (f '' A) :=
  Set.AreCongruent.of_injOn hf hinj

private lemma isIsometricCopy_range_of_dist_eq {ι M N : Type*} [MetricSpace M] [MetricSpace N]
    {f : ι → M} {g : ι → N} (hf : Function.Injective f)
    (hd : ∀ i j, dist (f i) (f j) = dist (g i) (g j)) :
    IsIsometricCopy (Set.range f) (Set.range g) := by
  have hg : Function.Injective g := fun i j hij ↦ hf (dist_eq_zero.mp (by rw [hd, hij, dist_self]))
  let e := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e, fun x y ↦ ?_⟩
  obtain ⟨i, hi⟩ := x.property; obtain ⟨j, hj⟩ := y.property
  have hxi : (Equiv.ofInjective f hf).symm x = i :=
    (Equiv.ofInjective f hf).symm_apply_eq.mpr (Subtype.ext hi.symm)
  have hyj : (Equiv.ofInjective f hf).symm y = j :=
    (Equiv.ofInjective f hf).symm_apply_eq.mpr (Subtype.ext hj.symm)
  simp only [edist_dist, e, Equiv.trans_apply, hxi, hyj, Equiv.ofInjective_apply,
    ← hi, ← hj, (hd i j).symm]

private lemma range_finThree {K : Type*} (a b c : K) : Set.range ![a, b, c] = {a, b, c} := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], fun h ↦ by
    rcases h with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩

/-- Two triples of pairwise distinct points with matching pairwise distances are isometric
copies. -/
theorem isIsometricCopy_triple_of_dist_eq {M N : Type*} [MetricSpace M] [MetricSpace N]
    {p₀ p₁ p₂ : M} {q₀ q₁ q₂ : N} (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hp₁₂ : p₁ ≠ p₂)
    (h₀₁ : dist p₀ p₁ = dist q₀ q₁) (h₀₂ : dist p₀ p₂ = dist q₀ q₂)
    (h₁₂ : dist p₁ p₂ = dist q₁ q₂) :
    IsIsometricCopy ({p₀, p₁, p₂} : Set M) ({q₀, q₁, q₂} : Set N) := by
  rw [← range_finThree p₀ p₁ p₂, ← range_finThree q₀ q₁ q₂]
  exact isIsometricCopy_range_of_dist_eq (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [dist_self, h₀₁, h₀₂, h₁₂, dist_comm])
end CopyAndColoring
end Metric

/-- Every isometry from a metric space `X` to a pseudometric space `Y` sends `A ⊆ X` to an
isometric copy `f '' A`. -/
theorem Isometry.isIsometricCopy_image {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (A : Set X) : Metric.IsIsometricCopy A (f '' A) :=
  Metric.IsIsometricCopy.of_injOn hf hf.injective.injOn

namespace Metric

section MonoRainbow
variable {X κ : Type*}

/-- `S ⊆ X` is monochromatic under `c : X → κ` (canonically `Set.IsMonoConfig c S`). -/
@[expose] def IsMonoSet (c : X → κ) (S : Set X) : Prop := Set.IsMonoConfig c S

/-- Definitional unfolding of `Metric.IsMonoSet`. -/
theorem isMonoSet_def (c : X → κ) (S : Set X) :
    IsMonoSet c S = ∃ col : κ, ∀ x ∈ S, c x = col := rfl

/-- Equivalence unfolding of `Metric.IsMonoSet`. -/
@[simp, grind =] theorem isMonoSet_iff {c : X → κ} {S : Set X} :
    IsMonoSet c S ↔ ∃ col : κ, ∀ x ∈ S, c x = col := Iff.rfl

/-- `S ⊆ X` is rainbow under `c : X → κ` (canonically `Set.IsRainbowConfig c S`). -/
@[expose] def IsRainbowSet (c : X → κ) (S : Set X) : Prop := Set.IsRainbowConfig c S

/-- Definitional unfolding of `Metric.IsRainbowSet`. -/
theorem isRainbowSet_def (c : X → κ) (S : Set X) : IsRainbowSet c S = Set.InjOn c S := rfl

/-- Equivalence unfolding of `Metric.IsRainbowSet`. -/
@[simp, grind =] theorem isRainbowSet_iff {c : X → κ} {S : Set X} :
    IsRainbowSet c S ↔ Set.InjOn c S := Iff.rfl

/-- Any subset of a monochromatic set is monochromatic. -/
theorem IsMonoSet.subset {c : X → κ} {S T : Set X} (hT : IsMonoSet c T) (hST : S ⊆ T) :
    IsMonoSet c S := Set.IsMonoConfig.mono hST hT

/-- Any subset of a rainbow set is rainbow. -/
theorem IsRainbowSet.subset {c : X → κ} {S T : Set X} (hT : IsRainbowSet c T) (hST : S ⊆ T) :
    IsRainbowSet c S := Set.IsRainbowConfig.mono hST hT
end MonoRainbow

section RamseyArrows
universe u

private lemma transport_subset_of_areCongruent {X₁ X₂ : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] {C₁ : Set X₁} {C₂ : Set X₂}
    {e : C₁ ≃ C₂} (he : Congruent (fun x : C₁ ↦ (x : X₁)) (fun x : C₁ ↦ (e x : X₂)))
    {A' : Set X₁} (hAC : A' ⊆ C₁) :
    Subtype.val '' (e '' (Subtype.val ⁻¹' A' : Set C₁)) ⊆ C₂ ∧
      IsIsometricCopy A' (Subtype.val '' (e '' (Subtype.val ⁻¹' A' : Set C₁))) := by
  refine ⟨by rintro _ ⟨y, _, rfl⟩; exact y.property, ?_⟩
  let S₁ : Set C₁ := Subtype.val ⁻¹' A'
  let f₁ : A' ≃ S₁ :=
    { toFun := fun x ↦ ⟨⟨x.val, hAC x.property⟩, x.property⟩
      invFun := fun y ↦ ⟨y.val.val, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hS₁ : IsIsometricCopy A' S₁ := ⟨f₁, fun _ _ ↦ rfl⟩
  have hS₂ : IsIsometricCopy S₁ (e '' S₁) :=
    ⟨Equiv.Set.image e S₁ e.injective, fun x y ↦ he x.val y.val⟩
  have hS₃ : IsIsometricCopy (e '' S₁) (Subtype.val '' (e '' S₁)) :=
    IsIsometricCopy.of_injOn isometry_subtypeVal Subtype.val_injective.injOn
  exact hS₁.trans (hS₂.trans hS₃)

section TwoSpace
variable {X : Type u} {Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- `C ⊆ X` satisfies `C →_r A` if every `Fin r`-coloring of `C` contains a monochromatic
congruent copy of `A` inside `C`. -/
@[expose] def HasRamseyArrow (C : Set X) (A : Set Y) (r : ℕ) : Prop :=
  ∀ c : C → Fin r, ∃ A' ⊆ C,
    Set.AreCongruent A A' ∧ Set.IsMonoConfig c (Subtype.val ⁻¹' A')

/-- Equivalence unfolding of `Metric.HasRamseyArrow`. -/
@[simp, grind =] theorem hasRamseyArrow_iff {C : Set X} {A : Set Y} {r : ℕ} :
    HasRamseyArrow C A r ↔ ∀ c : C → Fin r, ∃ (A' : Set X) (hAC : A' ⊆ C),
      IsIsometricCopy A A' ∧ ∃ col, ∀ x (hx : x ∈ A'), c ⟨x, hAC hx⟩ = col := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨A', hAC, hcopy, col, hcol⟩ := h c
    exact ⟨A', hAC, hcopy, col, fun x hx ↦ hcol ⟨x, hAC hx⟩ hx⟩
  · obtain ⟨A', hAC, hcopy, col, hcol⟩ := h c
    exact ⟨A', hAC, hcopy, col, fun x hx ↦ hcol x.val hx⟩

/-- Definitional unfolding of `Metric.HasRamseyArrow`. -/
theorem hasRamseyArrow_def (C : Set X) (A : Set Y) (r : ℕ) :
    HasRamseyArrow C A r = ∀ c : C → Fin r, ∃ (A' : Set X) (hAC : A' ⊆ C),
      IsIsometricCopy A A' ∧ ∃ col, ∀ x (hx : x ∈ A'), c ⟨x, hAC hx⟩ = col :=
  propext hasRamseyArrow_iff

/-- Characterization of `HasRamseyArrow Set.univ A r` via ambient colorings `X → Fin r`. -/
theorem hasRamseyArrow_univ_iff {A : Set Y} {r : ℕ} :
    HasRamseyArrow (Set.univ : Set X) A r ↔
      ∀ c : X → Fin r, ∃ A' : Set X, IsIsometricCopy A A' ∧ IsMonoSet c A' := by
  rw [hasRamseyArrow_iff]
  exact ⟨fun h c ↦ let ⟨A', _, hi, col, hc⟩ := h (fun x ↦ c x.val); ⟨A', hi, col, hc⟩,
   fun h c ↦ let ⟨A', hi, col, hc⟩ := h (fun x ↦ c ⟨x, Set.mem_univ x⟩)
    ⟨A', Set.subset_univ _, hi, col, hc⟩⟩

/-- Bridge identifying `HasRamseyArrow Set.univ A r` in `ℝ^d` with
`EuclideanSpace.ArrowsRamsey d r A`. -/
theorem hasRamseyArrow_univ_euclidean_iff {d r : ℕ} {A : Set Y} :
    HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin d))) A r ↔
      EuclideanSpace.ArrowsRamsey d r A := by
  rw [hasRamseyArrow_univ_iff, EuclideanSpace.arrowsRamsey_iff]
  rfl

/-- When `0 < r`, `HasRamseyArrow C A r` is equivalent to ambient colorings `c : X → Fin r`. -/
theorem hasRamseyArrow_iff_ambient {C : Set X} {A : Set Y} {r : ℕ} (hr : 0 < r) :
    HasRamseyArrow C A r ↔ ∀ c : X → Fin r, ∃ A' ⊆ C, IsIsometricCopy A A' ∧ IsMonoSet c A' := by
  classical
  rw [hasRamseyArrow_iff]
  refine ⟨fun h c ↦ let ⟨A', hAC, hi, col, hc⟩ := h (fun x ↦ c x.val); ⟨A', hAC, hi, col, hc⟩,
    fun h c ↦ ?_⟩
  obtain ⟨A', hAC, hi, col, hc⟩ := h (fun x ↦ if hx : x ∈ C then c ⟨x, hx⟩ else ⟨0, hr⟩)
  refine ⟨A', hAC, hi, col, fun x hx ↦ ?_⟩
  have hcx := hc x hx; dsimp only at hcx
  split_ifs at hcx with hxC
  · exact hcx
  · exact absurd (hAC hx) hxC

/-- `HasRamseyArrow` is monotone in `C`. -/
theorem HasRamseyArrow.mono_left {C₁ C₂ : Set X} {A : Set Y} {r : ℕ} (hC : C₁ ⊆ C₂)
    (h : HasRamseyArrow C₁ A r) : HasRamseyArrow C₂ A r := fun c ↦
  let ⟨A', hAC₁, hi, col, hc⟩ := h (fun x ↦ c ⟨x.val, hC x.property⟩)
  ⟨A', hAC₁.trans hC, hi, col, fun x hx ↦ hc ⟨x.val, hAC₁ hx⟩ hx⟩

/-- `HasRamseyArrow` is antitone in the color bound `r` (for `0 < r₁`). -/
theorem HasRamseyArrow.mono_colors {C : Set X} {A : Set Y} {r₁ r₂ : ℕ} (hr₁ : 0 < r₁)
    (hle : r₁ ≤ r₂) (h : HasRamseyArrow C A r₂) : HasRamseyArrow C A r₁ := by
  intro c; obtain ⟨A', hAC, hiso, _, hcol⟩ := h (fun x ↦ Fin.castLE hle (c x))
  by_cases hne : A'.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨A', hAC, hiso, c ⟨x₀, hAC hx₀⟩, fun x hx ↦
      Fin.castLE_injective hle ((hcol x hx).trans (hcol ⟨x₀, hAC hx₀⟩ hx₀).symm)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨∅, hAC, hiso, ⟨0, hr₁⟩, fun _ hx ↦ hx.elim⟩

/-- Bounded-color canonical Ramsey arrow `C →_MR^r A`. -/
@[expose] def HasBoundedCanonicalRamsey (C : Set X) (A : Set Y) (r : ℕ) : Prop :=
  ∀ c : C → Fin r,
    (∃ A' ⊆ C, Set.AreCongruent A A' ∧ Set.IsMonoConfig c (Subtype.val ⁻¹' A')) ∨
    (∃ A' ⊆ C, Set.AreCongruent A A' ∧ Set.IsRainbowConfig c (Subtype.val ⁻¹' A'))

/-- Equivalence unfolding of `Metric.HasBoundedCanonicalRamsey`. -/
@[simp, grind =] theorem hasBoundedCanonicalRamsey_iff {C : Set X} {A : Set Y} {r : ℕ} :
    HasBoundedCanonicalRamsey C A r ↔ ∀ c : C → Fin r,
      (∃ (A' : Set X) (hAC : A' ⊆ C),
        IsIsometricCopy A A' ∧ ∃ col, ∀ x (hx : x ∈ A'), c ⟨x, hAC hx⟩ = col) ∨
      (∃ (A' : Set X) (hAC : A' ⊆ C), IsIsometricCopy A A' ∧
        ∀ x (hx : x ∈ A') y (hy : y ∈ A'), c ⟨x, hAC hx⟩ = c ⟨y, hAC hy⟩ → x = y) := by
  refine ⟨fun h c ↦ (h c).imp ?_ ?_, fun h c ↦ (h c).imp ?_ ?_⟩
  · rintro ⟨A', hAC, hi, col, hc⟩
    exact ⟨A', hAC, hi, col, fun x hx ↦ hc ⟨x, hAC hx⟩ hx⟩
  · rintro ⟨A', hAC, hi, hinj⟩
    exact ⟨A', hAC, hi, fun x hx y hy hxy ↦ congrArg Subtype.val (hinj hx hy hxy)⟩
  · rintro ⟨A', hAC, hi, col, hc⟩
    exact ⟨A', hAC, hi, col, fun x hx ↦ hc x.val hx⟩
  · rintro ⟨A', hAC, hi, hinj⟩
    exact ⟨A', hAC, hi, fun x hx y hy hxy ↦ Subtype.ext (hinj x.val hx y.val hy hxy)⟩

/-- Definitional unfolding of `Metric.HasBoundedCanonicalRamsey`. -/
theorem hasBoundedCanonicalRamsey_def (C : Set X) (A : Set Y) (r : ℕ) :
    HasBoundedCanonicalRamsey C A r = ∀ c : C → Fin r,
      (∃ (A' : Set X) (hAC : A' ⊆ C),
        IsIsometricCopy A A' ∧ ∃ col, ∀ x (hx : x ∈ A'), c ⟨x, hAC hx⟩ = col) ∨
      (∃ (A' : Set X) (hAC : A' ⊆ C), IsIsometricCopy A A' ∧
        ∀ x (hx : x ∈ A') y (hy : y ∈ A'), c ⟨x, hAC hx⟩ = c ⟨y, hAC hy⟩ → x = y) :=
  propext hasBoundedCanonicalRamsey_iff

/-- Bridge identifying `HasBoundedCanonicalRamsey Set.univ A r` in `ℝ^d` with
`EuclideanSpace.ArrowsGallaiRamsey d r A A`. -/
theorem hasBoundedCanonicalRamsey_univ_euclidean_iff {d r : ℕ} {A : Set Y} :
    HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin d))) A r ↔
      EuclideanSpace.ArrowsGallaiRamsey d r A A := by
  rw [hasBoundedCanonicalRamsey_iff, EuclideanSpace.arrowsGallaiRamsey_iff]
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · rcases h (fun x ↦ c x.val) with ⟨A', _, hi, col, hc⟩ | ⟨A', _, hi, hinj⟩
    · exact Or.inr ⟨A', hi, col, hc⟩
    · exact Or.inl ⟨A', hi, fun x hx y hy hxy ↦ hinj x hx y hy hxy⟩
  · rcases h (fun x ↦ c ⟨x, Set.mem_univ x⟩) with ⟨A', hi, hinj⟩ | ⟨A', hi, col, hc⟩
    · exact Or.inr ⟨A', Set.subset_univ _, hi, fun x hx y hy hxy ↦ hinj hx hy hxy⟩
    · exact Or.inl ⟨A', Set.subset_univ _, hi, col, hc⟩

/-- `HasBoundedCanonicalRamsey` is monotone in `C`. -/
theorem HasBoundedCanonicalRamsey.mono_left {C₁ C₂ : Set X} {A : Set Y} {r : ℕ}
    (hC : C₁ ⊆ C₂) (h : HasBoundedCanonicalRamsey C₁ A r) : HasBoundedCanonicalRamsey C₂ A r :=
  fun c ↦ (h (fun x ↦ c ⟨x.val, hC x.property⟩)).imp
    (fun ⟨A', hAC₁, hi, col, hc⟩ ↦ ⟨A', hAC₁.trans hC, hi, col, fun x hx ↦
      hc ⟨x.val, hAC₁ hx⟩ hx⟩)
    (fun ⟨A', hAC₁, hi, hj⟩ ↦ ⟨A', hAC₁.trans hC, hi, fun x hx y hy hxy ↦ by
      have heq : (⟨x.val, hAC₁ hx⟩ : C₁) = ⟨y.val, hAC₁ hy⟩ :=
        hj (show (⟨x.val, hAC₁ hx⟩ : C₁) ∈ Subtype.val ⁻¹' A' from hx)
          (show (⟨y.val, hAC₁ hy⟩ : C₁) ∈ Subtype.val ⁻¹' A' from hy) hxy
      exact Subtype.ext (congrArg (Subtype.val : C₁ → X) heq)⟩)

/-- `HasBoundedCanonicalRamsey` is antitone in the color bound `r`. -/
theorem HasBoundedCanonicalRamsey.mono_colors {C : Set X} {A : Set Y} {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (h : HasBoundedCanonicalRamsey C A r₂) : HasBoundedCanonicalRamsey C A r₁ := by
  intro c
  rcases h (fun x ↦ Fin.castLE hle (c x)) with ⟨A', hAC, hi, _, hc⟩ | ⟨A', hAC, hi, hj⟩
  · by_cases hAne : A'.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hAne
      exact Or.inl ⟨A', hAC, hi, c ⟨x₀, hAC hx₀⟩, fun x hx ↦
        Fin.castLE_injective hle ((hc x hx).trans (hc ⟨x₀, hAC hx₀⟩ hx₀).symm)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hAne; subst hAne
      exact Or.inr ⟨∅, hAC, hi, fun _ hx ↦ hx.elim⟩
  · exact Or.inr ⟨A', hAC, hi, fun x hx y hy hxy ↦ hj hx hy (congrArg (Fin.castLE hle) hxy)⟩

/-- Every `r`-color Ramsey arrow implies the bounded `r`-color canonical Ramsey arrow. -/
theorem HasBoundedCanonicalRamsey.of_ramseyArrow {C : Set X} {A : Set Y} {r : ℕ}
    (h : HasRamseyArrow C A r) : HasBoundedCanonicalRamsey C A r := fun c ↦ Or.inl (h c)

/-- If `A` is finite and `r < A.ncard`, `HasBoundedCanonicalRamsey C A r` implies
`HasRamseyArrow C A r`. -/
theorem HasRamseyArrow.of_hasBoundedCanonicalRamsey {C : Set X} {A : Set Y} {r : ℕ}
    (_hfin : A.Finite) (hr : r < A.ncard) (h : HasBoundedCanonicalRamsey C A r) :
    HasRamseyArrow C A r := by
  intro c; rcases h c with hmono | ⟨A', hAC, hcopy, hrb⟩
  · exact hmono
  · exfalso
    have hle : (Subtype.val ⁻¹' A' : Set C).ncard ≤ r := by
      simpa using hrb.ncard_le_natCard
    let e : (Subtype.val ⁻¹' A' : Set C) ≃ A' :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun y ↦ ⟨⟨y.val, hAC y.property⟩, y.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard : (Subtype.val ⁻¹' A' : Set C).ncard = A.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_coe_set_eq, hcopy.ncard_eq]
    omega
end TwoSpace

section ThreeSpace
variable {X : Type u} {Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [PseudoMetricSpace Z]

/-- Asymmetric canonical Ramsey arrow `C →_MR (A, B)`. -/
@[expose] def HasCanonicalRamseyArrow (C : Set X) (A : Set Y) (B : Set Z) : Prop :=
  ∀ (κ : Type u) (c : C → κ),
    (∃ A' ⊆ C, Set.AreCongruent A A' ∧ Set.IsMonoConfig c (Subtype.val ⁻¹' A')) ∨
    (∃ B' ⊆ C, Set.AreCongruent B B' ∧ Set.IsRainbowConfig c (Subtype.val ⁻¹' B'))

/-- Equivalence unfolding of `Metric.HasCanonicalRamseyArrow`. -/
@[simp, grind =] theorem hasCanonicalRamseyArrow_iff {C : Set X} {A : Set Y} {B : Set Z} :
    HasCanonicalRamseyArrow C A B ↔ ∀ (κ : Type u) (c : C → κ),
      (∃ (A' : Set X) (hAC : A' ⊆ C),
        IsIsometricCopy A A' ∧ ∃ col, ∀ x (hx : x ∈ A'), c ⟨x, hAC hx⟩ = col) ∨
      (∃ (B' : Set X) (hBC : B' ⊆ C), IsIsometricCopy B B' ∧
        ∀ x (hx : x ∈ B') y (hy : y ∈ B'), c ⟨x, hBC hx⟩ = c ⟨y, hBC hy⟩ → x = y) := by
  refine ⟨fun h κ c ↦ (h κ c).imp ?_ ?_, fun h κ c ↦ (h κ c).imp ?_ ?_⟩
  · rintro ⟨A', hAC, hi, col, hc⟩; exact ⟨A', hAC, hi, col, fun x hx ↦ hc ⟨x, hAC hx⟩ hx⟩
  · rintro ⟨B', hBC, hi, hinj⟩
    exact ⟨B', hBC, hi, fun x hx y hy hxy ↦ congrArg Subtype.val (hinj hx hy hxy)⟩
  · rintro ⟨A', hAC, hi, col, hc⟩; exact ⟨A', hAC, hi, col, fun x hx ↦ hc x.val hx⟩
  · rintro ⟨B', hBC, hi, hinj⟩
    exact ⟨B', hBC, hi, fun x hx y hy hxy ↦ Subtype.ext (hinj x.val hx y.val hy hxy)⟩

/-- Definitional unfolding of `Metric.HasCanonicalRamseyArrow`. -/
theorem hasCanonicalRamseyArrow_def (C : Set X) (A : Set Y) (B : Set Z) :
    HasCanonicalRamseyArrow C A B = ∀ (κ : Type u) (c : C → κ),
      (∃ (A' : Set X) (hAC : A' ⊆ C),
        IsIsometricCopy A A' ∧ ∃ col, ∀ x (hx : x ∈ A'), c ⟨x, hAC hx⟩ = col) ∨
      (∃ (B' : Set X) (hBC : B' ⊆ C), IsIsometricCopy B B' ∧
        ∀ x (hx : x ∈ B') y (hy : y ∈ B'), c ⟨x, hBC hx⟩ = c ⟨y, hBC hy⟩ → x = y) :=
  propext hasCanonicalRamseyArrow_iff

/-- Universe-polymorphic elimination for `Metric.HasCanonicalRamseyArrow` over any `κ`. -/
theorem HasCanonicalRamseyArrow.elim {κ : Type*} {C : Set X} {A : Set Y} {B : Set Z}
    (h : HasCanonicalRamseyArrow C A B) (c : C → κ) :
    (∃ (A' : Set X) (hAC : A' ⊆ C),
      IsIsometricCopy A A' ∧ ∃ col, ∀ x (hx : x ∈ A'), c ⟨x, hAC hx⟩ = col) ∨
    (∃ (B' : Set X) (hBC : B' ⊆ C), IsIsometricCopy B B' ∧
      ∀ x (hx : x ∈ B') y (hy : y ∈ B'), c ⟨x, hBC hx⟩ = c ⟨y, hBC hy⟩ → x = y) := by
  classical
  by_cases hne : Nonempty κ
  · obtain ⟨k₀⟩ := hne
    let repCol : Set.range c → C := fun y ↦ Classical.choose y.property
    let c' : C → Option C := fun x ↦ some (repCol ⟨c x, x, rfl⟩)
    have hc'_iff : ∀ x y : C, c' x = c' y ↔ c x = c y := fun x y ↦ by
      refine ⟨fun hxy ↦ ?_, fun hxy ↦ congrArg (fun k ↦ some (repCol k)) (Subtype.ext hxy)⟩
      have hx : c (repCol ⟨c x, x, rfl⟩) = c x := Classical.choose_spec (⟨x, rfl⟩ : ∃ z, c z = c x)
      have hy : c (repCol ⟨c y, y, rfl⟩) = c y := Classical.choose_spec (⟨y, rfl⟩ : ∃ z, c z = c y)
      rw [← hx, ← hy, congrArg c (Option.some.inj hxy)]
    rcases h (Option C) c' with ⟨A', hAC, hiso, _, hcol⟩ | ⟨B', hBC, hiso, hinj⟩
    · by_cases hAne : A'.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hAne
        exact Or.inl ⟨A', hAC, hiso, c ⟨x₀, hAC hx₀⟩, fun x hx ↦
          (hc'_iff ⟨x, hAC hx⟩ ⟨x₀, hAC hx₀⟩).mp
            ((hcol ⟨x, hAC hx⟩ hx).trans (hcol ⟨x₀, hAC hx₀⟩ hx₀).symm)⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hAne; subst hAne
        exact Or.inl ⟨∅, hAC, hiso, k₀, fun _ hx ↦ hx.elim⟩
    · exact Or.inr ⟨B', hBC, hiso, fun x hx y hy hxy ↦
        congrArg Subtype.val (hinj hx hy ((hc'_iff ⟨x, hBC hx⟩ ⟨y, hBC hy⟩).mpr hxy))⟩
  · have hC_empty : IsEmpty C := ⟨fun x ↦ hne ⟨c x⟩⟩
    rcases h PEmpty.{u + 1} (fun x ↦ isEmptyElim x) with ⟨_, _, _, col, _⟩ | ⟨B', hBC, hiso, _⟩
    · exact col.elim
    · exact Or.inr ⟨B', hBC, hiso, fun x hx _ _ _ ↦ (hC_empty.false ⟨x, hBC hx⟩).elim⟩

/-- Ambient-coloring characterization of `HasCanonicalRamseyArrow Set.univ A B`. -/
theorem hasCanonicalRamseyArrow_univ_iff {A : Set Y} {B : Set Z} :
    HasCanonicalRamseyArrow (Set.univ : Set X) A B ↔
      ∀ (κ : Type u) (c : X → κ),
        (∃ A' : Set X, IsIsometricCopy A A' ∧ IsMonoSet c A') ∨
        (∃ B' : Set X, IsIsometricCopy B B' ∧ IsRainbowSet c B') := by
  rw [hasCanonicalRamseyArrow_iff]
  exact ⟨fun h κ c ↦ (h κ (fun x ↦ c x.val)).imp
      (fun ⟨A', _, hi, col, hc⟩ ↦ ⟨A', hi, col, hc⟩)
      (fun ⟨B', _, hi, hj⟩ ↦ ⟨B', hi, fun x hx y hy hxy ↦ hj x hx y hy hxy⟩),
   fun h κ c ↦ (h κ (fun x ↦ c ⟨x, Set.mem_univ x⟩)).imp
      (fun ⟨A', hi, col, hc⟩ ↦ ⟨A', Set.subset_univ _, hi, col, hc⟩)
      (fun ⟨B', hi, hj⟩ ↦ ⟨B', Set.subset_univ _, hi, fun _ hx _ hy hxy ↦ hj hx hy hxy⟩)⟩

/-- Universe-polymorphic elimination of `HasCanonicalRamseyArrow Set.univ A B` onto `X → κ`. -/
theorem HasCanonicalRamseyArrow.univ_elim {κ : Type*} {A : Set Y} {B : Set Z}
    (h : HasCanonicalRamseyArrow (Set.univ : Set X) A B) (c : X → κ) :
    (∃ A' : Set X, IsIsometricCopy A A' ∧ IsMonoSet c A') ∨
    (∃ B' : Set X, IsIsometricCopy B B' ∧ IsRainbowSet c B') :=
  (h.elim (fun x ↦ c x.val)).imp (fun ⟨A', _, hi, col, hc⟩ ↦ ⟨A', hi, col, hc⟩)
    (fun ⟨B', _, hi, hj⟩ ↦ ⟨B', hi, fun x hx y hy hxy ↦ hj x hx y hy hxy⟩)

/-- `HasCanonicalRamseyArrow` is monotone in `C`. -/
theorem HasCanonicalRamseyArrow.mono_left {C₁ C₂ : Set X} {A : Set Y} {B : Set Z}
    (hC : C₁ ⊆ C₂) (h : HasCanonicalRamseyArrow C₁ A B) : HasCanonicalRamseyArrow C₂ A B :=
  fun κ c ↦ (h κ (fun x ↦ c ⟨x.val, hC x.property⟩)).imp
    (fun ⟨A', hAC₁, hi, col, hc⟩ ↦ ⟨A', hAC₁.trans hC, hi, col, fun x hx ↦
      hc ⟨x.val, hAC₁ hx⟩ hx⟩)
    (fun ⟨B', hBC₁, hi, hj⟩ ↦ ⟨B', hBC₁.trans hC, hi, fun x hx y hy hxy ↦ by
      have heq : (⟨x.val, hBC₁ hx⟩ : C₁) = ⟨y.val, hBC₁ hy⟩ :=
        hj (show (⟨x.val, hBC₁ hx⟩ : C₁) ∈ Subtype.val ⁻¹' B' from hx)
          (show (⟨y.val, hBC₁ hy⟩ : C₁) ∈ Subtype.val ⁻¹' B' from hy) hxy
      exact Subtype.ext (congrArg (Subtype.val : C₁ → X) heq)⟩)
end ThreeSpace

section CanonicalTwo
variable {X : Type u} {Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Symmetric canonical Ramsey arrow `C →_MR A`. -/
@[expose] def HasCanonicalRamsey (C : Set X) (A : Set Y) : Prop :=
  HasCanonicalRamseyArrow C A A

/-- Definitional unfolding of `Metric.HasCanonicalRamsey`. -/
theorem hasCanonicalRamsey_def (C : Set X) (A : Set Y) :
    HasCanonicalRamsey C A = HasCanonicalRamseyArrow C A A := rfl

/-- Equivalence unfolding of `Metric.HasCanonicalRamsey`. -/
@[simp, grind =] theorem hasCanonicalRamsey_iff {C : Set X} {A : Set Y} :
    HasCanonicalRamsey C A ↔ HasCanonicalRamseyArrow C A A := Iff.rfl

/-- Every canonical Ramsey arrow implies `HasBoundedCanonicalRamsey` for all `r`. -/
theorem HasCanonicalRamsey.hasBoundedCanonicalRamsey {C : Set X} {A : Set Y}
    (h : HasCanonicalRamsey C A) (r : ℕ) : HasBoundedCanonicalRamsey C A r :=
  fun c ↦ (hasBoundedCanonicalRamsey_iff.mpr fun c' ↦
    (hasCanonicalRamsey_iff.mp h).elim c') c

/-- On a finite host set `C`, `HasRamseyArrow C A C.ncard` implies `HasCanonicalRamsey C A`. -/
theorem HasCanonicalRamsey.of_ramseyArrow {C : Set X} {A : Set Y} (hfin : C.Finite)
    (h : HasRamseyArrow C A C.ncard) : HasCanonicalRamsey C A := by
  classical
  rw [hasCanonicalRamsey_iff]
  intro κ c
  by_cases hCne : C.Nonempty
  · let fs : Finset X := hfin.toFinset
    let cols : Finset κ := fs.attach.image (fun x ↦ c ⟨x.val, hfin.mem_toFinset.mp x.property⟩)
    have hle : cols.card ≤ C.ncard :=
      Finset.card_image_le.trans
        (Finset.card_attach.le.trans (Set.ncard_eq_toFinset_card C hfin).symm.le)
    let ι : cols → Fin C.ncard := Fin.castLE hle ∘ cols.equivFin
    have hι : Function.Injective ι := (Fin.castLE_injective hle).comp cols.equivFin.injective
    obtain ⟨A', hAC, hiso, _, hcol'⟩ := h (fun x ↦ ι ⟨c x, Finset.mem_image.mpr
      ⟨⟨x.val, hfin.mem_toFinset.mpr x.property⟩, Finset.mem_attach fs _, rfl⟩⟩)
    by_cases hAne : A'.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hAne
      exact Or.inl ⟨A', hAC, hiso, c ⟨x₀, hAC hx₀⟩, fun x hx ↦
        congrArg Subtype.val
          (hι ((hcol' x hx).trans (hcol' ⟨x₀, hAC hx₀⟩ hx₀).symm))⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hAne; subst hAne; obtain ⟨y₀, hy₀⟩ := hCne
      exact Or.inl ⟨∅, hAC, hiso, c ⟨y₀, hy₀⟩, fun _ hx ↦ hx.elim⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hCne; subst hCne; simp only [Set.ncard_empty] at h
    obtain ⟨_, _, _, col, _⟩ := h (fun x ↦ x.property.elim); exact Fin.elim0 col
end CanonicalTwo

/-- `HasRamseyArrow` transfers along isometric copies on the left. -/
theorem HasRamseyArrow.of_isIsometricCopy_left {X₁ X₂ Y : Type*} [PseudoMetricSpace X₁]
    [PseudoMetricSpace X₂] [PseudoMetricSpace Y] {C₁ : Set X₁} {C₂ : Set X₂} {A : Set Y}
    {r : ℕ} (hC : IsIsometricCopy C₁ C₂) (h : HasRamseyArrow C₁ A r) :
    HasRamseyArrow C₂ A r := by
  obtain ⟨e, he⟩ := hC; intro c
  obtain ⟨A', hAC₁, hi, col, hc⟩ := h (fun x ↦ c (e x))
  obtain ⟨hsub, hcopy⟩ := transport_subset_of_areCongruent he hAC₁
  refine ⟨_, hsub, hi.trans hcopy, col, ?_⟩
  rintro ⟨z, hz⟩ ⟨_, ⟨x, hx, rfl⟩, hzx⟩
  have hEq : (⟨z, hz⟩ : C₂) = e x := Subtype.ext hzx.symm
  rw [hEq]; exact hc x hx

/-- `HasRamseyArrow` transfers forward along an isometry with `f '' C₁ ⊆ C₂`. -/
theorem HasRamseyArrow.of_isometry {X₁ X₂ Y : Type*} [MetricSpace X₁] [PseudoMetricSpace X₂]
    [PseudoMetricSpace Y] {C₁ : Set X₁} {C₂ : Set X₂} {A : Set Y} {r : ℕ} {f : X₁ → X₂}
    (hf : Isometry f) (hfC : f '' C₁ ⊆ C₂) (h : HasRamseyArrow C₁ A r) :
    HasRamseyArrow C₂ A r :=
  (h.of_isIsometricCopy_left (hf.isIsometricCopy_image C₁)).mono_left hfC

/-- `HasRamseyArrow` transfers along isometric copies of the target configuration `A`. -/
theorem HasRamseyArrow.of_isIsometricCopy_right {X Y₁ Y₂ : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂] {C : Set X} {A₁ : Set Y₁} {A₂ : Set Y₂}
    {r : ℕ} (hA : IsIsometricCopy A₁ A₂) (h : HasRamseyArrow C A₁ r) :
    HasRamseyArrow C A₂ r := fun c ↦
  let ⟨A', hAC, hi, col, hc⟩ := h c; ⟨A', hAC, hA.symm.trans hi, col, hc⟩

/-- `HasCanonicalRamseyArrow` transfers along isometric copies on the left. -/
theorem HasCanonicalRamseyArrow.of_isIsometricCopy_left {X₁ : Type u} {X₂ Y Z : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {C₁ : Set X₁} {C₂ : Set X₂} {A : Set Y} {B : Set Z}
    (hC : IsIsometricCopy C₁ C₂) (h : HasCanonicalRamseyArrow C₁ A B) :
    HasCanonicalRamseyArrow C₂ A B := by
  obtain ⟨e, he⟩ := hC; intro κ c
  rcases h.elim (fun x ↦ c (e x)) with ⟨A', hAC₁, hi, col, hc⟩ | ⟨B', hBC₁, hi, hj⟩
  · obtain ⟨hsub, hcopy⟩ := transport_subset_of_areCongruent he hAC₁
    refine Or.inl ⟨_, hsub, hi.trans hcopy, col, ?_⟩
    rintro ⟨z, hz⟩ ⟨_, ⟨x, hx, rfl⟩, hzx⟩
    have hEq : (⟨z, hz⟩ : C₂) = e x := Subtype.ext hzx.symm
    rw [hEq]; exact hc x.val hx
  · obtain ⟨hsub, hcopy⟩ := transport_subset_of_areCongruent he hBC₁
    refine Or.inr ⟨_, hsub, hi.trans hcopy, ?_⟩
    rintro ⟨z₁, hz₁⟩ ⟨_, ⟨x₁, hx₁, rfl⟩, hzx₁⟩ ⟨z₂, hz₂⟩ ⟨_, ⟨x₂, hx₂, rfl⟩, hzx₂⟩ hxy
    have hEq₁ : (⟨z₁, hz₁⟩ : C₂) = e x₁ := Subtype.ext hzx₁.symm
    have hEq₂ : (⟨z₂, hz₂⟩ : C₂) = e x₂ := Subtype.ext hzx₂.symm
    rw [hEq₁, hEq₂] at hxy ⊢
    exact congrArg e (Subtype.ext (hj x₁.val hx₁ x₂.val hx₂ hxy))

/-- `HasCanonicalRamseyArrow` transfers forward along an isometry with `f '' C₁ ⊆ C₂`. -/
theorem HasCanonicalRamseyArrow.of_isometry {X₁ : Type u} {X₂ Y Z : Type*} [MetricSpace X₁]
    [PseudoMetricSpace X₂] [PseudoMetricSpace Y] [PseudoMetricSpace Z] {C₁ : Set X₁}
    {C₂ : Set X₂} {A : Set Y} {B : Set Z} {f : X₁ → X₂} (hf : Isometry f) (hfC : f '' C₁ ⊆ C₂)
    (h : HasCanonicalRamseyArrow C₁ A B) : HasCanonicalRamseyArrow C₂ A B :=
  (h.of_isIsometricCopy_left (hf.isIsometricCopy_image C₁)).mono_left hfC

/-- `HasCanonicalRamseyArrow` transfers along isometric copies of `A` and `B`. -/
theorem HasCanonicalRamseyArrow.of_isIsometricCopy_right {X : Type u} {Y₁ Y₂ Z₁ Z₂ : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂]
    [PseudoMetricSpace Z₁] [PseudoMetricSpace Z₂] {C : Set X} {A₁ : Set Y₁} {A₂ : Set Y₂}
    {B₁ : Set Z₁} {B₂ : Set Z₂} (hA : IsIsometricCopy A₁ A₂) (hB : IsIsometricCopy B₁ B₂)
    (h : HasCanonicalRamseyArrow C A₁ B₁) : HasCanonicalRamseyArrow C A₂ B₂ := fun κ c ↦
  (h κ c).imp (fun ⟨A', hAC, hi, col, hc⟩ ↦ ⟨A', hAC, hA.symm.trans hi, col, hc⟩)
    (fun ⟨B', hBC, hi, hj⟩ ↦ ⟨B', hBC, hB.symm.trans hi, hj⟩)

/-- `HasBoundedCanonicalRamsey` transfers forward along an isometry with `f '' C₁ ⊆ C₂`. -/
theorem HasBoundedCanonicalRamsey.of_isometry {X₁ X₂ Y : Type*} [MetricSpace X₁]
    [PseudoMetricSpace X₂] [PseudoMetricSpace Y] {C₁ : Set X₁} {C₂ : Set X₂} {A : Set Y}
    {r : ℕ} {f : X₁ → X₂} (hf : Isometry f) (hfC : f '' C₁ ⊆ C₂)
    (h : HasBoundedCanonicalRamsey C₁ A r) : HasBoundedCanonicalRamsey C₂ A r := fun c ↦
  (h (fun x ↦ c ⟨f x.val, hfC ⟨x.val, x.property, rfl⟩⟩)).imp
    (fun ⟨A', hAC₁, hi, col, hc⟩ ↦ ⟨f '' A', (Set.image_mono hAC₁).trans hfC,
      hi.trans (hf.isIsometricCopy_image A'), col, by
        rintro ⟨z, hz⟩ ⟨x, hx, hzx⟩
        have hEq : (⟨z, hz⟩ : C₂) = ⟨f x, hfC ⟨x, hAC₁ hx, rfl⟩⟩ := Subtype.ext hzx.symm
        rw [hEq]; exact hc ⟨x, hAC₁ hx⟩ hx⟩)
    (fun ⟨A', hAC₁, hi, hj⟩ ↦ ⟨f '' A', (Set.image_mono hAC₁).trans hfC,
      hi.trans (hf.isIsometricCopy_image A'), by
        rintro ⟨z₁, hz₁⟩ ⟨x, hx, hzx⟩ ⟨z₂, hz₂⟩ ⟨y, hy, hzy⟩ hxy
        have hEq₁ : (⟨z₁, hz₁⟩ : C₂) = ⟨f x, hfC ⟨x, hAC₁ hx, rfl⟩⟩ := Subtype.ext hzx.symm
        have hEq₂ : (⟨z₂, hz₂⟩ : C₂) = ⟨f y, hfC ⟨y, hAC₁ hy, rfl⟩⟩ := Subtype.ext hzy.symm
        rw [hEq₁, hEq₂] at hxy ⊢
        have hxy' : (⟨x, hAC₁ hx⟩ : C₁) = ⟨y, hAC₁ hy⟩ := hj hx hy hxy
        exact Subtype.ext (congrArg f (congrArg (Subtype.val : C₁ → X₁) hxy'))⟩)
end RamseyArrows
end Metric

/-! ### Euclidean Embeddings, Hypercubes $I^m(a)$, and Regular Simplices $S_m(a)$ -/

namespace EuclideanSpace

section DimensionAndProduct
/-- Isometric linear embedding `ℝ^m →ₗᵢ[ℝ] ℝ^n` for `m ≤ n` by zero-padding coordinates `≥ m`. -/
@[expose] noncomputable def castLE {m n : ℕ} (h : m ≤ n) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  padLinearIsometry h

/-- Coordinate evaluation of `EuclideanSpace.castLE`. -/
theorem castLE_apply {m n : ℕ} (h : m ≤ n) (x : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    castLE h x j = if hj : (j : ℕ) < m then x ⟨j, hj⟩ else 0 :=
  padLinearIsometry_apply h x j

/-- Coordinate evaluation of `EuclideanSpace.castLE` on indices `< m`. -/
@[simp, grind =] theorem castLE_apply_castLE {m n : ℕ} (h : m ≤ n)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) : castLE h x (Fin.castLE h i) = x i := by
  simp [castLE_apply, i.isLt]

/-- Coordinate evaluation of `EuclideanSpace.castLE` on indices `≥ m`. -/
@[simp, grind =] theorem castLE_apply_ge {m n : ℕ} (h : m ≤ n) (x : EuclideanSpace ℝ (Fin m))
    {j : Fin n} (hj : m ≤ (j : ℕ)) : castLE h x j = 0 := by
  rw [castLE_apply]; split_ifs with hlt
  · exact absurd hlt (not_lt_of_ge hj)
  · rfl

/-- Dimension monotonicity for `Metric.HasRamseyArrow` on `EuclideanSpace ℝ (Fin _)`. -/
theorem HasRamseyArrow.mono_dim {m n r : ℕ} {Y : Type*} [PseudoMetricSpace Y] {A : Set Y}
    (hmn : m ≤ n) (h : Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin m))) A r) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r :=
  Metric.hasRamseyArrow_univ_euclidean_iff.mpr
    ((Metric.hasRamseyArrow_univ_euclidean_iff.mp h).mono_dim hmn)

/-- Dimension monotonicity for `Metric.HasCanonicalRamseyArrow` on `EuclideanSpace ℝ (Fin _)`. -/
theorem HasCanonicalRamseyArrow.mono_dim {m n : ℕ} {Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {A : Set Y} {B : Set Z} (hmn : m ≤ n)
    (h : Metric.HasCanonicalRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin m))) A B) :
    Metric.HasCanonicalRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A B :=
  h.of_isometry (castLE hmn).isometry (Set.subset_univ _)

/-- Dimension monotonicity for `Metric.HasBoundedCanonicalRamsey` on `EuclideanSpace ℝ (Fin _)`. -/
theorem HasBoundedCanonicalRamsey.mono_dim {m n r : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {A : Set Y} (hmn : m ≤ n)
    (h : Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin m))) A r) :
    Metric.HasBoundedCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n))) A r :=
  Metric.hasBoundedCanonicalRamsey_univ_euclidean_iff.mpr
    ((Metric.hasBoundedCanonicalRamsey_univ_euclidean_iff.mp h).mono_dim hmn)

/-- Concatenation of `x ∈ ℝ^{m₁}` and `y ∈ ℝ^{m₂}` into `ℝ^{m₁ + m₂}`. -/
@[expose] noncomputable def append {m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin m₁))
    (y : EuclideanSpace ℝ (Fin m₂)) : EuclideanSpace ℝ (Fin (m₁ + m₂)) :=
  concat x y

/-- Definitional unfolding of `EuclideanSpace.append`. -/
theorem append_def {m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin m₁))
    (y : EuclideanSpace ℝ (Fin m₂)) :
    append x y = WithLp.toLp 2 (Fin.append (WithLp.ofLp x) (WithLp.ofLp y)) := rfl

/-- Evaluation of `EuclideanSpace.append` on the left block `Fin.castAdd`. -/
@[simp, grind =] theorem append_castAdd {m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin m₁))
    (y : EuclideanSpace ℝ (Fin m₂)) (i : Fin m₁) :
    append x y (Fin.castAdd m₂ i) = x i := concat_apply_castAdd x y i

/-- Evaluation of `EuclideanSpace.append` on the right block `Fin.natAdd`. -/
@[simp, grind =] theorem append_natAdd {m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin m₁))
    (y : EuclideanSpace ℝ (Fin m₂)) (j : Fin m₂) :
    append x y (Fin.natAdd m₁ j) = y j := concat_apply_natAdd x y j

/-- Subtraction commutes with `EuclideanSpace.append`. -/
theorem append_sub {m₁ m₂ : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m₁))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m₂)) :
    append x₁ y₁ - append x₂ y₂ = append (x₁ - x₂) (y₁ - y₂) :=
  (concat_sub x₁ x₂ y₁ y₂).symm

/-- Squared Euclidean distance splits additively across `EuclideanSpace.append`. -/
theorem dist_append_sq {m₁ m₂ : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m₁))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m₂)) :
    dist (append x₁ y₁) (append x₂ y₂) ^ 2 = dist x₁ x₂ ^ 2 + dist y₁ y₂ ^ 2 :=
  dist_concat_sq x₁ x₂ y₁ y₂

/-- Cartesian product of `A ⊆ ℝ^{m₁}` and `B ⊆ ℝ^{m₂}` embedded into `ℝ^{m₁ + m₂}`. -/
@[expose] noncomputable def prodSet {m₁ m₂ : ℕ} (A : Set (EuclideanSpace ℝ (Fin m₁)))
    (B : Set (EuclideanSpace ℝ (Fin m₂))) : Set (EuclideanSpace ℝ (Fin (m₁ + m₂))) :=
  Set.euclideanProd A B

/-- Definitional unfolding of `EuclideanSpace.prodSet`. -/
theorem prodSet_def {m₁ m₂ : ℕ} (A : Set (EuclideanSpace ℝ (Fin m₁)))
    (B : Set (EuclideanSpace ℝ (Fin m₂))) : prodSet A B = Set.image2 append A B := rfl

/-- Membership characterization for `EuclideanSpace.prodSet`. -/
@[simp, grind =] theorem mem_prodSet_iff {m₁ m₂ : ℕ} {A : Set (EuclideanSpace ℝ (Fin m₁))}
    {B : Set (EuclideanSpace ℝ (Fin m₂))} {z : EuclideanSpace ℝ (Fin (m₁ + m₂))} :
    z ∈ prodSet A B ↔
      (WithLp.toLp 2 (fun i ↦ z (Fin.castAdd m₂ i))) ∈ A ∧
        (WithLp.toLp 2 (fun j ↦ z (Fin.natAdd m₁ j))) ∈ B := by
  rw [prodSet, Set.mem_euclideanProd]
  refine ⟨?_, fun ⟨hx, hy⟩ ↦ ⟨_, hx, _, hy, by ext k; cases k using Fin.addCases <;> simp⟩⟩
  rintro ⟨x, hx, y, hy, rfl⟩
  rw [show WithLp.toLp 2 (fun i ↦ concat x y (Fin.castAdd m₂ i)) = x from by ext i; simp,
    show WithLp.toLp 2 (fun j ↦ concat x y (Fin.natAdd m₁ j)) = y from by ext j; simp]
  exact ⟨hx, hy⟩

/-- Isometric copies are preserved under `EuclideanSpace.prodSet`. -/
theorem isIsometricCopy_prodSet {m₁ m₂ n₁ n₂ : ℕ}
    {A₁ : Set (EuclideanSpace ℝ (Fin m₁))} {A₁' : Set (EuclideanSpace ℝ (Fin n₁))}
    {A₂ : Set (EuclideanSpace ℝ (Fin m₂))} {A₂' : Set (EuclideanSpace ℝ (Fin n₂))}
    (h₁ : Metric.IsIsometricCopy A₁ A₁') (h₂ : Metric.IsIsometricCopy A₂ A₂') :
    Metric.IsIsometricCopy (prodSet A₁ A₂) (prodSet A₁' A₂') :=
  Set.AreCongruent.euclideanProd h₁ h₂
end DimensionAndProduct

section HypercubesAndSimplices
/-- The `m`-dimensional hypercube `I^m(a)` in `EuclideanSpace ℝ (Fin m)` (`√a` sidelength). -/
@[expose] noncomputable def hypercubeSet (m : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i : Fin m, x i = 0 ∨ x i = Real.sqrt a}

/-- Definitional unfolding of `EuclideanSpace.hypercubeSet`. -/
theorem hypercubeSet_def (m : ℕ) (a : ℝ) :
    hypercubeSet m a = {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i = 0 ∨ x i = Real.sqrt a} :=
  rfl

/-- Membership characterization for `EuclideanSpace.hypercubeSet`. -/
@[simp, grind =] theorem mem_hypercubeSet_iff {m : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ hypercubeSet m a ↔ ∀ i : Fin m, x i = 0 ∨ x i = Real.sqrt a := Iff.rfl

/-- The `m`-vertex regular simplex `S_m(a)` in `EuclideanSpace ℝ (Fin m)` (`√a` sidelength),
defined via `EuclideanSpace.regularSimplexCoord`. -/
@[expose] noncomputable def simplexSet (m : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  by classical exact if 0 < a then regularSimplexCoord m (Real.sqrt a) else ∅

/-- For `0 < a`, `simplexSet m a` coincides with `regularSimplexCoord m (Real.sqrt a)`. -/
theorem simplexSet_eq_regularSimplexCoord (m : ℕ) {a : ℝ} (ha : 0 < a) :
    simplexSet m a = regularSimplexCoord m (Real.sqrt a) := by
  classical
  rw [simplexSet, ite_eq_left_iff]
  exact fun h ↦ absurd ha h

/-- For `a ≤ 0`, `simplexSet m a` is empty. -/
theorem simplexSet_eq_empty_of_nonpos (m : ℕ) {a : ℝ} (ha : a ≤ 0) : simplexSet m a = ∅ := by
  classical
  rw [simplexSet, ite_eq_right_iff]
  exact fun h ↦ absurd ha (not_le.mpr h)

/-- For `0 < a`, `simplexSet m a` is the range of `√(a / 2) • e_i`. -/
theorem simplexSet_eq_range (m : ℕ) {a : ℝ} (ha : 0 < a) :
    simplexSet m a =
      Set.range (fun i : Fin m ↦ Real.sqrt (a / 2) • EuclideanSpace.single i (1 : ℝ)) := by
  rw [simplexSet_eq_regularSimplexCoord m ha, regularSimplexCoord_def]
  congr 1; funext i; ext j
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero]
  split_ifs with hij
  · rw [← Real.sqrt_div ha.le 2]
  · rfl

/-- Membership characterization for `EuclideanSpace.simplexSet`. -/
@[simp, grind =] theorem mem_simplexSet_iff {m : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ simplexSet m a ↔ (∀ i : Fin m, x i = 0 ∨ x i = Real.sqrt (a / 2)) ∧
      (∑ i : Fin m, if x i = 0 then (0 : ℕ) else 1) = 1 := by
  classical
  by_cases ha : 0 < a
  · have hsqrt : Real.sqrt (a / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [simplexSet_eq_range m ha, Set.mem_range]; constructor
    · rintro ⟨i, rfl⟩; refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        split_ifs
        · right; simp
        · left; simp
      · have hterm : ∀ j : Fin m,
            (if (Real.sqrt (a / 2) • EuclideanSpace.single i (1 : ℝ)) j = 0 then (0 : ℕ) else 1) =
              if j = i then 1 else 0 := fun j ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte, mul_one]; split_ifs with h0
            · exact absurd h0 hsqrt
            · rfl
          · simp only [hji, ↓reduceIte, mul_zero]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · rintro ⟨hxcoord, hxsum⟩
      have hex : ∃ i : Fin m, x i ≠ 0 := by
        by_contra hnone; push Not at hnone
        have h0 : (∑ i : Fin m, if x i = 0 then (0 : ℕ) else 1) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            split_ifs with h
            · rfl
            · exact absurd (hnone i) h
        omega
      obtain ⟨i, hi⟩ := hex
      have huniq : ∀ j : Fin m, j ≠ i → x j = 0 := fun j hji ↦ by
        by_contra hjn
        have hge : 2 ≤ ∑ k : Fin m, if x k = 0 then (0 : ℕ) else 1 :=
          calc 2 = ∑ k ∈ ({i, j} : Finset (Fin m)), if x k = 0 then (0 : ℕ) else 1 := by
                rw [Finset.sum_pair hji.symm]; simp [hi, hjn]
            _ ≤ ∑ k : Fin m, if x k = 0 then (0 : ℕ) else 1 :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
      refine ⟨i, ?_⟩; ext j; simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, mul_one]; exact ((hxcoord j).resolve_left hi).symm
      · simp only [hji, ↓reduceIte, mul_zero]; exact (huniq j hji).symm
  · rw [simplexSet_eq_empty_of_nonpos m (not_lt.mp ha)]
    simp only [Set.mem_empty_iff_false, false_iff]
    rintro ⟨hx, hsum⟩
    have hsqrt : Real.sqrt (a / 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    have h0 : (∑ i : Fin m, if x i = 0 then (0 : ℕ) else 1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h
        · rfl
        · exact absurd (by simpa [hsqrt] using hx i) h
    omega

/-- Definitional unfolding of `EuclideanSpace.simplexSet`. -/
theorem simplexSet_def (m : ℕ) (a : ℝ) :
    simplexSet m a = {x : EuclideanSpace ℝ (Fin m) |
      (∀ i : Fin m, x i = 0 ∨ x i = Real.sqrt (a / 2)) ∧
        (∑ i : Fin m, if x i = 0 then (0 : ℕ) else 1) = 1} :=
  Set.ext fun _ ↦ mem_simplexSet_iff

/-- Inclusion $S_m(2) \subseteq I^m(1)$ inside `EuclideanSpace ℝ (Fin m)`. -/
theorem simplexSet_two_subset_hypercubeSet_one (m : ℕ) :
    simplexSet m 2 ⊆ hypercubeSet m 1 := fun _ hx ↦ by
  rw [mem_hypercubeSet_iff]; simpa using (mem_simplexSet_iff.mp hx).1

/-- Cartesian product equality
`prodSet (hypercubeSet m₁ a) (hypercubeSet m₂ a) = hypercubeSet (m₁ + m₂) a`. -/
theorem prodSet_hypercubeSet (m₁ m₂ : ℕ) (a : ℝ) :
    prodSet (hypercubeSet m₁ a) (hypercubeSet m₂ a) = hypercubeSet (m₁ + m₂) a := by
  ext z; simp only [mem_prodSet_iff, mem_hypercubeSet_iff]
  refine ⟨fun ⟨h1, h2⟩ k ↦ ?_, fun h ↦ ⟨fun i ↦ h _, fun j ↦ h _⟩⟩
  cases k using Fin.addCases with
  | left i => exact h1 i
  | right j => exact h2 j

/-- Embedded hypercube product `prodSet (hypercubeSet m₁ a) (hypercubeSet m₂ a)` is an isometric
copy of `hypercubeSet (m₁ + m₂) a`. -/
theorem isIsometricCopy_hypercubeSet_prod (m₁ m₂ : ℕ) (a : ℝ) :
    Metric.IsIsometricCopy (prodSet (hypercubeSet m₁ a) (hypercubeSet m₂ a))
      (hypercubeSet (m₁ + m₂) a) := by
  rw [prodSet_hypercubeSet]; exact Metric.IsIsometricCopy.refl _

/-- Every hypercube `I^m(a)` is the range of `{0, √a}`-valued Boolean vectors. -/
theorem hypercubeSet_eq_range (m : ℕ) (a : ℝ) :
    hypercubeSet m a =
      Set.range (fun b : Fin m → Bool ↦
        WithLp.toLp 2 (fun i ↦ if b i then Real.sqrt a else 0)) := by
  classical
  ext x; simp only [mem_hypercubeSet_iff, Set.mem_range]
  refine ⟨fun hx ↦ ⟨fun i ↦ decide (x i = Real.sqrt a), ?_⟩, fun ⟨b, hb⟩ i ↦ ?_⟩
  · ext i; by_cases hxi : x i = Real.sqrt a <;> simp [hxi, (hx i).resolve_right]
  · rw [← hb]; cases hb_i : b i
    · left; simp [hb_i]
    · right; simp [hb_i]

/-- Every hypercube `I^m(a)` is finite. -/
theorem hypercubeSet_finite (m : ℕ) (a : ℝ) : (hypercubeSet m a).Finite := by
  rw [hypercubeSet_eq_range]; exact Set.finite_range _

/-- For `0 < a`, the hypercube `I^m(a)` has cardinality `2 ^ m`. -/
theorem hypercubeSet_card (m : ℕ) {a : ℝ} (ha : 0 < a) : Nat.card (hypercubeSet m a) = 2 ^ m := by
  have hsqrt : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  let f : (Fin m → Bool) → EuclideanSpace ℝ (Fin m) :=
    fun b ↦ WithLp.toLp 2 (fun i ↦ if b i then Real.sqrt a else 0)
  have hf_inj : Function.Injective f := fun b₁ b₂ h ↦ by
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) h
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all [f]
  rw [hypercubeSet_eq_range, Nat.card_congr (Equiv.ofInjective f hf_inj).symm, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]

/-- For `0 < a`, `(hypercubeSet m a).ncard = 2 ^ m`. -/
theorem hypercubeSet_ncard (m : ℕ) {a : ℝ} (ha : 0 < a) : (hypercubeSet m a).ncard = 2 ^ m := by
  rw [← Nat.card_coe_set_eq, hypercubeSet_card m ha]

/-- Every `simplexSet m a` is finite. -/
theorem simplexSet_finite (m : ℕ) (a : ℝ) : (simplexSet m a).Finite := by
  by_cases ha : 0 < a
  · rw [simplexSet_eq_regularSimplexCoord m ha]; exact finite_regularSimplexCoord m _
  · rw [simplexSet_eq_empty_of_nonpos m (not_lt.mp ha)]; exact Set.finite_empty

/-- For `0 < a`, the regular simplex `S_m(a)` has cardinality `m`. -/
theorem simplexSet_card_of_pos (m : ℕ) {a : ℝ} (ha : 0 < a) : Nat.card (simplexSet m a) = m := by
  rw [simplexSet_eq_regularSimplexCoord m ha, Nat.card_coe_set_eq,
    ncard_regularSimplexCoord (Real.sqrt_pos.mpr ha).ne']

/-- The regular simplex `S_m(2)` has cardinality `m`. -/
theorem simplexSet_card (m : ℕ) : Nat.card (simplexSet m 2) = m :=
  simplexSet_card_of_pos m (by norm_num)

/-- For `0 < a`, `(simplexSet m a).ncard = m`. -/
theorem simplexSet_ncard (m : ℕ) {a : ℝ} (ha : 0 < a) : (simplexSet m a).ncard = m := by
  rw [← Nat.card_coe_set_eq, simplexSet_card_of_pos m ha]

/-- Distinct points of `S_m(a)` (`0 ≤ a`) lie at distance `√a`. -/
theorem dist_eq_sqrt_of_mem_simplexSet {m : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {x y : EuclideanSpace ℝ (Fin m)} (hx : x ∈ simplexSet m a) (hy : y ∈ simplexSet m a)
    (hxy : x ≠ y) : dist x y = Real.sqrt a := by
  have ha_pos : 0 < a := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) ha, simplexSet_eq_empty_of_nonpos m le_rfl] at hx; exact hx
  rw [simplexSet_eq_regularSimplexCoord m ha_pos] at hx hy
  rcases hx with ⟨i, rfl⟩; rcases hy with ⟨j, rfl⟩
  exact dist_single_div_sqrt_two_of_nonneg (Real.sqrt_nonneg a) fun hij ↦ hxy (by subst hij; rfl)

/-- For `0 < a`, the 2-vertex regular simplex `S_2(a)` is an isometric copy of `I^1(a)`. -/
theorem isIsometricCopy_simplexSet_two_hypercubeSet_one {a : ℝ} (ha : 0 < a) :
    Metric.IsIsometricCopy (simplexSet 2 a) (hypercubeSet 1 a) := by
  have hS : (simplexSet 2 a).IsRegularSimplexConfig 1 (Real.sqrt a) := by
    rw [simplexSet_eq_regularSimplexCoord 2 ha]
    exact isRegularSimplexConfig_regularSimplexCoord 1 (Real.sqrt_pos.mpr ha)
  have hH : (hypercubeSet 1 a).IsRegularSimplexConfig 1 (Real.sqrt a) := by
    refine ⟨hypercubeSet_finite 1 a, by simpa using hypercubeSet_ncard 1 ha, fun x hx y hy hxy ↦ ?_⟩
    rw [mem_hypercubeSet_iff] at hx hy
    have h01 : x 0 ≠ y 0 := fun h0 ↦ hxy (by ext i; fin_cases i; exact h0)
    have hsq : dist x y ^ 2 = Real.sqrt a ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs]
      rcases hx 0 with hxi | hxi <;> rcases hy 0 with hyi | hyi
      · exact absurd (hxi.trans hyi.symm) h01
      · simp [hxi, hyi]
      · simp [hxi, hyi]
      · exact absurd (hxi.trans hyi.symm) h01
    exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg a)).mp hsq
  exact hS.areCongruent hH

/-- Every `simplexSet m a` is Euclidean Ramsey. -/
theorem isEuclideanRamsey_simplexSet (m : ℕ) (a : ℝ) :
    EuclideanSpace.IsEuclideanRamsey (simplexSet m a) := by
  by_cases ha : 0 < a
  · rw [simplexSet_eq_regularSimplexCoord m ha]
    exact isEuclideanRamsey_regularSimplexCoord m (Real.sqrt a)
  · rw [simplexSet_eq_empty_of_nonpos m (not_lt.mp ha)]
    exact isEuclideanRamsey_empty
end HypercubesAndSimplices

/-! ### Two-Color Euclidean Triangle Ramsey Theorems in $\mathbb{R}^3$ -/

section TwoColorTriangleRamsey
private lemma finThree_dist_sq_pts (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    dist (!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)) (!₂[b₀, b₁, b₂]) ^ 2 =
      (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; simp [Real.dist_eq, sq_abs]

private lemma finThree_dist_eq_of_sq {a₀ a₁ a₂ b₀ b₁ b₂ r : ℝ} (hr : 0 ≤ r)
    (h : (a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 = r ^ 2) :
    dist (!₂[a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)) (!₂[b₀, b₁, b₂]) = r :=
  (sq_eq_sq₀ dist_nonneg hr).mp ((finThree_dist_sq_pts a₀ a₁ a₂ b₀ b₁ b₂).trans h)

private lemma finThree_inner (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, mul_comm]

private lemma exists_isometry_map_pair {n : ℕ} {p₀ p₁ q₀ q₁ : EuclideanSpace ℝ (Fin n)}
    (hdist : dist p₀ p₁ = dist q₀ q₁) :
    ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Isometry f ∧ f p₀ = q₀ ∧ f p₁ = q₁ := by
  let u := p₁ - p₀; let v := q₁ - q₀; let w := u - v
  have huv : ‖u‖ = ‖v‖ := by simpa only [u, v, dist_eq_norm, norm_sub_rev] using hdist
  by_cases hw : w = 0
  · refine ⟨fun z ↦ (z - p₀) + q₀, Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm],
      by simp, ?_⟩
    change u + q₀ = q₁; rw [sub_eq_zero.mp hw]; simp [v]
  · have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun z ↦ z - (2 * inner ℝ z w / ‖w‖ ^ 2) • w
    have hH_iso : Isometry H := by
      refine Isometry.of_dist_eq fun x y ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      have hsub : H x - H y = (x - y) - (2 * inner ℝ (x - y) w / ‖w‖ ^ 2) • w := by
        simp only [H, inner_sub_left]; module
      rw [dist_eq_norm, dist_eq_norm, hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, real_inner_smul_right]
      have hcancel : -2 * (2 * inner ℝ (x - y) w / ‖w‖ ^ 2 * inner ℝ (x - y) w) +
          (2 * inner ℝ (x - y) w / ‖w‖ ^ 2) ^ 2 * ‖w‖ ^ 2 = 0 := by field_simp [hw2]; ring
      linarith
    have hHu : H u = v := by
      have hw_sq : ‖w‖ ^ 2 = 2 * inner ℝ u w := by
        have h1 : ‖w‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := by simp [w, norm_sub_sq_real]
        have h2 : inner ℝ u w = ‖u‖ ^ 2 - inner ℝ u v := by simp [w, inner_sub_right]
        linarith [congrArg (· ^ 2) huv]
      have hdiv : 2 * inner ℝ u w / ‖w‖ ^ 2 = 1 := by rw [← hw_sq, div_self hw2]
      simp only [H, hdiv, one_smul, w, sub_sub_cancel]
    refine ⟨fun z ↦ H (z - p₀) + q₀, ?_, by simp [H], ?_⟩
    · have hadd : Isometry (fun z : EuclideanSpace ℝ (Fin n) ↦ z + q₀) :=
        Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]
      have hsub : Isometry (fun z : EuclideanSpace ℝ (Fin n) ↦ z - p₀) :=
        Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]
      exact hadd.comp (hH_iso.comp hsub)
    · change H u + q₀ = q₁; rw [hHu]; simp [v]

private lemma constant_of_dist_eq_imp_color_eq {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    {κ : Type*} (c : EuclideanSpace ℝ (Fin n) → κ)
    (hconst : ∀ x y : EuclideanSpace ℝ (Fin n), dist x y = d → c x = c y) :
    ∀ x y : EuclideanSpace ℝ (Fin n), c x = c y := by
  have hstep : ∀ x y : EuclideanSpace ℝ (Fin n), 0 < dist x y → dist x y ≤ 2 * d → c x = c y := by
    intro x y hpos hle; set r := dist x y
    set h := Real.sqrt (d ^ 2 - (r / 2) ^ 2)
    have hh2 : h ^ 2 = d ^ 2 - (r / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := fun he ↦ Nat.zero_ne_one (congrArg Fin.val he)
    let e₀ := EuclideanSpace.single i₀ (1 : ℝ); let e₁ := EuclideanSpace.single i₁ (1 : ℝ)
    have hnorm2 : ∀ a b : ℝ, ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
      have hin : inner ℝ e₀ e₁ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left, hi01.symm]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, hin]; ring
    let p₀ : EuclideanSpace ℝ (Fin n) := 0; let q₀ : EuclideanSpace ℝ (Fin n) := r • e₀
    let m₀ : EuclideanSpace ℝ (Fin n) := (r / 2) • e₀ + h • e₁
    have hdpq : dist p₀ q₀ = dist x y := by
      rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hpos.le,
        PiLp.norm_single, norm_one, mul_one]
    have hdpm : dist p₀ m₀ = d := (sq_eq_sq₀ dist_nonneg hd.le).mp (by
      rw [dist_zero_left, hnorm2]; linarith [hh2])
    have hdqm : dist q₀ m₀ = d := (sq_eq_sq₀ dist_nonneg hd.le).mp (by
      rw [dist_eq_norm, show q₀ - m₀ = (r / 2) • e₀ + (-h) • e₁ from by simp [q₀, m₀]; module,
        hnorm2]; ring_nf; linarith [hh2])
    obtain ⟨Φ, hΦ_iso, hΦp, hΦq⟩ := exists_isometry_map_pair hdpq
    exact (hconst x (Φ m₀) (by rw [← hΦp, hΦ_iso.dist_eq, hdpm])).trans
      (hconst y (Φ m₀) (by rw [← hΦq, hΦ_iso.dist_eq, hdqm])).symm
  intro x y; by_cases hxy : x = y
  · subst hxy; rfl
  obtain ⟨k, hk⟩ := exists_nat_gt (dist x y / d)
  let pts : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ x + ((i : ℝ) / (k + 1 : ℝ)) • (y - x)
  have hpts_chain : ∀ i ≤ k + 1, c (pts i) = c x := fun i hi ↦ by
    induction i with
    | zero => simp [pts]
    | succ i ih =>
      have hstep_dist : dist (pts i) (pts (i + 1)) = dist x y / (k + 1 : ℝ) := by
        have hdiff : pts i - pts (i + 1) = (-(1 / ((k : ℝ) + 1))) • (y - x) := by
          simp only [pts, Nat.cast_add, Nat.cast_one]; module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by positivity), ← dist_eq_norm, dist_comm, one_div]; ring
      have hle_d : dist (pts i) (pts (i + 1)) ≤ 2 * d := by
        rw [hstep_dist]; have hlt : dist x y < (k : ℝ) * d := (div_lt_iff₀ hd).mp hk
        have h1 : dist x y / ((k : ℝ) + 1) ≤ d :=
          (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        linarith
      exact (hstep (pts i) (pts (i + 1))
        (by rw [hstep_dist]; exact div_pos (dist_pos.mpr hxy) (by positivity))
        hle_d).symm.trans (ih (Nat.le_of_succ_le hi))
  have hlast : pts (k + 1) = y := by simp [pts, div_self (by positivity : (k : ℝ) + 1 ≠ 0)]
  rw [← hlast]; exact (hpts_chain (k + 1) le_rfl).symm

private lemma two_of_three_share_finTwo {X : Type*} {c : X → Fin 2} {A B C D D' : X}
    (hDD' : c D ≠ c D') :
    (c A = c D ∧ c B = c D) ∨ (c A = c D ∧ c C = c D) ∨ (c B = c D ∧ c C = c D) ∨
    (c A = c D' ∧ c B = c D') ∨ (c A = c D' ∧ c C = c D') ∨ (c B = c D' ∧ c C = c D') := by
  generalize c D = d₀ at hDD' ⊢; generalize c D' = d₁ at hDD' ⊢
  generalize c A = a; generalize c B = b; generalize c C = c₀
  fin_cases d₀ <;> fin_cases d₁ <;> fin_cases a <;> fin_cases b <;> fin_cases c₀ <;> simp_all

private lemma color_eq_of_bipyramid {p₀ p₁ p₂ A₀ B₀ C₀ D₀ D₀' : EuclideanSpace ℝ (Fin 3)}
    (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp12 : p₁ ≠ p₂)
    (hAB : dist A₀ B₀ = dist p₀ p₁) (hAC : dist A₀ C₀ = dist p₀ p₂)
    (hBC : dist B₀ C₀ = dist p₁ p₂) (hDA : dist D₀ A₀ = dist p₁ p₂)
    (hDB : dist D₀ B₀ = dist p₀ p₂) (hDC : dist D₀ C₀ = dist p₀ p₁)
    (hD'A : dist D₀' A₀ = dist p₁ p₂) (hD'B : dist D₀' B₀ = dist p₀ p₂)
    (hD'C : dist D₀' C₀ = dist p₀ p₁) (col : EuclideanSpace ℝ (Fin 3) → Fin 2)
    (hnone : ∀ A' : Set (EuclideanSpace ℝ (Fin 3)),
      Metric.IsIsometricCopy {p₀, p₁, p₂} A' → ¬ Metric.IsMonoSet col A')
    {D D' : EuclideanSpace ℝ (Fin 3)} (hDD' : dist D D' = dist D₀ D₀') : col D = col D' := by
  by_contra hne
  obtain ⟨Φ, hΦ_iso, hΦ0, hΦ1⟩ := exists_isometry_map_pair hDD'.symm
  let A := Φ A₀; let B := Φ B₀; let C := Φ C₀
  have hc_contra : ∀ q₀ q₁ q₂ : EuclideanSpace ℝ (Fin 3),
      dist q₀ q₁ = dist p₀ p₁ → dist q₀ q₂ = dist p₀ p₂ → dist q₁ q₂ = dist p₁ p₂ →
      col q₀ = col q₁ → col q₀ = col q₂ → False := fun q₀ q₁ q₂ h01 h02 h12 hc1 hc2 ↦
    hnone {q₀, q₁, q₂}
      (Metric.isIsometricCopy_triple_of_dist_eq hp01 hp02 hp12 h01.symm h02.symm h12.symm)
      ⟨col q₀, fun z hz ↦ by
        rcases hz with rfl | rfl | rfl
        · rfl
        · exact hc1.symm
        · exact hc2.symm⟩
  have hAB' := (hΦ_iso.dist_eq A₀ B₀).trans hAB; have hAC' := (hΦ_iso.dist_eq A₀ C₀).trans hAC
  have hBC' := (hΦ_iso.dist_eq B₀ C₀).trans hBC
  have hDA' : dist D A = dist p₁ p₂ := by rw [← hΦ0, hΦ_iso.dist_eq, hDA]
  have hDB' : dist D B = dist p₀ p₂ := by rw [← hΦ0, hΦ_iso.dist_eq, hDB]
  have hDC' : dist D C = dist p₀ p₁ := by rw [← hΦ0, hΦ_iso.dist_eq, hDC]
  have hD'A' : dist D' A = dist p₁ p₂ := by rw [← hΦ1, hΦ_iso.dist_eq, hD'A]
  have hD'B' : dist D' B = dist p₀ p₂ := by rw [← hΦ1, hΦ_iso.dist_eq, hD'B]
  have hD'C' : dist D' C = dist p₀ p₁ := by rw [← hΦ1, hΦ_iso.dist_eq, hD'C]
  rcases two_of_three_share_finTwo hne with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hc_contra B A D (dist_comm B A ▸ hAB') (dist_comm B D ▸ hDB')
      (dist_comm A D ▸ hDA') (h2.trans h1.symm) h2
  · exact hc_contra C D A (dist_comm C D ▸ hDC') (dist_comm C A ▸ hAC') hDA' h2 (h2.trans h1.symm)
  · exact hc_contra D C B hDC' hDB' (dist_comm C B ▸ hBC') h2.symm h1.symm
  · exact hc_contra B A D' (dist_comm B A ▸ hAB') (dist_comm B D' ▸ hD'B')
      (dist_comm A D' ▸ hD'A') (h2.trans h1.symm) h2
  · exact hc_contra C D' A (dist_comm C D' ▸ hD'C') (dist_comm C A ▸ hAC')
      hD'A' h2 (h2.trans h1.symm)
  · exact hc_contra D' C B hD'C' hD'B' (dist_comm C B ▸ hBC') h2.symm h1.symm

private lemma isIsometricCopy_equilateralModel {s : ℝ} (hs : 0 < s)
    {u v w : EuclideanSpace ℝ (Fin 3)} (huv : dist u v = s) (huw : dist u w = s)
    (hvw : dist v w = s) :
    Metric.IsIsometricCopy
      ({!₂[(0 : ℝ), 0, 0], !₂[s, 0, 0], !₂[s / 2, Real.sqrt 3 * s / 2, 0]} :
        Set (EuclideanSpace ℝ (Fin 3))) ({u, v, w} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hd01 : dist (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[s, 0, 0] = s :=
    finThree_dist_eq_of_sq hs.le (by ring)
  have hd02 : dist (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))
      !₂[s / 2, Real.sqrt 3 * s / 2, 0] = s :=
    finThree_dist_eq_of_sq hs.le (by ring_nf; rw [h3]; ring)
  have hd12 : dist (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))
      !₂[s / 2, Real.sqrt 3 * s / 2, 0] = s :=
    finThree_dist_eq_of_sq hs.le (by ring_nf; rw [h3]; ring)
  exact Metric.isIsometricCopy_triple_of_dist_eq
    (fun h ↦ hs.ne' (by rw [← hd01, h, dist_self]))
    (fun h ↦ hs.ne' (by rw [← hd02, h, dist_self]))
    (fun h ↦ hs.ne' (by rw [← hd12, h, dist_self]))
    (hd01.trans huv.symm) (hd02.trans huw.symm) (hd12.trans hvw.symm)

/-- **Two-color Ramsey theorem for equilateral triangles in $\mathbb{R}^3$**: every 2-coloring of
`EuclideanSpace ℝ (Fin 3)` contains a monochromatic isometric copy of the equilateral triangle of
side length $s > 0$. -/
theorem equilateral_twoColorRamsey_finThree {s : ℝ} (hs : 0 < s) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
      { !₂[0, 0, 0], !₂[s, 0, 0], !₂[s / 2, Real.sqrt 3 * s / 2, 0] } 2 := by
  rw [Metric.hasRamseyArrow_univ_iff]; intro c; by_contra hnone; push Not at hnone
  let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[(0 : ℝ), 0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[s, 0, 0]
  let p₂ : EuclideanSpace ℝ (Fin 3) := !₂[s / 2, Real.sqrt 3 * s / 2, 0]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have h23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by positivity)
  have h73 : Real.sqrt (7 / 3) ^ 2 = 7 / 3 := Real.sq_sqrt (by positivity)
  have hinv3 : (Real.sqrt 3)⁻¹ ^ 2 = (3 : ℝ)⁻¹ := by rw [inv_pow, h3]
  have hp01 : dist p₀ p₁ = s := finThree_dist_eq_of_sq hs.le (by ring)
  have hp02 : dist p₀ p₂ = s := finThree_dist_eq_of_sq hs.le (by ring_nf; rw [h3]; ring)
  have hp12 : dist p₁ p₂ = s := finThree_dist_eq_of_sq hs.le (by ring_nf; rw [h3]; ring)
  let d : ℝ := 2 * Real.sqrt (2 / 3) * s; have hd_pos : 0 < d := by positivity
  have hcirc : ∀ x y z : ℝ, (x = s / Real.sqrt 3 ∧ y = 0) ∨
      (x = -s / (2 * Real.sqrt 3) ∧ (y = s / 2 ∨ y = -s / 2)) →
      (z = Real.sqrt (2 / 3) * s ∨ z = -(Real.sqrt (2 / 3) * s)) →
      dist (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3)) !₂[x, y, 0] = s := by
    rintro x y z (⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩) (rfl | rfl) <;>
      exact finThree_dist_eq_of_sq hs.le (by
        simp only [div_eq_mul_inv]; ring_nf; rw [hinv3, h23]; ring)
  have hAB : ∀ y : ℝ, (y = s / 2 ∨ y = -s / 2) → ∀ z : ℝ,
      dist (!₂[s / Real.sqrt 3, 0, z] : EuclideanSpace ℝ (Fin 3))
        !₂[-s / (2 * Real.sqrt 3), y, z] = s := fun y hy z ↦ by
    rcases hy with rfl | rfl <;> exact finThree_dist_eq_of_sq hs.le (by
      simp only [div_eq_mul_inv]; ring_nf; rw [hinv3]; ring)
  have hsame_d : ∀ D D' : EuclideanSpace ℝ (Fin 3), dist D D' = d → c D = c D' := fun D D' hDD' ↦
    color_eq_of_bipyramid (fun h ↦ hs.ne' (by rw [← hp01, h, dist_self]))
      (fun h ↦ hs.ne' (by rw [← hp02, h, dist_self]))
      (fun h ↦ hs.ne' (by rw [← hp12, h, dist_self]))
      ((hAB (s / 2) (Or.inl rfl) 0).trans hp01.symm)
      ((hAB (-s / 2) (Or.inr rfl) 0).trans hp02.symm)
      ((finThree_dist_eq_of_sq hs.le (by ring)).trans hp12.symm)
      ((hcirc _ _ _ (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl)).trans hp12.symm)
      ((hcirc _ _ _ (Or.inr ⟨rfl, Or.inl rfl⟩) (Or.inl rfl)).trans hp02.symm)
      ((hcirc _ _ _ (Or.inr ⟨rfl, Or.inr rfl⟩) (Or.inl rfl)).trans hp01.symm)
      ((hcirc _ _ _ (Or.inl ⟨rfl, rfl⟩) (Or.inr rfl)).trans hp12.symm)
      ((hcirc _ _ _ (Or.inr ⟨rfl, Or.inl rfl⟩) (Or.inr rfl)).trans hp02.symm)
      ((hcirc _ _ _ (Or.inr ⟨rfl, Or.inr rfl⟩) (Or.inr rfl)).trans hp01.symm)
      c hnone (hDD'.trans (finThree_dist_eq_of_sq hd_pos.le (by ring)).symm)
  let P₀ : EuclideanSpace ℝ (Fin 3) := !₂[s / Real.sqrt 3, 0, Real.sqrt (7 / 3) * s]
  let P₁ : EuclideanSpace ℝ (Fin 3) := !₂[-s / (2 * Real.sqrt 3), s / 2, Real.sqrt (7 / 3) * s]
  let P₂ : EuclideanSpace ℝ (Fin 3) := !₂[-s / (2 * Real.sqrt 3), -s / 2, Real.sqrt (7 / 3) * s]
  have hd0 : (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 0] := by ext i; fin_cases i <;> rfl
  have hsphere : ∀ x y : ℝ, (x = s / Real.sqrt 3 ∧ y = 0) ∨
      (x = -s / (2 * Real.sqrt 3) ∧ (y = s / 2 ∨ y = -s / 2)) →
      dist (0 : EuclideanSpace ℝ (Fin 3)) !₂[x, y, Real.sqrt (7 / 3) * s] = d := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩) <;>
      (rw [hd0]; exact finThree_dist_eq_of_sq hd_pos.le (by
        simp only [div_eq_mul_inv]; ring_nf; rw [hinv3, h73]
        dsimp only [d]; rw [mul_pow, mul_pow, h23]; ring))
  apply hnone {P₀, P₁, P₂} (isIsometricCopy_equilateralModel hs
    (hAB (s / 2) (Or.inl rfl) _) (hAB (-s / 2) (Or.inr rfl) _)
    (finThree_dist_eq_of_sq hs.le (by ring)))
  refine ⟨c 0, fun z hz ↦ ?_⟩
  rcases hz with rfl | rfl | rfl
  · exact (hsame_d 0 P₀ (hsphere _ _ (Or.inl ⟨rfl, rfl⟩))).symm
  · exact (hsame_d 0 P₁ (hsphere _ _ (Or.inr ⟨rfl, Or.inl rfl⟩))).symm
  · exact (hsame_d 0 P₂ (hsphere _ _ (Or.inr ⟨rfl, Or.inr rfl⟩))).symm

/-- Bridge from `PaperLib.Geometry.Euclidean.EquilateralTriangle`: every bundled equilateral
triangle in $\mathbb{R}^3$ satisfies $\mathbb{R}^3 \xrightarrow{2} T$. -/
theorem equilateralTriangle_twoColorRamsey_finThree
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) (hT : T.Equilateral) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) (Set.range T.points) 2 := by
  obtain ⟨s, hs, hdist⟩ := hT.exists_pos_dist_eq
  have hset : Set.range T.points = {T.points 0, T.points 1, T.points 2} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [← hi]; fin_cases i
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rcases h with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  have hcopy : Metric.IsIsometricCopy
      ({!₂[(0 : ℝ), 0, 0], !₂[s, 0, 0], !₂[s / 2, Real.sqrt 3 * s / 2, 0]} :
        Set (EuclideanSpace ℝ (Fin 3))) (Set.range T.points) := by
    rw [hset]; exact isIsometricCopy_equilateralModel hs
      (hdist 0 1 (by decide)) (hdist 0 2 (by decide)) (hdist 1 2 (by decide))
  exact (equilateral_twoColorRamsey_finThree hs).of_isIsometricCopy_right hcopy

/-- **Two-color Ramsey theorem for acute triangles in $\mathbb{R}^3$**: for every acute
triangle $\{p_0, p_1, p_2\} \subset \mathbb{R}^3$, every 2-coloring of $\mathbb{R}^3$ contains a
monochromatic isometric copy of $\{p_0, p_1, p_2\}$. -/
theorem acuteTriangle_twoColorRamsey_finThree {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hT : IsAcuteTriangle p₀ p₁ p₂) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} 2 := by
  rw [Metric.hasRamseyArrow_univ_iff]; intro col; by_contra hnone; push Not at hnone
  obtain ⟨hp01, hp02, hp12⟩ := hT.pairwise_ne
  let a : ℝ := dist p₁ p₂; let b : ℝ := dist p₀ p₂; let c : ℝ := dist p₀ p₁
  have hA0 : 0 < b ^ 2 + c ^ 2 - a ^ 2 := by
    simpa only [a, b, c, dist_eq_norm, add_comm] using
      (hasAcuteAngleAt_iff_norm_sq_pos p₀ p₁ p₂).mp hT.1
  have hB0 : 0 < a ^ 2 + c ^ 2 - b ^ 2 := by
    simpa only [a, b, c, dist_eq_norm, norm_sub_rev p₁ p₀, add_comm] using
      (hasAcuteAngleAt_iff_norm_sq_pos p₁ p₀ p₂).mp hT.2.1
  have hC0 : 0 < a ^ 2 + b ^ 2 - c ^ 2 := by
    simpa only [a, b, c, dist_eq_norm, norm_sub_rev p₂ p₀, norm_sub_rev p₂ p₁, add_comm] using
      (hasAcuteAngleAt_iff_norm_sq_pos p₂ p₀ p₁).mp hT.2.2
  let x := Real.sqrt ((b ^ 2 + c ^ 2 - a ^ 2) / 2)
  let y := Real.sqrt ((a ^ 2 + c ^ 2 - b ^ 2) / 2)
  let z := Real.sqrt ((a ^ 2 + b ^ 2 - c ^ 2) / 2)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (by linarith)
  have hx2 : x ^ 2 = (b ^ 2 + c ^ 2 - a ^ 2) / 2 := Real.sq_sqrt (by linarith)
  have hy2 : y ^ 2 = (a ^ 2 + c ^ 2 - b ^ 2) / 2 := Real.sq_sqrt (by linarith)
  have hz2 : z ^ 2 = (a ^ 2 + b ^ 2 - c ^ 2) / 2 := Real.sq_sqrt (by linarith)
  let A₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]; let B₀ : EuclideanSpace ℝ (Fin 3) := !₂[x, y, 0]
  let C₀ : EuclideanSpace ℝ (Fin 3) := !₂[x, 0, z]; let D₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, y, z]
  let dsq (a₀ a₁ a₂ b₀ b₁ b₂ r : ℝ) := @finThree_dist_eq_of_sq a₀ a₁ a₂ b₀ b₁ b₂ r
  have hdAB₀ : dist A₀ B₀ = c := dsq 0 0 0 x y 0 c dist_nonneg (by ring_nf; rw [hx2, hy2]; ring)
  have hdAC₀ : dist A₀ C₀ = b := dsq 0 0 0 x 0 z b dist_nonneg (by ring_nf; rw [hx2, hz2]; ring)
  have hdBC₀ : dist B₀ C₀ = a := dsq x y 0 x 0 z a dist_nonneg (by ring_nf; rw [hy2, hz2]; ring)
  have hdDA₀ : dist D₀ A₀ = a := dsq 0 y z 0 0 0 a dist_nonneg (by ring_nf; rw [hy2, hz2]; ring)
  have hdDB₀ : dist D₀ B₀ = b := dsq 0 y z x y 0 b dist_nonneg (by ring_nf; rw [hx2, hz2]; ring)
  have hdDC₀ : dist D₀ C₀ = c := dsq 0 y z x 0 z c dist_nonneg (by ring_nf; rw [hx2, hy2]; ring)
  let n : EuclideanSpace ℝ (Fin 3) := !₂[y * z, -(x * z), -(x * y)]
  have hn_sq : ‖n‖ ^ 2 = (y * z) ^ 2 + (x * z) ^ 2 + (x * y) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [n]
  have hn_pos : 0 < ‖n‖ ^ 2 := by rw [hn_sq]; positivity
  have hn_ne : n ≠ 0 := fun h ↦ by simp [h] at hn_pos
  have hinA : inner ℝ A₀ n = 0 := by rw [finThree_inner]; simp [A₀]
  have hinB : inner ℝ B₀ n = 0 := by rw [finThree_inner]; simp [B₀, n]; ring
  have hinC : inner ℝ C₀ n = 0 := by rw [finThree_inner]; simp [C₀, n]; ring
  have hinD : inner ℝ D₀ n = -(2 * x * y * z) := by rw [finThree_inner]; simp [D₀, n]; ring
  let t : ℝ := 2 * inner ℝ D₀ n / ‖n‖ ^ 2
  have ht_ne : t ≠ 0 := by
    simp only [t, hinD]
    exact div_ne_zero (by intro h; nlinarith [mul_pos hx_pos (mul_pos hy_pos hz_pos)]) hn_pos.ne'
  let D₀' : EuclideanSpace ℝ (Fin 3) := D₀ - t • n
  have hrefl_dist : ∀ P : EuclideanSpace ℝ (Fin 3), inner ℝ P n = 0 → dist D₀' P = dist D₀ P := by
    intro P hPn; refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_eq_norm, dist_eq_norm, show D₀' - P = (D₀ - P) - t • n from by simp only [D₀']; abel,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      inner_sub_left, hPn, sub_zero]
    have hcancel : -2 * (t * inner ℝ D₀ n) + t ^ 2 * ‖n‖ ^ 2 = 0 := by
      simp only [t]; field_simp [hn_pos.ne']; ring
    linarith
  have hd_pos : 0 < dist D₀ D₀' := dist_pos.mpr fun h ↦ by
    have h0 : t • n = 0 := by
      have hsub : D₀ - D₀' = t • n := by simp [D₀']
      rw [← h, sub_self] at hsub; exact hsub.symm
    exact ht_ne ((smul_eq_zero.mp h0).resolve_right hn_ne)
  have hsame_d : ∀ D D' : EuclideanSpace ℝ (Fin 3), dist D D' = dist D₀ D₀' → col D = col D' :=
    fun D D' hDD' ↦ color_eq_of_bipyramid hp01 hp02 hp12 hdAB₀ hdAC₀ hdBC₀ hdDA₀ hdDB₀ hdDC₀
      ((hrefl_dist A₀ hinA).trans hdDA₀) ((hrefl_dist B₀ hinB).trans hdDB₀)
      ((hrefl_dist C₀ hinC).trans hdDC₀) col hnone hDD'
  have hconst_all := constant_of_dist_eq_imp_color_eq (by norm_num) hd_pos col hsame_d
  apply hnone {p₀, p₁, p₂} (Metric.IsIsometricCopy.refl _)
  exact ⟨col p₀, fun z _ ↦ hconst_all z p₀⟩

/-- **Two-color Ramsey theorem for right triangles in $\mathbb{R}^3$**: for any non-degenerate
right triangle $\{p_0, p_1, p_2\} \subset \mathbb{R}^3$ satisfying
$\mathrm{dist}(p_0, p_1)^2 + \mathrm{dist}(p_0, p_2)^2 = \mathrm{dist}(p_1, p_2)^2$, every
2-coloring of $\mathbb{R}^3$ contains a monochromatic isometric copy of $\{p_0, p_1, p_2\}$. -/
theorem rightTriangle_twoColorRamsey_finThree {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂)
    (hright : dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 = dist p₁ p₂ ^ 2) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} 2 := by
  rw [Metric.hasRamseyArrow_univ_iff]; intro col; by_contra hnone; push Not at hnone
  let a : ℝ := dist p₀ p₁; let b : ℝ := dist p₀ p₂; let c : ℝ := dist p₁ p₂
  have ha_pos : 0 < a := dist_pos.mpr hp₀₁; have hb_pos : 0 < b := dist_pos.mpr hp₀₂
  have hc_pos : 0 < c := by
    have hc2 : 0 < c ^ 2 := by change 0 < dist p₁ p₂ ^ 2; rw [← hright]; positivity
    nlinarith [dist_nonneg (x := p₁) (y := p₂)]
  have hp₁₂ : p₁ ≠ p₂ := dist_pos.mp hc_pos
  obtain ⟨E, hE_copy, col₀, hE_mono⟩ :=
    (Metric.hasRamseyArrow_univ_iff.mp (equilateral_twoColorRamsey_finThree ha_pos)) col
  obtain ⟨fE, _, hfE_iso⟩ := Metric.isIsometricCopy_iff.mp hE_copy
  let e₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]; let e₁ : EuclideanSpace ℝ (Fin 3) := !₂[a, 0, 0]
  let u := (fE ⟨e₀, by simp [e₀]⟩).val; let v := (fE ⟨e₁, by simp [e₁]⟩).val
  have hcu : col u = col₀ := hE_mono u (fE ⟨e₀, by simp [e₀]⟩).property
  have hcv : col v = col₀ := hE_mono v (fE ⟨e₁, by simp [e₁]⟩).property
  have hduv : dist u v = a := by
    have h01 : dist e₀ e₁ = a := finThree_dist_eq_of_sq ha_pos.le (by ring)
    simpa [u, v, Subtype.dist_eq, h01] using hfE_iso.dist_eq ⟨e₀, by simp [e₀]⟩ ⟨e₁, by simp [e₁]⟩
  let A₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]; let B₀ : EuclideanSpace ℝ (Fin 3) := !₂[a, 0, 0]
  have hdAB₀ : dist A₀ B₀ = a := finThree_dist_eq_of_sq ha_pos.le (by ring)
  obtain ⟨Φ, hΦ_iso, hΦA, hΦB⟩ := exists_isometry_map_pair (hdAB₀.trans hduv.symm)
  let P₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, b, 0]; let Q₀ : EuclideanSpace ℝ (Fin 3) := !₂[a, b, 0]
  let R₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, b / 2, Real.sqrt 3 * b / 2]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hdAP₀ : dist A₀ P₀ = b := finThree_dist_eq_of_sq hb_pos.le (by ring)
  have hdBP₀ : dist B₀ P₀ = c := finThree_dist_eq_of_sq hc_pos.le (by ring_nf; linarith [hright])
  have hdBQ₀ : dist B₀ Q₀ = b := finThree_dist_eq_of_sq hb_pos.le (by ring)
  have hdAQ₀ : dist A₀ Q₀ = c := finThree_dist_eq_of_sq hc_pos.le (by ring_nf; linarith [hright])
  have hdAR₀ : dist A₀ R₀ = b := finThree_dist_eq_of_sq hb_pos.le (by ring_nf; rw [h3]; ring)
  have hdBR₀ : dist B₀ R₀ = c :=
    finThree_dist_eq_of_sq hc_pos.le (by ring_nf; rw [h3]; linarith [hright])
  have hnot_col₀ : ∀ X : EuclideanSpace ℝ (Fin 3),
      (dist u X = b ∧ dist v X = c) ∨ (dist v X = b ∧ dist u X = c) → col X ≠ col₀ := by
    intro X hX hcolX; rcases hX with ⟨huX, hvX⟩ | ⟨hvX, huX⟩
    · exact hnone {u, v, X}
        (Metric.isIsometricCopy_triple_of_dist_eq hp₀₁ hp₀₂ hp₁₂ hduv.symm huX.symm hvX.symm)
        ⟨col₀, fun z hz ↦ by rcases hz with rfl | rfl | rfl <;> simp [hcu, hcv, hcolX]⟩
    · exact hnone {v, u, X}
        (Metric.isIsometricCopy_triple_of_dist_eq hp₀₁ hp₀₂ hp₁₂
          (dist_comm u v ▸ hduv.symm) hvX.symm huX.symm)
        ⟨col₀, fun z hz ↦ by rcases hz with rfl | rfl | rfl <;> simp [hcu, hcv, hcolX]⟩
  let P := Φ P₀; let Q := Φ Q₀; let R := Φ R₀
  have hcP_ne : col P ≠ col₀ := hnot_col₀ P (Or.inl
    ⟨by rw [← hΦA, hΦ_iso.dist_eq, hdAP₀], by rw [← hΦB, hΦ_iso.dist_eq, hdBP₀]⟩)
  have hcQ_ne : col Q ≠ col₀ := hnot_col₀ Q (Or.inr
    ⟨by rw [← hΦB, hΦ_iso.dist_eq, hdBQ₀], by rw [← hΦA, hΦ_iso.dist_eq, hdAQ₀]⟩)
  have hcR_ne : col R ≠ col₀ := hnot_col₀ R (Or.inl
    ⟨by rw [← hΦA, hΦ_iso.dist_eq, hdAR₀], by rw [← hΦB, hΦ_iso.dist_eq, hdBR₀]⟩)
  have hfin2 : ∀ x y : Fin 2, x ≠ col₀ → y ≠ col₀ → x = y := fun x y hx hy ↦ by
    generalize col₀ = c₀ at hx hy; fin_cases c₀ <;> fin_cases x <;> fin_cases y <;> simp_all
  have hPQ_col := hfin2 (col P) (col Q) hcP_ne hcQ_ne
  have hPR_col := hfin2 (col P) (col R) hcP_ne hcR_ne
  have hdPQ : dist P Q = a :=
    (hΦ_iso.dist_eq P₀ Q₀).trans (finThree_dist_eq_of_sq ha_pos.le (by ring))
  have hdPR : dist P R = b := (hΦ_iso.dist_eq P₀ R₀).trans
    (finThree_dist_eq_of_sq hb_pos.le (by ring_nf; rw [h3]; ring))
  have hdQR : dist Q R = c := (hΦ_iso.dist_eq Q₀ R₀).trans
    (finThree_dist_eq_of_sq hc_pos.le (by ring_nf; rw [h3]; linarith [hright]))
  exact hnone {P, Q, R}
    (Metric.isIsometricCopy_triple_of_dist_eq hp₀₁ hp₀₂ hp₁₂ hdPQ.symm hdPR.symm hdQR.symm)
    ⟨col P, fun z hz ↦ by
      rcases hz with rfl | rfl | rfl
      · rfl
      · exact hPQ_col.symm
      · exact hPR_col.symm⟩

/-- Inner-product formulation of `EuclideanSpace.rightTriangle_twoColorRamsey_finThree`. -/
theorem rightTriangle_twoColorRamsey_finThree_of_inner {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₀₁ : p₀ ≠ p₁) (hp₀₂ : p₀ ≠ p₂) (hperp : inner ℝ (p₀ - p₁) (p₀ - p₂) = 0) :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) {p₀, p₁, p₂} 2 := by
  have hpol := norm_sub_sq_add_norm_sub_sq_sub_eq_two_mul_inner p₀ p₁ p₂
  rw [hperp, mul_zero] at hpol
  exact rightTriangle_twoColorRamsey_finThree hp₀₁ hp₀₂ (by simp only [dist_eq_norm]; linarith)
end TwoColorTriangleRamsey

/-! ### Positive and Negative Benchmark Examples -/

section Witnesses

-- Translating and rotating `{0, (1,0,0), (0,1,0)}` to `{(2,3,4), (2,4,4), (1,3,4)}` in `ℝ^3`.
example :
    Metric.IsIsometricCopy
      ({!₂[(0 : ℝ), 0, 0], !₂[1, 0, 0], !₂[0, 1, 0]} : Set (EuclideanSpace ℝ (Fin 3)))
      ({!₂[(2 : ℝ), 3, 4], !₂[2, 4, 4], !₂[1, 3, 4]} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hrot : Isometry (fun x : EuclideanSpace ℝ (Fin 3) ↦ !₂[-x 1 + 2, x 0 + 3, x 2 + 4]) := by
    refine Isometry.of_dist_eq fun x y ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]; simp [Real.dist_eq, sq_abs]; ring
  have himg : (fun x : EuclideanSpace ℝ (Fin 3) ↦ !₂[-x 1 + 2, x 0 + 3, x 2 + 4]) ''
      {!₂[(0 : ℝ), 0, 0], !₂[1, 0, 0], !₂[0, 1, 0]} =
      {!₂[(2 : ℝ), 3, 4], !₂[2, 4, 4], !₂[1, 3, 4]} := by
    ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩
      · left; ext i; fin_cases i <;> simp
      · right; left; ext i; fin_cases i <;> simp; norm_num
      · right; right; ext i; fin_cases i <;> simp; norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨!₂[0, 0, 0], Or.inl rfl, by ext i; fin_cases i <;> simp⟩
      · exact ⟨!₂[1, 0, 0], Or.inr (Or.inl rfl), by ext i; fin_cases i <;> simp; norm_num⟩
      · exact ⟨!₂[0, 1, 0], Or.inr (Or.inr rfl), by ext i; fin_cases i <;> simp; norm_num⟩
  rw [← himg]; exact hrot.isIsometricCopy_image _

-- `{(0,0), (1,0), (1,1)}` in `PiLp ⊤ (Fin 2 → ℝ)` is an isometric copy of the unit equilateral.
example :
    Metric.IsIsometricCopy
      ({!₂[(0 : ℝ), 0, 0], !₂[1, 0, 0], !₂[1 / 2, Real.sqrt 3 / 2, 0]} :
        Set (EuclideanSpace ℝ (Fin 3)))
      ({WithLp.toLp ⊤ ![(0 : ℝ), 0], WithLp.toLp ⊤ ![1, 0], WithLp.toLp ⊤ ![1, 1]} :
        Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) := by
  have hlInf : ∀ a₀ a₁ b₀ b₁ : ℝ,
      dist (WithLp.toLp ⊤ ![a₀, a₁] : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) (WithLp.toLp ⊤ ![b₀, b₁]) =
        max |a₀ - b₀| |a₁ - b₁| := fun a₀ a₁ b₀ b₁ ↦ by
    rw [PiLp.dist_eq_iSup]
    refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le
      (le_ciSup_of_le (Finite.bddAbove_range _) 0 (by simp [Real.dist_eq]))
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by simp [Real.dist_eq])))
    fin_cases i <;> simp [Real.dist_eq]
  let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[(0 : ℝ), 0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let p₂ : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, Real.sqrt 3 / 2, 0]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hp01 : dist p₀ p₁ = 1 := finThree_dist_eq_of_sq zero_le_one (by norm_num)
  have hp02 : dist p₀ p₂ = 1 := finThree_dist_eq_of_sq zero_le_one (by ring_nf; rw [h3]; ring)
  have hp12 : dist p₁ p₂ = 1 := finThree_dist_eq_of_sq zero_le_one (by ring_nf; rw [h3]; ring)
  exact Metric.isIsometricCopy_triple_of_dist_eq
    (fun h ↦ by have h0 := dist_eq_zero.mpr h; linarith [h0, hp01])
    (fun h ↦ by have h0 := dist_eq_zero.mpr h; linarith [h0, hp02])
    (fun h ↦ by have h0 := dist_eq_zero.mpr h; linarith [h0, hp12])
    (hp01.trans (by rw [hlInf]; norm_num)) (hp02.trans (by rw [hlInf]; norm_num))
    (hp12.trans (by rw [hlInf]; norm_num))

-- Concrete acute triangle `{(0,0,0), (2,0,0), (1,2,0)}` and right triangle
-- `{(0,0,0), (3,0,0), (0,4,0)}`.
example :
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
      {!₂[(0 : ℝ), 0, 0], !₂[2, 0, 0], !₂[1, 2, 0]} 2 ∧
    Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
      {!₂[(0 : ℝ), 0, 0], !₂[3, 0, 0], !₂[0, 4, 0]} 2 := by
  refine ⟨acuteTriangle_twoColorRamsey_finThree ?_,
    rightTriangle_twoColorRamsey_finThree_of_inner ?_ ?_ ?_⟩
  · simp only [isAcuteTriangle_iff, hasAcuteAngleAt_iff, finThree_inner, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num at h0
  · intro h; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; norm_num at h1
  · simp only [finThree_inner, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num

/-- Distinct-scale equilateral triangles (`0 < s₁`, `0 < s₂`, `s₁ ≠ s₂`) are never isometric
copies of one another. -/
theorem not_isIsometricCopy_modelEquilateralTriangle_of_ne {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) (hne : s₁ ≠ s₂) : ¬ Metric.IsIsometricCopy
      (Set.range (EuclideanGeometry.modelEquilateralTriangle s₁ hs₁).points)
      (Set.range (EuclideanGeometry.modelEquilateralTriangle s₂ hs₂).points) := by
  intro hcopy
  obtain ⟨f, _, hf_iso⟩ := Metric.isIsometricCopy_iff.mp hcopy
  let x₀ : Set.range (EuclideanGeometry.modelEquilateralTriangle s₁ hs₁).points :=
    ⟨(EuclideanGeometry.modelEquilateralTriangle s₁ hs₁).points 0, 0, rfl⟩
  let x₁ : Set.range (EuclideanGeometry.modelEquilateralTriangle s₁ hs₁).points :=
    ⟨(EuclideanGeometry.modelEquilateralTriangle s₁ hs₁).points 1, 1, rfl⟩
  have hd_left : dist x₀ x₁ = s₁ := by
    change dist ((EuclideanGeometry.modelEquilateralTriangle s₁ hs₁).points 0)
      ((EuclideanGeometry.modelEquilateralTriangle s₁ hs₁).points 1) = s₁
    exact EuclideanGeometry.dist_modelEquilateralTriangle_points hs₁ (by decide)
  have hd_eq : dist (f x₀) (f x₁) = s₁ := (hf_iso.dist_eq x₀ x₁).trans hd_left
  obtain ⟨i, hi⟩ := (f x₀).property; obtain ⟨j, hj⟩ := (f x₁).property
  have hij : i ≠ j := fun h ↦ by
    have h0 : (f x₀).val = (f x₁).val := by rw [← hi, ← hj, h]
    linarith [dist_eq_zero.mpr (Subtype.ext h0), hd_eq, hs₁]
  have hd_right : dist (f x₀) (f x₁) = s₂ := by
    change dist (f x₀).val (f x₁).val = s₂; rw [← hi, ← hj]
    exact EuclideanGeometry.dist_modelEquilateralTriangle_points hs₂ hij
  exact hne (hd_eq.symm.trans hd_right)

-- Parity two-coloring of `ℝ¹` avoids monochromatic copies of `{0, 1}`.
example :
    ¬ Metric.HasRamseyArrow (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        ({!₂[(0 : ℝ)], !₂[1]} : Set (EuclideanSpace ℝ (Fin 1))) 2 := by
  classical
  rw [Metric.hasRamseyArrow_univ_iff]; push Not
  let col : EuclideanSpace ℝ (Fin 1) → Fin 2 := fun x ↦ if Even (Int.floor (x 0)) then 0 else 1
  refine ⟨col, fun A' hcopy ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨f, _, hf_iso⟩ := Metric.isIsometricCopy_iff.mp hcopy
  let u₀ : EuclideanSpace ℝ (Fin 1) := !₂[(0 : ℝ)]; let u₁ : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
  have hdu : dist u₀ u₁ = 1 := (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [u₀, u₁])
  let a := (f ⟨u₀, by simp [u₀]⟩).val; let b := (f ⟨u₁, by simp [u₁]⟩).val
  have hdab : dist a b = 1 := by
    simpa [a, b, Subtype.dist_eq, hdu] using hf_iso.dist_eq ⟨u₀, by simp [u₀]⟩ ⟨u₁, by simp [u₁]⟩
  have hab_real : |a 0 - b 0| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by
    have hsq : dist a b ^ 2 = 1 := by rw [hdab]; norm_num
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs] at hsq
    simpa [sq_abs] using hsq)
  have hcol_eq : col a = col b :=
    (hc a (f ⟨u₀, by simp [u₀]⟩).property).trans (hc b (f ⟨u₁, by simp [u₁]⟩).property).symm
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hab_real with h | h
  · have hf : Int.floor (a 0) = Int.floor (b 0) + 1 := by
      rw [show a 0 = b 0 + 1 by linarith, Int.floor_add_one]
    have hev : Even (Int.floor (b 0) + 1) ↔ ¬ Even (Int.floor (b 0)) := Int.even_add_one
    by_cases hb : Even (Int.floor (b 0)) <;> simp [col, hf, hev, hb] at hcol_eq
  · have hf : Int.floor (b 0) = Int.floor (a 0) + 1 := by
      rw [show b 0 = a 0 + 1 by linarith, Int.floor_add_one]
    have hev : Even (Int.floor (a 0) + 1) ↔ ¬ Even (Int.floor (a 0)) := Int.even_add_one
    by_cases ha : Even (Int.floor (a 0)) <;> simp [col, hf, hev, ha] at hcol_eq

end Witnesses

end EuclideanSpace
