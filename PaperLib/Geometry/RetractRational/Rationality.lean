/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.RegularMap

/-!
# Biregular Isomorphism, Rationality Classes, Stereographic Spheres, and Separation

This module defines biregular isomorphism and the four rationality classes of affine varieties
(rational, retract rational, uniformly retract rational, and rationally connected) on subsets of
coordinate spaces `σ → K`, and proves automatic irreducibility, hierarchy implications,
stereographic sphere models, and zero-sphere / cuspidal cubic separation witnesses, all proved
under standard Lean axioms:

1. **Zariski transport and biregular isomorphism** (`MvPolynomial.AreBiregularlyIsomorphic`):
   equivalence relation, coordinate reindexing (`congr_equiv`), Euclidean homeomorphisms over `T1`
   topological division rings (`nonempty_homeomorph`), and preservation of Zariski irreducibility.
2. **Rationality classes** (`MvPolynomial.IsRationalVariety`, `MvPolynomial.IsRetractRational`,
   `MvPolynomial.IsUniformlyRetractRational`, `MvPolynomial.IsRationallyConnected`): biregular
   invariance on algebraic sets and open-dense biregular permanence for retract rationality.
3. **Irreducibility, hierarchy, affine spaces, spheres, and separation witnesses**
   ( (a)–(e)): irreducibility over
   infinite fields, hierarchy implications, affine spaces `univ`, stereographic charts on
   `TauCeti.unitSphereLocus n` (`1 ≤ n`), zero-sphere `TauCeti.unitSphereLocus 0`, plane cuspidal
   cubic `{z: Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}`, and `[Nontrivial]` witnesses for all predicates.

## Main declarations

- `MvPolynomial.AreBiregularlyIsomorphic`, `MvPolynomial.AreBiregularlyIsomorphic.congr_equiv`,
  `MvPolynomial.AreBiregularlyIsomorphic.nonempty_homeomorph`
- `MvPolynomial.IsRationalVariety`, `MvPolynomial.IsRetractRational`,
  `MvPolynomial.IsUniformlyRetractRational`, `MvPolynomial.IsRationallyConnected`
- `MvPolynomial.IsRetractRational.of_areBiregularlyIsomorphic_zariskiOpenDense`,
  `MvPolynomial.IsRetractRational.of_areBiregularlyIsomorphic_zariskiOpen_of_isZariskiIrreducible`
- `MvPolynomial.IsRetractRational.isZariskiIrreducible`,
  `MvPolynomial.IsRationalVariety.isRetractRational`,
  `MvPolynomial.IsUniformlyRetractRational.isRetractRational_of_isZariskiIrreducible`
- `MvPolynomial.isRationalVariety_univ`, `MvPolynomial.isRetractRational_univ`,
  `MvPolynomial.isUniformlyRetractRational_univ`, `MvPolynomial.isRationallyConnected_univ`
- `MvPolynomial.areBiregularlyIsomorphic_unitSphereLocus_sdiff_northPoleVec`,
  `MvPolynomial.areBiregularlyIsomorphic_unitSphereLocus_sdiff_neg_northPoleVec`,
  `MvPolynomial.isZariskiIrreducible_unitSphereLocus`,
  `MvPolynomial.isRationalVariety_unitSphereLocus`,
  `MvPolynomial.isRetractRational_unitSphereLocus`,
  `MvPolynomial.isUniformlyRetractRational_unitSphereLocus`,
  `MvPolynomial.isRationallyConnected_unitSphereLocus`
- `MvPolynomial.isUniformlyRetractRational_unitSphereLocus_zero`,
  `MvPolynomial.not_isRetractRational_unitSphereLocus_zero`
- `MvPolynomial.isAlgebraicSet_cusp`, `MvPolynomial.isZariskiIrreducible_cusp`,
  `MvPolynomial.isRationalVariety_cusp`, `MvPolynomial.isRetractRational_cusp`,
  `MvPolynomial.not_isUniformlyRetractRational_cusp`
- `MvPolynomial.not_areBiregularlyIsomorphic_unitSphereLocus_zero_singleton`,
  `MvPolynomial.not_isRationallyConnected_setOf_nonneg`
- `PaperLib.Geometry.RetractRational.isUniformlyRetractRational_zariskiProd`
- `PaperLib.Geometry.RetractRational.IsPointwiseRationallyConnected`,
  `PaperLib.Geometry.RetractRational.isPointwiseRationallyConnected_iff`,
  `PaperLib.Geometry.RetractRational.IsPointwiseRationallyConnected.isAlgebraicSet`,
  `PaperLib.Geometry.RetractRational.IsPointwiseRationallyConnected.isRationallyConnected`,
  `PaperLib.Geometry.RetractRational.IsPointwiseRationallyConnected.of_areBiregularlyIsomorphic`,
  `PaperLib.Geometry.RetractRational.isPointwiseRationallyConnected_iff_of_areBiregularlyIsomorphic`
  (see section 6),
  `PaperLib.Geometry.RetractRational.isPointwiseRationallyConnected_univ`,
  `PaperLib.Geometry.RetractRational.isPointwiseRationallyConnected_unitSphereLocus`,
  `PaperLib.Geometry.RetractRational.isRationallyConnected_unitSphereLocus_zero`

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace MvPolynomial

/-! ### 1. Zariski transport and biregular isomorphism -/

section Biregular

variable {K σ τ μ : Type*} [Field K]

/-- Preimages of relatively Zariski-closed subsets under regular maps are relatively
Zariski-closed. -/
theorem IsRegularMap.preimage_isZariskiClosedIn {U : Set (σ → K)} {V : Set (τ → K)} {F : U → V}
    (hF : IsRegularMap F) {Z : Set (τ → K)} (hZ : IsZariskiClosedIn Z V) :
    IsZariskiClosedIn (Subtype.val '' (F ⁻¹' (Subtype.val ⁻¹' Z))) U := by
  have hsub : Subtype.val '' (F ⁻¹' (Subtype.val ⁻¹' Z)) ⊆ U := by
      rintro _ ⟨u, _, rfl⟩; exact u.property
  have hsdiff : U \ (Subtype.val '' (F ⁻¹' (Subtype.val ⁻¹' Z))) =
      Subtype.val '' (F ⁻¹' (Subtype.val ⁻¹' (V \ Z))) := by
    ext x
    refine ⟨fun ⟨hxU, h⟩ ↦ ⟨⟨x, hxU⟩, ⟨(F ⟨x, hxU⟩).property, fun hz ↦ h ⟨⟨x, hxU⟩, hz, rfl⟩⟩, rfl⟩,
      fun ⟨u, huVZ, hux⟩ ↦ hux ▸ ⟨u.property, fun ⟨u', hu'Z, heq⟩ ↦ huVZ.2
          ((Subtype.ext heq) ▸ hu'Z)⟩⟩
  rw [isZariskiClosedIn_def, hsdiff]
  exact ⟨hsub, hF.preimage_isZariskiOpenIn hZ.isZariskiOpenIn_sdiff⟩

/-- The image of a Zariski-irreducible set under a surjective regular map is Zariski-irreducible. -/
theorem IsRegularMap.isZariskiIrreducible_of_surjective {U : Set (σ → K)} {V : Set (τ → K)}
    {F : U → V} (hF : IsRegularMap F) (hU : IsZariskiIrreducible U)
    (hsurj : Function.Surjective F) : IsZariskiIrreducible V := by
  rw [isZariskiIrreducible_def]
  refine ⟨let ⟨u₀, hu₀⟩ := hU.nonempty; ⟨(F ⟨u₀, hu₀⟩).val, (F ⟨u₀, hu₀⟩).property⟩,
    fun W₁ W₂ hW₁ hW₂ hcov ↦ ?_⟩
  obtain ⟨A₁, hA₁, hpre₁⟩ := isZariskiClosedIn_iff_exists_isAlgebraicSet.mp
    (hF.preimage_isZariskiClosedIn (isZariskiClosedIn_iff_exists_isAlgebraicSet.mpr ⟨W₁, hW₁, rfl⟩))
  obtain ⟨A₂, hA₂, hpre₂⟩ := isZariskiClosedIn_iff_exists_isAlgebraicSet.mp
    (hF.preimage_isZariskiClosedIn (isZariskiClosedIn_iff_exists_isAlgebraicSet.mpr ⟨W₂, hW₂, rfl⟩))
  have hUcov : U ⊆ A₁ ∪ A₂ := fun u hu ↦
    (hcov (F ⟨u, hu⟩).property).elim
      (fun h1 ↦ Or.inl (hpre₁ ▸ ⟨⟨u, hu⟩, ⟨(F ⟨u, hu⟩).property, h1⟩, rfl⟩ : u ∈ U ∩ A₁).2)
      (fun h2 ↦ Or.inr (hpre₂ ▸ ⟨⟨u, hu⟩, ⟨(F ⟨u, hu⟩).property, h2⟩, rfl⟩ : u ∈ U ∩ A₂).2)
  have hsub_of : ∀ (W : Set (τ → K)) (A : Set (σ → K)),
      Subtype.val '' (F ⁻¹' (Subtype.val ⁻¹' (V ∩ W))) = U ∩ A → U ⊆ A → V ⊆ W := by
    intro W A hpre hUA v hv
    obtain ⟨u, hu⟩ := hsurj ⟨v, hv⟩
    obtain ⟨u', hu', heq⟩ := (hpre.symm ▸ ⟨u.property, hUA u.property⟩ :
      u.val ∈ Subtype.val '' (F ⁻¹' (Subtype.val ⁻¹' (V ∩ W))))
    have hFv : (F u).val ∈ V ∩ W := (Subtype.ext heq : u' = u) ▸ hu'
    rw [hu] at hFv; exact hFv.2
  exact ((isZariskiIrreducible_def U ▸ hU).2 A₁ A₂ hA₁ hA₂ hUcov).imp
    (hsub_of W₁ A₁ hpre₁) (hsub_of W₂ A₂ hpre₂)

/-- A set covered by two overlapping Zariski-open Zariski-irreducible subsets is
Zariski-irreducible. -/
theorem IsZariskiIrreducible.of_isZariskiOpenIn_union {U₁ U₂ Y : Set (σ → K)}
    (hU₁ : IsZariskiOpenIn U₁ Y) (hU₂ : IsZariskiOpenIn U₂ Y) (hcov : Y ⊆ U₁ ∪ U₂)
    (hinter : (U₁ ∩ U₂).Nonempty) (hU₁_irr : IsZariskiIrreducible U₁)
    (hU₂_irr : IsZariskiIrreducible U₂) : IsZariskiIrreducible Y := by
  rw [isZariskiIrreducible_def]
  refine ⟨hU₁_irr.nonempty.mono hU₁.subset, fun W₁ W₂ hW₁ hW₂ hYW ↦ ?_⟩
  have h1 := (isZariskiIrreducible_def U₁ ▸ hU₁_irr).2 W₁ W₂ hW₁ hW₂ (hU₁.subset.trans hYW)
  have h2 := (isZariskiIrreducible_def U₂ ▸ hU₂_irr).2 W₁ W₂ hW₁ hW₂ (hU₂.subset.trans hYW)
  have hdense12 := hU₁_irr.isZariskiDenseIn_of_isZariskiOpenIn (hU₂.mono_inter hU₁.subset) hinter
  have hlift : ∀ {W : Set (σ → K)}, IsAlgebraicSet K W → U₂ ⊆ W → U₁ ⊆ W := fun hW hU₂W ↦
    hdense12.2.trans ((zariskiClosure_mono (inter_subset_right.trans hU₂W)).trans
      hW.zariskiClosure_eq.subset)
  rcases h1 with h1₁ | h1₂ <;> rcases h2 with h2₁ | h2₂
  · exact Or.inl (hcov.trans (union_subset h1₁ h2₁))
  · exact Or.inr (hcov.trans (union_subset (hlift hW₂ h2₂) h2₂))
  · exact Or.inl (hcov.trans (union_subset (hlift hW₁ h2₁) h2₁))
  · exact Or.inr (hcov.trans (union_subset h1₂ h2₂))

/-- Two subsets `A ⊆ σ → K` and `B ⊆ τ → K` are *biregularly isomorphic* if there exist mutually
inverse regular maps `f : A → B` and `g : B → A`. -/
@[expose] def AreBiregularlyIsomorphic (A : Set (σ → K)) (B : Set (τ → K)) : Prop :=
  ∃ (f : A → B) (g : B → A), IsRegularMap f ∧ IsRegularMap g ∧ g ∘ f = id ∧ f ∘ g = id

/-- Definitional equality for `MvPolynomial.AreBiregularlyIsomorphic`. -/
theorem areBiregularlyIsomorphic_def (A : Set (σ → K)) (B : Set (τ → K)) :
    AreBiregularlyIsomorphic A B =
      (∃ (f : A → B) (g : B → A), IsRegularMap f ∧ IsRegularMap g ∧ g ∘ f = id ∧ f ∘ g = id) := rfl

@[grind =]
theorem areBiregularlyIsomorphic_iff {A : Set (σ → K)} {B : Set (τ → K)} :
    AreBiregularlyIsomorphic A B ↔
      ∃ (f : A → B) (g : B → A), IsRegularMap f ∧ IsRegularMap g ∧ g ∘ f = id ∧ f ∘ g = id :=
  Iff.rfl

/-- Every subset `A ⊆ σ → K` is biregularly isomorphic to itself via `id`. -/
@[simp, refl]
theorem AreBiregularlyIsomorphic.refl (A : Set (σ → K)) : AreBiregularlyIsomorphic A A :=
  ⟨id, id, IsRegularMap.id A, IsRegularMap.id A, rfl, rfl⟩

/-- Biregular isomorphism is symmetric. -/
@[symm]
theorem AreBiregularlyIsomorphic.symm {A : Set (σ → K)} {B : Set (τ → K)}
    (h : AreBiregularlyIsomorphic A B) : AreBiregularlyIsomorphic B A :=
  let ⟨f, g, hf, hg, hgf, hfg⟩ := h; ⟨g, f, hg, hf, hfg, hgf⟩

/-- Biregular isomorphism is transitive. -/
@[trans]
theorem AreBiregularlyIsomorphic.trans {A : Set (σ → K)} {B : Set (τ → K)} {C : Set (μ → K)}
    (h₁ : AreBiregularlyIsomorphic A B) (h₂ : AreBiregularlyIsomorphic B C) :
    AreBiregularlyIsomorphic A C := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁⟩ := h₁
  obtain ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂⟩ := h₂
  have hgf₁' : ∀ x, g₁ (f₁ x) = x := congrFun hgf₁
  have hgf₂' : ∀ y, g₂ (f₂ y) = y := congrFun hgf₂
  have hfg₁' : ∀ y, f₁ (g₁ y) = y := congrFun hfg₁
  have hfg₂' : ∀ z, f₂ (g₂ z) = z := congrFun hfg₂
  refine ⟨f₂ ∘ f₁, g₁ ∘ g₂, hf₂.comp hf₁, hg₁.comp hg₂, funext fun x ↦ ?_, funext fun z ↦ ?_⟩
  · change g₁ (g₂ (f₂ (f₁ x))) = x; rw [hgf₂', hgf₁']
  · change f₂ (f₁ (g₁ (g₂ z))) = z; rw [hfg₁', hfg₂']

/-- Coordinate reindexing along an equivalence `e : σ ≃ τ` induces a biregular isomorphism between
sets related by `x ∈ A ↔ x ∘ e.symm ∈ B`. -/
theorem AreBiregularlyIsomorphic.congr_equiv (e : σ ≃ τ) {A : Set (σ → K)} {B : Set (τ → K)}
    (hAB : ∀ x : σ → K, x ∈ A ↔ x ∘ e.symm ∈ B) : AreBiregularlyIsomorphic A B := by
  let f : A → B := fun x ↦ ⟨x.val ∘ e.symm, (hAB x.val).mp x.property⟩
  let g : B → A := fun y ↦ ⟨y.val ∘ e, (hAB (y.val ∘ e)).mpr (by
    have hy : (y.val ∘ e) ∘ e.symm = y.val := funext fun j ↦ by simp
    rw [hy]; exact y.property)⟩
  refine ⟨f, g, fun j ↦ IsRegularFunction.coord (e.symm j), fun i ↦ IsRegularFunction.coord (e i),
    funext fun x ↦ Subtype.ext (funext fun i ↦ by simp [f, g]),
    funext fun y ↦ Subtype.ext (funext fun j ↦ by simp [f, g])⟩

/-- Bijective coordinate reindexing `e : σ ≃ τ` gives a biregular isomorphism between the full
coordinate spaces `univ : Set (σ → K)` and `univ : Set (τ → K)`. -/
theorem areBiregularlyIsomorphic_univ_of_equiv (e : σ ≃ τ) :
    AreBiregularlyIsomorphic (univ : Set (σ → K)) (univ : Set (τ → K)) :=
  AreBiregularlyIsomorphic.congr_equiv e fun _ ↦ Iff.rfl

/-- Biregularly isomorphic subsets over a `T1` topological division ring are homeomorphic for the
Euclidean subspace topologies. -/
theorem AreBiregularlyIsomorphic.nonempty_homeomorph [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T1Space K] {A : Set (σ → K)} {B : Set (τ → K)}
    (h : AreBiregularlyIsomorphic A B) : Nonempty (A ≃ₜ B) := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  exact ⟨{
    toFun := f, invFun := g, left_inv := congrFun hgf, right_inv := congrFun hfg
    continuous_toFun := hf.continuous, continuous_invFun := hg.continuous
  }⟩

/-- Biregularly isomorphic subsets have the same nonemptiness status. -/
theorem AreBiregularlyIsomorphic.nonempty_iff {A : Set (σ → K)} {B : Set (τ → K)}
    (h : AreBiregularlyIsomorphic A B) : A.Nonempty ↔ B.Nonempty :=
  let ⟨f, g, _, _, _, _⟩ := h
  ⟨fun ⟨a, ha⟩ ↦ ⟨(f ⟨a, ha⟩).val, (f ⟨a, ha⟩).property⟩, fun ⟨b, hb⟩ ↦ ⟨(g ⟨b, hb⟩).val,
      (g ⟨b, hb⟩).property⟩⟩

/-- Biregularly isomorphic subsets have the same Zariski irreducibility status. -/
theorem AreBiregularlyIsomorphic.isZariskiIrreducible_iff {A : Set (σ → K)} {B : Set (τ → K)}
    (h : AreBiregularlyIsomorphic A B) : IsZariskiIrreducible A ↔ IsZariskiIrreducible B :=
  let ⟨_, _, hf, hg, hgf, hfg⟩ := h
  ⟨fun hA ↦ hf.isZariskiIrreducible_of_surjective hA
      (Function.RightInverse.surjective (congrFun hfg)),
    fun hB ↦ hg.isZariskiIrreducible_of_surjective hB
      (Function.RightInverse.surjective (congrFun hgf))⟩

private lemma transport_zariskiOpenIn_of_biregular {A : Set (σ → K)} {B : Set (τ → K)}
    {f : A → B} {g : B → A} (hf : IsRegularMap f) (hg : IsRegularMap g)
    (hgf : g ∘ f = id) (hfg : f ∘ g = id) {U : Set (σ → K)} (hU : IsZariskiOpenIn U A) :
    let U' : Set (τ → K) := Subtype.val '' (g ⁻¹' (Subtype.val ⁻¹' U))
    IsZariskiOpenIn U' B ∧ (∀ y : B, y.val ∈ U' ↔ (g y).val ∈ U) ∧
      (∀ x : A, x.val ∈ U ↔ (f x).val ∈ U') ∧ AreBiregularlyIsomorphic U U' ∧
      (IsZariskiDenseIn U A → IsZariskiDenseIn U' B) := by
  intro U'
  have hgf' : ∀ x : A, g (f x) = x := congrFun hgf
  have hfg' : ∀ y : B, f (g y) = y := congrFun hfg
  have hU'open : IsZariskiOpenIn U' B := hg.preimage_isZariskiOpenIn hU
  have hmem_g : ∀ y : B, y.val ∈ U' ↔ (g y).val ∈ U := fun y ↦
    ⟨fun ⟨y', hy', heq⟩ ↦ (Subtype.ext heq : y' = y) ▸ hy', fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hmem_f : ∀ x : A, x.val ∈ U ↔ (f x).val ∈ U' := fun x ↦ by rw [hmem_g (f x), hgf' x]
  have hiso : AreBiregularlyIsomorphic U U' := by
    let f' : U → U' := fun x ↦
      ⟨(f (Set.inclusion hU.subset x)).val, (hmem_f (Set.inclusion hU.subset x)).mp x.property⟩
    let g' : U' → U := fun y ↦
      ⟨(g (Set.inclusion hU'open.subset y)).val, (hmem_g
          (Set.inclusion hU'open.subset y)).mp y.property⟩
    refine ⟨f', g',
      (hf.restrict hU.subset).codRestrict fun x ↦ (hmem_f
          (Set.inclusion hU.subset x)).mp x.property,
      (hg.restrict hU'open.subset).codRestrict fun y ↦
        (hmem_g (Set.inclusion hU'open.subset y)).mp y.property, funext fun x ↦ Subtype.ext ?_,
      funext fun y ↦ Subtype.ext ?_⟩
    · have h1 : Set.inclusion hU'open.subset (f' x) = f (Set.inclusion hU.subset x) :=
        Subtype.ext rfl
      change (g (Set.inclusion hU'open.subset (f' x))).val = x.val; rw [h1, hgf']
    · have h1 : Set.inclusion hU.subset (g' y) = g (Set.inclusion hU'open.subset y) :=
        Subtype.ext rfl
      change (f (Set.inclusion hU.subset (g' y))).val = y.val; rw [h1, hfg']
  have hdense : IsZariskiDenseIn U A → IsZariskiDenseIn U' B := fun hUdense ↦ by
    rw [isZariskiDenseIn_iff_forall_zariskiOpenIn_nonempty]
    refine ⟨hU'open.subset, fun V' hV' ⟨b, hbV'⟩ ↦ ?_⟩
    let V : Set (σ → K) := Subtype.val '' (f ⁻¹' (Subtype.val ⁻¹' V'))
    have hVne : V.Nonempty := ⟨(g ⟨b, hV'.subset hbV'⟩).val, g ⟨b, hV'.subset hbV'⟩, by
      change (f (g ⟨b, hV'.subset hbV'⟩)).val ∈ V'; rw [hfg']; exact hbV', rfl⟩
    obtain ⟨a, ⟨a', ha'V', heq⟩, haU⟩ :=
      (isZariskiDenseIn_iff_forall_zariskiOpenIn_nonempty.mp hUdense).2 V
        (hf.preimage_isZariskiOpenIn hV') hVne
    have hfaV' : (f ⟨a, hU.subset haU⟩).val ∈ V' :=
      (Subtype.ext heq : a' = ⟨a, hU.subset haU⟩) ▸ ha'V'
    exact ⟨(f ⟨a, hU.subset haU⟩).val, hfaV', (hmem_f ⟨a, hU.subset haU⟩).mp haU⟩
  exact ⟨hU'open, hmem_g, hmem_f, hiso, hdense⟩

end Biregular

/-! ### 2. Rationality classes of affine varieties -/

section RationalityClasses

variable {K σ τ : Type*} [Field K]

/-- An affine variety `Y ⊆ σ → K` is *rational* if it is a Zariski-irreducible algebraic set
containing a nonempty Zariski-open subset `U` biregularly isomorphic to a nonempty Zariski-open
subset `V` of some affine space `Fin n → K`. -/
@[expose] def IsRationalVariety (Y : Set (σ → K)) : Prop :=
  IsAlgebraicSet K Y ∧ IsZariskiIrreducible Y ∧ ∃ (n : ℕ) (U : Set (σ → K)) (V : Set (Fin n → K)),
    IsZariskiOpenIn U Y ∧ U.Nonempty ∧ IsZariskiOpenIn V univ ∧ V.Nonempty ∧
      AreBiregularlyIsomorphic U V

/-- Definitional equality for `MvPolynomial.IsRationalVariety`. -/
theorem isRationalVariety_def (Y : Set (σ → K)) :
    IsRationalVariety Y = (IsAlgebraicSet K Y ∧ IsZariskiIrreducible Y ∧
      ∃ (n : ℕ) (U : Set (σ → K)) (V : Set (Fin n → K)), IsZariskiOpenIn U Y ∧ U.Nonempty ∧
        IsZariskiOpenIn V univ ∧ V.Nonempty ∧ AreBiregularlyIsomorphic U V) := rfl

@[grind =]
theorem isRationalVariety_iff {Y : Set (σ → K)} :
    IsRationalVariety Y ↔ IsAlgebraicSet K Y ∧ IsZariskiIrreducible Y ∧
      ∃ (n : ℕ) (U : Set (σ → K)) (V : Set (Fin n → K)), IsZariskiOpenIn U Y ∧ U.Nonempty ∧
        IsZariskiOpenIn V univ ∧ V.Nonempty ∧ AreBiregularlyIsomorphic U V := Iff.rfl

/-- Every rational variety is an algebraic set. -/
theorem IsRationalVariety.isAlgebraicSet {Y : Set (σ → K)} (hY : IsRationalVariety Y) :
    IsAlgebraicSet K Y := hY.1

/-- Every rational variety is Zariski-irreducible. -/
theorem IsRationalVariety.isZariskiIrreducible {Y : Set (σ → K)} (hY : IsRationalVariety Y) :
    IsZariskiIrreducible Y := hY.2.1

/-- Every rational variety is nonempty. -/
theorem IsRationalVariety.nonempty {Y : Set (σ → K)} (hY : IsRationalVariety Y) :
    Y.Nonempty := hY.isZariskiIrreducible.nonempty

/-- Rationality of algebraic sets is preserved under biregular isomorphism. -/
theorem IsRationalVariety.of_areBiregularlyIsomorphic {Y : Set (σ → K)} {Z : Set (τ → K)}
    (hY : IsRationalVariety Y) (hZ : IsAlgebraicSet K Z) (hiso : AreBiregularlyIsomorphic Y Z) :
    IsRationalVariety Z := by
  obtain ⟨_, hYirr, n, U, V, hUopen, hUne, hVopen, hVne, hUV⟩ := hY
  have hZirr : IsZariskiIrreducible Z := hiso.isZariskiIrreducible_iff.mp hYirr
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := hiso
  obtain ⟨hU'open, _, _, hUU', _⟩ := transport_zariskiOpenIn_of_biregular hf hg hgf hfg hUopen
  exact ⟨hZ, hZirr, n, _, V, hU'open, hUU'.nonempty_iff.mp hUne, hVopen, hVne, hUU'.symm.trans hUV⟩

/-- Two biregularly isomorphic algebraic sets are rational simultaneously. -/
theorem AreBiregularlyIsomorphic.isRationalVariety_iff {Y : Set (σ → K)} {Z : Set (τ → K)}
    (hY : IsAlgebraicSet K Y) (hZ : IsAlgebraicSet K Z) (hiso : AreBiregularlyIsomorphic Y Z) :
    IsRationalVariety Y ↔ IsRationalVariety Z :=
  ⟨fun h ↦ h.of_areBiregularlyIsomorphic hZ hiso,
    fun h ↦ h.of_areBiregularlyIsomorphic hY hiso.symm⟩

/-- Following Saltman, an affine variety `Y ⊆ σ → K` is *retract rational* if it is an algebraic
set admitting a Zariski-open and Zariski-dense subset `U ⊆ Y` that is a regular retract of a
Zariski-open subset `V ⊆ Fin n → K`. -/
@[expose] def IsRetractRational (Y : Set (σ → K)) : Prop :=
  IsAlgebraicSet K Y ∧ ∃ (n : ℕ) (U : Set (σ → K)) (V : Set (Fin n → K)) (i : U → V) (r : V → U),
    IsZariskiOpenIn U Y ∧ IsZariskiDenseIn U Y ∧ IsZariskiOpenIn V univ ∧
      IsRegularMap i ∧ IsRegularMap r ∧ r ∘ i = id

/-- Definitional equality for `MvPolynomial.IsRetractRational`. -/
theorem isRetractRational_def (Y : Set (σ → K)) :
    IsRetractRational Y = (IsAlgebraicSet K Y ∧
      ∃ (n : ℕ) (U : Set (σ → K)) (V : Set (Fin n → K)) (i : U → V) (r : V → U),
        IsZariskiOpenIn U Y ∧ IsZariskiDenseIn U Y ∧ IsZariskiOpenIn V univ ∧
          IsRegularMap i ∧ IsRegularMap r ∧ r ∘ i = id) := rfl

@[grind =]
theorem isRetractRational_iff {Y : Set (σ → K)} :
    IsRetractRational Y ↔ IsAlgebraicSet K Y ∧
      ∃ (n : ℕ) (U : Set (σ → K)) (V : Set (Fin n → K)) (i : U → V) (r : V → U),
        IsZariskiOpenIn U Y ∧ IsZariskiDenseIn U Y ∧ IsZariskiOpenIn V univ ∧
          IsRegularMap i ∧ IsRegularMap r ∧ r ∘ i = id := Iff.rfl

/-- Every retract rational variety is an algebraic set. -/
theorem IsRetractRational.isAlgebraicSet {Y : Set (σ → K)} (hY : IsRetractRational Y) :
    IsAlgebraicSet K Y := hY.1

/-- Permanence of retract rationality under an open dense biregular embedding
`Y ≃ U_Y ⊆ Ybar` into an algebraic set `Ybar`. -/
theorem IsRetractRational.of_areBiregularlyIsomorphic_zariskiOpenDense {Y : Set (σ → K)}
    {U_Y Ybar : Set (τ → K)} (hY : IsRetractRational Y) (hYbar : IsAlgebraicSet K Ybar)
    (hUY_open : IsZariskiOpenIn U_Y Ybar) (hUY_dense : IsZariskiDenseIn U_Y Ybar)
    (hiso : AreBiregularlyIsomorphic Y U_Y) : IsRetractRational Ybar := by
  obtain ⟨_, n, U, V, i, r, hUopen, hUdense, hVopen, hi, hr, hri⟩ := hY
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := hiso
  obtain ⟨hU'open, _, _, ⟨φ, ψ, hφ, hψ, _, hφψ⟩, hU'dense⟩ :=
    transport_zariskiOpenIn_of_biregular hf hg hgf hfg hUopen
  have hri' : ∀ u, r (i u) = u := congrFun hri
  have hφψ' : ∀ u', φ (ψ u') = u' := congrFun hφψ
  refine ⟨hYbar, n, _, V, i ∘ ψ, φ ∘ r, hU'open.trans hUY_open, (hU'dense hUdense).trans hUY_dense,
    hVopen, hi.comp hψ, hφ.comp hr, funext fun u' ↦ ?_⟩
  change φ (r (i (ψ u'))) = u'; rw [hri', hφψ']

/-- Permanence of retract rationality under a nonempty open biregular embedding `Y ≃ U_Y ⊆ Ybar`
into a Zariski-irreducible algebraic set `Ybar` (e.g. a smooth compactification). -/
theorem IsRetractRational.of_areBiregularlyIsomorphic_zariskiOpen_of_isZariskiIrreducible
    {Y : Set (σ → K)} {U_Y Ybar : Set (τ → K)} (hY : IsRetractRational Y)
    (hYbar : IsAlgebraicSet K Ybar) (hYbar_irr : IsZariskiIrreducible Ybar)
    (hUY_open : IsZariskiOpenIn U_Y Ybar) (hUY_ne : U_Y.Nonempty)
    (hiso : AreBiregularlyIsomorphic Y U_Y) : IsRetractRational Ybar :=
  hY.of_areBiregularlyIsomorphic_zariskiOpenDense hYbar hUY_open
    (hYbar_irr.isZariskiDenseIn_of_isZariskiOpenIn hUY_open hUY_ne) hiso

/-- Retract rationality of algebraic sets is preserved under biregular isomorphism. -/
theorem IsRetractRational.of_areBiregularlyIsomorphic {Y : Set (σ → K)} {Z : Set (τ → K)}
    (hY : IsRetractRational Y) (hZ : IsAlgebraicSet K Z) (hiso : AreBiregularlyIsomorphic Y Z) :
    IsRetractRational Z :=
  hY.of_areBiregularlyIsomorphic_zariskiOpenDense hZ (isZariskiOpenIn_self Z)
    (isZariskiDenseIn_self Z) hiso

/-- Two biregularly isomorphic algebraic sets are retract rational simultaneously. -/
theorem AreBiregularlyIsomorphic.isRetractRational_iff {Y : Set (σ → K)} {Z : Set (τ → K)}
    (hY : IsAlgebraicSet K Y) (hZ : IsAlgebraicSet K Z) (hiso : AreBiregularlyIsomorphic Y Z) :
    IsRetractRational Y ↔ IsRetractRational Z :=
  ⟨fun h ↦ h.of_areBiregularlyIsomorphic hZ hiso,
    fun h ↦ h.of_areBiregularlyIsomorphic hY hiso.symm⟩

/-- An affine variety `Y ⊆ σ → K` is *uniformly retract rational* if it is an algebraic set such
that every point `y₀ : Y` admits a Zariski-open neighborhood `U ⊆ Y` that is a regular retract of a
Zariski-open subset `V ⊆ Fin n → K`. -/
@[expose] def IsUniformlyRetractRational (Y : Set (σ → K)) : Prop :=
  IsAlgebraicSet K Y ∧
    ∀ y₀ : Y, ∃ (n : ℕ) (U : Set (σ → K)) (V : Set (Fin n → K)) (i : U → V) (r : V → U),
      IsZariskiOpenIn U Y ∧ y₀.val ∈ U ∧ IsZariskiOpenIn V univ ∧
        IsRegularMap i ∧ IsRegularMap r ∧ r ∘ i = id

/-- Definitional equality for `MvPolynomial.IsUniformlyRetractRational`. -/
theorem isUniformlyRetractRational_def (Y : Set (σ → K)) :
    IsUniformlyRetractRational Y = (IsAlgebraicSet K Y ∧
      ∀ y₀ : Y, ∃ (n : ℕ) (U : Set (σ → K)) (V : Set (Fin n → K)) (i : U → V) (r : V → U),
        IsZariskiOpenIn U Y ∧ y₀.val ∈ U ∧ IsZariskiOpenIn V univ ∧
          IsRegularMap i ∧ IsRegularMap r ∧ r ∘ i = id) := rfl

@[grind =]
theorem isUniformlyRetractRational_iff {Y : Set (σ → K)} :
    IsUniformlyRetractRational Y ↔ IsAlgebraicSet K Y ∧
      ∀ y₀ : Y, ∃ (n : ℕ) (U : Set (σ → K)) (V : Set (Fin n → K)) (i : U → V) (r : V → U),
        IsZariskiOpenIn U Y ∧ y₀.val ∈ U ∧ IsZariskiOpenIn V univ ∧
          IsRegularMap i ∧ IsRegularMap r ∧ r ∘ i = id := Iff.rfl

/-- Every uniformly retract rational variety is an algebraic set. -/
theorem IsUniformlyRetractRational.isAlgebraicSet {Y : Set (σ → K)}
    (hY : IsUniformlyRetractRational Y) : IsAlgebraicSet K Y := hY.1

/-- Uniform retract rationality of algebraic sets is preserved under biregular isomorphism. -/
theorem IsUniformlyRetractRational.of_areBiregularlyIsomorphic {Y : Set (σ → K)} {Z : Set (τ → K)}
    (hY : IsUniformlyRetractRational Y) (hZ : IsAlgebraicSet K Z)
    (hiso : AreBiregularlyIsomorphic Y Z) : IsUniformlyRetractRational Z := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := hiso
  refine ⟨hZ, fun z₀ ↦ ?_⟩
  obtain ⟨n, U, V, i, r, hUopen, hgz₀, hVopen, hi, hr, hri⟩ := hY.2 (g z₀)
  obtain ⟨hU'open, hmem_g, _, ⟨φ, ψ, hφ, hψ, _, hφψ⟩, _⟩ :=
    transport_zariskiOpenIn_of_biregular hf hg hgf hfg hUopen
  have hri' : ∀ u, r (i u) = u := congrFun hri
  have hφψ' : ∀ u', φ (ψ u') = u' := congrFun hφψ
  refine ⟨n, _, V, i ∘ ψ, φ ∘ r, hU'open, (hmem_g z₀).mpr hgz₀, hVopen, hi.comp hψ, hφ.comp hr,
    funext fun u' ↦ ?_⟩
  change φ (r (i (ψ u'))) = u'; rw [hri', hφψ']

/-- Two biregularly isomorphic algebraic sets are uniformly retract rational simultaneously. -/
theorem AreBiregularlyIsomorphic.isUniformlyRetractRational_iff {Y : Set (σ → K)} {Z : Set (τ → K)}
    (hY : IsAlgebraicSet K Y) (hZ : IsAlgebraicSet K Z) (hiso : AreBiregularlyIsomorphic Y Z) :
    IsUniformlyRetractRational Y ↔ IsUniformlyRetractRational Z :=
  ⟨fun h ↦ h.of_areBiregularlyIsomorphic hZ hiso,
    fun h ↦ h.of_areBiregularlyIsomorphic hY hiso.symm⟩

/-- A real affine variety `Y ⊆ σ → ℝ` is *rationally connected* if it is an algebraic set admitting
a Zariski-open and Zariski-dense subset `U ⊆ Y` such that any two points `y₀, y₁ ∈ U` in the same
Euclidean connected component of `Y` are joined by a regular map `γ : ℝ → Y` with `γ(0) = y₀` and
`γ(1) = y₁`. -/
@[expose] def IsRationallyConnected (Y : Set (σ → ℝ)) : Prop :=
  IsAlgebraicSet ℝ Y ∧ ∃ U : Set (σ → ℝ), ∃ hU : IsZariskiOpenIn U Y, IsZariskiDenseIn U Y ∧
    ∀ (y₀ y₁ : U), connectedComponent (⟨y₀.val, hU.subset y₀.property⟩ : Y) =
      connectedComponent (⟨y₁.val, hU.subset y₁.property⟩ : Y) →
      ∃ γ : ↥(univ : Set (Fin 1 → ℝ)) → Y, IsRegularMap γ ∧
        γ ⟨0, mem_univ _⟩ = ⟨y₀.val, hU.subset y₀.property⟩ ∧
        γ ⟨fun _ ↦ 1, mem_univ _⟩ = ⟨y₁.val, hU.subset y₁.property⟩

/-- Definitional equality for `MvPolynomial.IsRationallyConnected`. -/
theorem isRationallyConnected_def (Y : Set (σ → ℝ)) :
    IsRationallyConnected Y = (IsAlgebraicSet ℝ Y ∧ ∃ U : Set (σ → ℝ), ∃ hU : IsZariskiOpenIn U Y,
      IsZariskiDenseIn U Y ∧
          ∀ (y₀ y₁ : U), connectedComponent (⟨y₀.val, hU.subset y₀.property⟩ : Y) =
        connectedComponent (⟨y₁.val, hU.subset y₁.property⟩ : Y) →
        ∃ γ : ↥(univ : Set (Fin 1 → ℝ)) → Y, IsRegularMap γ ∧
          γ ⟨0, mem_univ _⟩ = ⟨y₀.val, hU.subset y₀.property⟩ ∧
          γ ⟨fun _ ↦ 1, mem_univ _⟩ = ⟨y₁.val, hU.subset y₁.property⟩) := rfl

@[grind =]
theorem isRationallyConnected_iff {Y : Set (σ → ℝ)} :
    IsRationallyConnected Y ↔ IsAlgebraicSet ℝ Y ∧ ∃ U : Set (σ → ℝ), ∃ hU : IsZariskiOpenIn U Y,
      IsZariskiDenseIn U Y ∧
          ∀ (y₀ y₁ : U), connectedComponent (⟨y₀.val, hU.subset y₀.property⟩ : Y) =
        connectedComponent (⟨y₁.val, hU.subset y₁.property⟩ : Y) →
        ∃ γ : ↥(univ : Set (Fin 1 → ℝ)) → Y, IsRegularMap γ ∧
          γ ⟨0, mem_univ _⟩ = ⟨y₀.val, hU.subset y₀.property⟩ ∧
          γ ⟨fun _ ↦ 1, mem_univ _⟩ = ⟨y₁.val, hU.subset y₁.property⟩ := Iff.rfl

/-- Every rationally connected real affine variety is an algebraic set. -/
theorem IsRationallyConnected.isAlgebraicSet {Y : Set (σ → ℝ)} (hY : IsRationallyConnected Y) :
    IsAlgebraicSet ℝ Y := hY.1

/-- Rational connectedness of real algebraic sets is preserved under biregular isomorphism. -/
theorem IsRationallyConnected.of_areBiregularlyIsomorphic {Y : Set (σ → ℝ)} {Z : Set (τ → ℝ)}
    (hY : IsRationallyConnected Y) (hZ : IsAlgebraicSet ℝ Z)
    (hiso : AreBiregularlyIsomorphic Y Z) : IsRationallyConnected Z := by
  obtain ⟨_, U, hUopen, hUdense, hjoin⟩ := hY
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := hiso
  obtain ⟨hU'open, hmem_g, _, _, hU'dense⟩ :=
    transport_zariskiOpenIn_of_biregular hf hg hgf hfg hUopen
  refine ⟨hZ, _, hU'open, hU'dense hUdense, fun z₀ z₁ hcc ↦ ?_⟩
  let z₀Z : Z := ⟨z₀.val, hU'open.subset z₀.property⟩
  let z₁Z : Z := ⟨z₁.val, hU'open.subset z₁.property⟩
  let y₀U : U := ⟨(g z₀Z).val, (hmem_g z₀Z).mp z₀.property⟩
  let y₁U : U := ⟨(g z₁Z).val, (hmem_g z₁Z).mp z₁.property⟩
  have hy₀_eq : (⟨y₀U.val, hUopen.subset y₀U.property⟩ : Y) = g z₀Z := Subtype.ext rfl
  have hy₁_eq : (⟨y₁U.val, hUopen.subset y₁U.property⟩ : Y) = g z₁Z := Subtype.ext rfl
  have hccY : connectedComponent (⟨y₀U.val, hUopen.subset y₀U.property⟩ : Y) =
      connectedComponent (⟨y₁U.val, hUopen.subset y₁U.property⟩ : Y) := by
    rw [hy₀_eq, hy₁_eq]
    have hpre : IsPreconnected (g '' connectedComponent z₀Z) :=
      isPreconnected_connectedComponent.image g hg.continuous.continuousOn
    have hsub : g '' connectedComponent z₀Z ⊆ connectedComponent (g z₀Z) :=
      hpre.subset_connectedComponent ⟨z₀Z, mem_connectedComponent, rfl⟩
    exact connectedComponent_eq (hsub ⟨z₁Z, hcc ▸ mem_connectedComponent, rfl⟩)
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := hjoin y₀U y₁U hccY
  refine ⟨f ∘ γ, hf.comp hγ, ?_, ?_⟩
  · change f (γ ⟨0, mem_univ _⟩) = z₀Z; rw [hγ0, hy₀_eq]; exact congrFun hfg z₀Z
  · change f (γ ⟨fun _ ↦ 1, mem_univ _⟩) = z₁Z; rw [hγ1, hy₁_eq]; exact congrFun hfg z₁Z

/-- Two biregularly isomorphic real algebraic sets are rationally connected simultaneously. -/
theorem AreBiregularlyIsomorphic.isRationallyConnected_iff {Y : Set (σ → ℝ)} {Z : Set (τ → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) (hZ : IsAlgebraicSet ℝ Z) (hiso : AreBiregularlyIsomorphic Y Z) :
    IsRationallyConnected Y ↔ IsRationallyConnected Z :=
  ⟨fun h ↦ h.of_areBiregularlyIsomorphic hZ hiso,
    fun h ↦ h.of_areBiregularlyIsomorphic hY hiso.symm⟩

end RationalityClasses

/-! ### 3. Irreducibility, hierarchy, affine space, and stereographic spheres -/

section IrreducibilityAndSpheres

variable {K σ : Type*} [Field K]

/-- Every nonempty retract rational algebraic set over an infinite field is Zariski-irreducible. -/
theorem IsRetractRational.isZariskiIrreducible [Infinite K] {Y : Set (σ → K)}
    (hY : IsRetractRational Y) (hYne : Y.Nonempty) : IsZariskiIrreducible Y := by
  obtain ⟨_, n, U, V, i, r, _, hUdense, hVopen, _, hr, hri⟩ := hY
  obtain ⟨u₀, hu₀⟩ := hUdense.nonempty_iff.mpr hYne
  have hVirr : IsZariskiIrreducible V :=
    (isZariskiIrreducible_univ (K := K) (σ := Fin n)).isZariskiIrreducible_of_isZariskiOpenIn
      hVopen ⟨(i ⟨u₀, hu₀⟩).val, (i ⟨u₀, hu₀⟩).property⟩
  exact hUdense.isZariskiIrreducible_iff.mp
    (hr.isZariskiIrreducible_of_surjective hVirr (Function.RightInverse.surjective (congrFun hri)))

/-- Every rational variety is retract rational. -/
theorem IsRationalVariety.isRetractRational {Y : Set (σ → K)} (hY : IsRationalVariety Y) :
    IsRetractRational Y := by
  obtain ⟨hYalg, hYirr, n, U, V, hUopen, hUne, hVopen, _, f, g, hf, hg, hgf, _⟩ := hY
  exact ⟨hYalg, n, U, V, f, g, hUopen,
    hYirr.isZariskiDenseIn_of_isZariskiOpenIn hUopen hUne, hVopen, hf, hg, hgf⟩

/-- Every Zariski-irreducible uniformly retract rational variety is retract rational. -/
theorem IsUniformlyRetractRational.isRetractRational_of_isZariskiIrreducible {Y : Set (σ → K)}
    (hY : IsUniformlyRetractRational Y) (hYirr : IsZariskiIrreducible Y) :
    IsRetractRational Y := by
  obtain ⟨y₀, hy₀⟩ := hYirr.nonempty
  obtain ⟨n, U, V, i, r, hUopen, hy₀U, hVopen, hi, hr, hri⟩ := hY.2 ⟨y₀, hy₀⟩
  exact ⟨hY.1, n, U, V, i, r, hUopen,
    hYirr.isZariskiDenseIn_of_isZariskiOpenIn hUopen ⟨y₀, hy₀U⟩, hVopen, hi, hr, hri⟩

/-- Over an infinite field `K`, every finite-dimensional affine space `univ : Set (σ → K)` is a
rational variety. -/
theorem isRationalVariety_univ [Infinite K] [Finite σ] :
    IsRationalVariety (univ : Set (σ → K)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  exact ⟨isAlgebraicSet_univ, isZariskiIrreducible_univ, n, univ, univ, isZariskiOpenIn_self univ,
    univ_nonempty, isZariskiOpenIn_self univ, univ_nonempty,
    areBiregularlyIsomorphic_univ_of_equiv e⟩

/-- Every finite-dimensional affine space `univ : Set (σ → K)` is retract rational. -/
theorem isRetractRational_univ [Finite σ] : IsRetractRational (univ : Set (σ → K)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  obtain ⟨f, g, hf, hg, hgf, _⟩ := areBiregularlyIsomorphic_univ_of_equiv (K := K) e
  exact ⟨isAlgebraicSet_univ, n, univ, univ, f, g, isZariskiOpenIn_self univ,
    isZariskiDenseIn_self univ, isZariskiOpenIn_self univ, hf, hg, hgf⟩

/-- Every finite-dimensional affine space `univ : Set (σ → K)` is uniformly retract rational. -/
theorem isUniformlyRetractRational_univ [Finite σ] :
    IsUniformlyRetractRational (univ : Set (σ → K)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  obtain ⟨f, g, hf, hg, hgf, _⟩ := areBiregularlyIsomorphic_univ_of_equiv (K := K) e
  exact ⟨isAlgebraicSet_univ, fun y₀ ↦
    ⟨n, univ, univ, f, g, isZariskiOpenIn_self univ, y₀.property, isZariskiOpenIn_self univ, hf,
        hg, hgf⟩⟩

/-- Every real affine space `univ : Set (σ → ℝ)` is rationally connected. -/
theorem isRationallyConnected_univ : IsRationallyConnected (univ : Set (σ → ℝ)) := by
  refine ⟨isAlgebraicSet_univ, univ, isZariskiOpenIn_self univ, isZariskiDenseIn_self univ,
    fun y₀ y₁ _ ↦ ?_⟩
  let γ : ↥(univ : Set (Fin 1 → ℝ)) → ↥(univ : Set (σ → ℝ)) :=
    fun t ↦ ⟨fun i ↦ (1 - t.val 0) * y₀.val i + t.val 0 * y₁.val i, mem_univ _⟩
  refine ⟨γ, fun i ↦ (IsRegularFunction.eval_mvPolynomial
      ((1 - X 0) * C (y₀.val i) + X 0 * C (y₁.val i))).congr fun t ↦ by simp [γ],
    Subtype.ext (funext fun i ↦ by simp [γ]), Subtype.ext (funext fun i ↦ by simp [γ])⟩

/-! #### Stereographic charts on unit spheres -/

private lemma northPoleVec_ne_neg (n : ℕ) : TauCeti.northPoleVec n ≠ -TauCeti.northPoleVec n := by
  intro h; have h0 := congrFun h 0; simp [TauCeti.northPoleVec_zero] at h0; linarith

private lemma eval_sum_sq_add_four_ne_zero (n : ℕ) (w : Fin n → ℝ) :
    eval w ((∑ j : Fin n, X j ^ 2) + C 4) ≠ 0 := by
  have hnn : 0 ≤ ∑ j : Fin n, w j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hval : eval w ((∑ j : Fin n, X j ^ 2) + C 4) = (∑ j : Fin n, w j ^ 2) + 4 := by simp
  rw [hval]; linarith

/-- The north-punctured unit sphere `unitSphereLocus n \ {northPoleVec n}` is Zariski-open in
`unitSphereLocus n`. -/
theorem isZariskiOpenIn_unitSphereLocus_sdiff_northPoleVec (n : ℕ) :
    IsZariskiOpenIn (TauCeti.unitSphereLocus n \ {TauCeti.northPoleVec n})
      (TauCeti.unitSphereLocus n) :=
  ⟨{TauCeti.northPoleVec n}, isAlgebraicSet_singleton _, rfl⟩

/-- The south-punctured unit sphere `unitSphereLocus n \ {-northPoleVec n}` is Zariski-open in
`unitSphereLocus n`. -/
theorem isZariskiOpenIn_unitSphereLocus_sdiff_neg_northPoleVec (n : ℕ) :
    IsZariskiOpenIn (TauCeti.unitSphereLocus n \ {-TauCeti.northPoleVec n})
      (TauCeti.unitSphereLocus n) :=
  ⟨{-TauCeti.northPoleVec n}, isAlgebraicSet_singleton _, rfl⟩

private lemma isRegularMap_stereoNorthInv_toSphere (n : ℕ) :
    IsRegularMap (fun w : ↥(univ : Set (Fin n → ℝ)) ↦
      (⟨TauCeti.stereoNorthInv n w.val, TauCeti.stereoNorthInv_mem_unitSphereLocus n w.val,
        TauCeti.stereoNorthInv_ne_northPoleVec n w.val⟩ :
        ↥(TauCeti.unitSphereLocus n \ {TauCeti.northPoleVec n}))) := fun k ↦ by
  let S : MvPolynomial (Fin n) ℝ := ∑ j : Fin n, X j ^ 2
  have hQ : ∀ w : ↥(univ : Set (Fin n → ℝ)), eval w.val (S + C 4) ≠ 0 :=
    fun w ↦ eval_sum_sq_add_four_ne_zero n w.val
  cases k using Fin.cases with
  | zero =>
    exact (IsRegularFunction.div_mvPolynomial (P := S - C 4) hQ).congr
      fun w ↦ by simp [S, TauCeti.stereoNorthInv_zero]
  | succ j =>
    exact (IsRegularFunction.div_mvPolynomial (P := C 4 * X j) hQ).congr
      fun w ↦ by simp [S, TauCeti.stereoNorthInv_succ]

private lemma isRegularMap_stereoSouthInv_toSphere (n : ℕ) :
    IsRegularMap (fun w : ↥(univ : Set (Fin n → ℝ)) ↦
      (⟨TauCeti.stereoSouthInv n w.val, TauCeti.stereoSouthInv_mem_unitSphereLocus n w.val,
        TauCeti.stereoSouthInv_ne_neg_northPoleVec n w.val⟩ :
        ↥(TauCeti.unitSphereLocus n \ {-TauCeti.northPoleVec n}))) := fun k ↦ by
  let S : MvPolynomial (Fin n) ℝ := ∑ j : Fin n, X j ^ 2
  have hQ : ∀ w : ↥(univ : Set (Fin n → ℝ)), eval w.val (S + C 4) ≠ 0 :=
    fun w ↦ eval_sum_sq_add_four_ne_zero n w.val
  cases k using Fin.cases with
  | zero =>
    exact (IsRegularFunction.div_mvPolynomial (P := C 4 - S) hQ).congr
      fun w ↦ by simp [S, TauCeti.stereoSouthInv_zero]
  | succ j =>
    exact (IsRegularFunction.div_mvPolynomial (P := C 4 * X j) hQ).congr
      fun w ↦ by simp [S, TauCeti.stereoSouthInv_succ]

/-- North-pole stereographic projection yields a biregular isomorphism between
`unitSphereLocus n \ {northPoleVec n}` and `univ : Set (Fin n → ℝ)`. -/
theorem areBiregularlyIsomorphic_unitSphereLocus_sdiff_northPoleVec (n : ℕ) :
    AreBiregularlyIsomorphic (TauCeti.unitSphereLocus n \ {TauCeti.northPoleVec n})
      (univ : Set (Fin n → ℝ)) := by
  let f : ↥(TauCeti.unitSphereLocus n \ {TauCeti.northPoleVec n}) → ↥(univ : Set (Fin n → ℝ)) :=
    fun u ↦ ⟨TauCeti.stereoNorthFwd n u.val, mem_univ _⟩
  let g : ↥(univ : Set (Fin n → ℝ)) → ↥(TauCeti.unitSphereLocus n \ {TauCeti.northPoleVec n}) :=
    fun w ↦ ⟨TauCeti.stereoNorthInv n w.val, TauCeti.stereoNorthInv_mem_unitSphereLocus n w.val,
      TauCeti.stereoNorthInv_ne_northPoleVec n w.val⟩
  have hQ : ∀ u : ↥(TauCeti.unitSphereLocus n \ {TauCeti.northPoleVec n}),
      eval u.val (1 - X 0 : MvPolynomial (Fin (n + 1)) ℝ) ≠ 0 := fun u ↦ by
    have hu0 : u.val 0 ≠ 1 :=
      mt (TauCeti.eq_northPoleVec_iff_of_mem_unitSphereLocus u.property.1).mpr u.property.2
    simpa [sub_eq_zero] using hu0.symm
  refine ⟨f, g, fun j ↦ (IsRegularFunction.div_mvPolynomial (P := C 2 * X j.succ) hQ).congr
      fun u ↦ by simp [f, TauCeti.stereoNorthFwd_apply],
    isRegularMap_stereoNorthInv_toSphere n,
    funext fun u ↦ Subtype.ext (TauCeti.stereoNorthInv_stereoNorthFwd u.property.1 u.property.2),
    funext fun w ↦ Subtype.ext (TauCeti.stereoNorthFwd_stereoNorthInv n w.val)⟩

/-- South-pole stereographic projection yields a biregular isomorphism between
`unitSphereLocus n \ {-northPoleVec n}` and `univ : Set (Fin n → ℝ)`. -/
theorem areBiregularlyIsomorphic_unitSphereLocus_sdiff_neg_northPoleVec (n : ℕ) :
    AreBiregularlyIsomorphic (TauCeti.unitSphereLocus n \ {-TauCeti.northPoleVec n})
      (univ : Set (Fin n → ℝ)) := by
  let f : ↥(TauCeti.unitSphereLocus n \ {-TauCeti.northPoleVec n}) → ↥(univ : Set (Fin n → ℝ)) :=
    fun u ↦ ⟨TauCeti.stereoSouthFwd n u.val, mem_univ _⟩
  let g : ↥(univ : Set (Fin n → ℝ)) → ↥(TauCeti.unitSphereLocus n \ {-TauCeti.northPoleVec n}) :=
    fun w ↦ ⟨TauCeti.stereoSouthInv n w.val, TauCeti.stereoSouthInv_mem_unitSphereLocus n w.val,
      TauCeti.stereoSouthInv_ne_neg_northPoleVec n w.val⟩
  have hQ : ∀ u : ↥(TauCeti.unitSphereLocus n \ {-TauCeti.northPoleVec n}),
      eval u.val (1 + X 0 : MvPolynomial (Fin (n + 1)) ℝ) ≠ 0 := fun u h0 ↦ by
    have hu0 : u.val 0 ≠ -1 :=
      mt (TauCeti.eq_neg_northPoleVec_iff_of_mem_unitSphereLocus u.property.1).mpr u.property.2
    simp only [map_add, map_one, eval_X] at h0; exact hu0 (by linarith)
  refine ⟨f, g, fun j ↦ (IsRegularFunction.div_mvPolynomial (P := C 2 * X j.succ) hQ).congr
      fun u ↦ by simp [f, TauCeti.stereoSouthFwd_apply],
    isRegularMap_stereoSouthInv_toSphere n,
    funext fun u ↦ Subtype.ext (TauCeti.stereoSouthInv_stereoSouthFwd u.property.1 u.property.2),
    funext fun w ↦ Subtype.ext (TauCeti.stereoSouthFwd_stereoSouthInv n w.val)⟩

/-- For every `n : ℕ`, the unit sphere `TauCeti.unitSphereLocus n` is uniformly retract
rational via the north- and south-pole stereographic charts. -/
theorem isUniformlyRetractRational_unitSphereLocus (n : ℕ) :
    IsUniformlyRetractRational (TauCeti.unitSphereLocus n) := by
  refine ⟨TauCeti.isAlgebraicSet_unitSphereLocus n, fun y₀ ↦ ?_⟩
  by_cases hnorth : y₀.val = TauCeti.northPoleVec n
  · obtain ⟨f, g, hf, hg, hgf, _⟩ :=
      areBiregularlyIsomorphic_unitSphereLocus_sdiff_neg_northPoleVec n
    exact ⟨n, _, univ, f, g, isZariskiOpenIn_unitSphereLocus_sdiff_neg_northPoleVec n,
      ⟨y₀.property, fun hneg ↦ northPoleVec_ne_neg n (hnorth.symm.trans hneg)⟩,
      isZariskiOpenIn_self univ, hf, hg, hgf⟩
  · obtain ⟨f, g, hf, hg, hgf, _⟩ :=
      areBiregularlyIsomorphic_unitSphereLocus_sdiff_northPoleVec n
    exact ⟨n, _, univ, f, g, isZariskiOpenIn_unitSphereLocus_sdiff_northPoleVec n,
      ⟨y₀.property, hnorth⟩, isZariskiOpenIn_self univ, hf, hg, hgf⟩

/-- For every `1 ≤ n`, the unit sphere `TauCeti.unitSphereLocus n` is Zariski-irreducible. -/
theorem isZariskiIrreducible_unitSphereLocus {n : ℕ} (hn : 1 ≤ n) :
    IsZariskiIrreducible (TauCeti.unitSphereLocus n) := by
  have hcov : TauCeti.unitSphereLocus n ⊆
      (TauCeti.unitSphereLocus n \ {TauCeti.northPoleVec n}) ∪
        (TauCeti.unitSphereLocus n \ {-TauCeti.northPoleVec n}) := fun x hx ↦
    by_cases (fun h : x = TauCeti.northPoleVec n ↦
      Or.inr ⟨hx, fun hneg ↦ northPoleVec_ne_neg n (h.symm.trans hneg)⟩)
      (fun h ↦ Or.inl ⟨hx, h⟩)
  have hinter : ((TauCeti.unitSphereLocus n \ {TauCeti.northPoleVec n}) ∩
      (TauCeti.unitSphereLocus n \ {-TauCeti.northPoleVec n})).Nonempty := by
    let idx : Fin (n + 1) := (⟨0, hn⟩ : Fin n).succ
    let u : Fin (n + 1) → ℝ := Pi.single idx 1
    have hu_mem : u ∈ TauCeti.unitSphereLocus n := by
      rw [TauCeti.mem_unitSphereLocus_iff, Finset.sum_eq_single idx
        (fun k _ hk ↦ by simp [u, Pi.single_eq_of_ne hk]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [u]
    have hu0 : u 0 = 0 := Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm 1
    refine ⟨u, ⟨hu_mem, fun h ↦ ?_⟩, ⟨hu_mem, fun h ↦ ?_⟩⟩
    · have h0 := congrFun h 0; rw [hu0, TauCeti.northPoleVec_zero] at h0; norm_num at h0
    · have h0 := congrFun h 0
      rw [hu0, Pi.neg_apply, TauCeti.northPoleVec_zero] at h0; norm_num at h0
  have hU₁_irr :=
    (areBiregularlyIsomorphic_unitSphereLocus_sdiff_northPoleVec n).isZariskiIrreducible_iff.mpr
      isZariskiIrreducible_univ
  have hU₂_irr :=
    (areBiregularlyIsomorphic_unitSphereLocus_sdiff_neg_northPoleVec n).isZariskiIrreducible_iff.mpr
      isZariskiIrreducible_univ
  exact IsZariskiIrreducible.of_isZariskiOpenIn_union
    (isZariskiOpenIn_unitSphereLocus_sdiff_northPoleVec n)
    (isZariskiOpenIn_unitSphereLocus_sdiff_neg_northPoleVec n) hcov hinter hU₁_irr hU₂_irr

/-- For every `1 ≤ n`, the unit sphere `TauCeti.unitSphereLocus n` is a rational variety. -/
theorem isRationalVariety_unitSphereLocus {n : ℕ} (hn : 1 ≤ n) :
    IsRationalVariety (TauCeti.unitSphereLocus n) :=
  ⟨TauCeti.isAlgebraicSet_unitSphereLocus n, isZariskiIrreducible_unitSphereLocus hn,
    n, TauCeti.unitSphereLocus n \ {TauCeti.northPoleVec n}, univ,
    isZariskiOpenIn_unitSphereLocus_sdiff_northPoleVec n,
    ⟨-TauCeti.northPoleVec n, TauCeti.neg_northPoleVec_mem_unitSphereLocus n,
      (northPoleVec_ne_neg n).symm⟩,
    isZariskiOpenIn_self univ, univ_nonempty,
    areBiregularlyIsomorphic_unitSphereLocus_sdiff_northPoleVec n⟩

/-- For every `1 ≤ n`, the unit sphere `TauCeti.unitSphereLocus n` is retract rational. -/
theorem isRetractRational_unitSphereLocus {n : ℕ} (hn : 1 ≤ n) :
    IsRetractRational (TauCeti.unitSphereLocus n) :=
  (isRationalVariety_unitSphereLocus hn).isRetractRational

/-- For every `1 ≤ n`, the unit sphere `TauCeti.unitSphereLocus n` is rationally connected. -/
theorem isRationallyConnected_unitSphereLocus {n : ℕ} (hn : 1 ≤ n) :
    IsRationallyConnected (TauCeti.unitSphereLocus n) := by
  let U := TauCeti.unitSphereLocus n \ {TauCeti.northPoleVec n}
  have hUopen := isZariskiOpenIn_unitSphereLocus_sdiff_northPoleVec n
  have hUne : U.Nonempty := ⟨-TauCeti.northPoleVec n,
    TauCeti.neg_northPoleVec_mem_unitSphereLocus n, (northPoleVec_ne_neg n).symm⟩
  refine ⟨TauCeti.isAlgebraicSet_unitSphereLocus n, U, hUopen,
    (isZariskiIrreducible_unitSphereLocus hn).isZariskiDenseIn_of_isZariskiOpenIn hUopen hUne,
    fun y₀ y₁ _ ↦ ?_⟩
  let w₀ := TauCeti.stereoNorthFwd n y₀.val
  let w₁ := TauCeti.stereoNorthFwd n y₁.val
  let line : ↥(univ : Set (Fin 1 → ℝ)) → ↥(univ : Set (Fin n → ℝ)) :=
    fun t ↦ ⟨fun j ↦ (1 - t.val 0) * w₀ j + t.val 0 * w₁ j, mem_univ _⟩
  let invMap : ↥(univ : Set (Fin n → ℝ)) → TauCeti.unitSphereLocus n :=
    Set.inclusion hUopen.subset ∘ fun w ↦
      ⟨TauCeti.stereoNorthInv n w.val, TauCeti.stereoNorthInv_mem_unitSphereLocus n w.val,
        TauCeti.stereoNorthInv_ne_northPoleVec n w.val⟩
  refine ⟨invMap ∘ line,
    ((isRegularMap_stereoNorthInv_toSphere n).comp_inclusion hUopen.subset).comp fun j ↦
      (IsRegularFunction.eval_mvPolynomial
        ((1 - X 0) * C (w₀ j) + X 0 * C (w₁ j))).congr fun t ↦ by simp [line],
    Subtype.ext ?_, Subtype.ext ?_⟩
  · change TauCeti.stereoNorthInv n (line ⟨0, mem_univ _⟩).val = y₀.val
    rw [show (line ⟨0, mem_univ _⟩).val = w₀ by funext j; simp [line]]
    exact TauCeti.stereoNorthInv_stereoNorthFwd y₀.property.1 y₀.property.2
  · change TauCeti.stereoNorthInv n (line ⟨fun _ ↦ 1, mem_univ _⟩).val = y₁.val
    rw [show (line ⟨fun _ ↦ 1, mem_univ _⟩).val = w₁ by funext j; simp [line]]
    exact TauCeti.stereoNorthInv_stereoNorthFwd y₁.property.1 y₁.property.2

/-- The zero-sphere `TauCeti.unitSphereLocus 0` is uniformly retract rational. -/
theorem isUniformlyRetractRational_unitSphereLocus_zero :
    IsUniformlyRetractRational (TauCeti.unitSphereLocus 0) :=
  isUniformlyRetractRational_unitSphereLocus 0

/-- The zero-sphere `TauCeti.unitSphereLocus 0` is not retract rational. -/
theorem not_isRetractRational_unitSphereLocus_zero :
    ¬ IsRetractRational (TauCeti.unitSphereLocus 0) :=
  fun h ↦ not_isZariskiIrreducible_unitSphereLocus_zero
    (h.isZariskiIrreducible (TauCeti.unitSphereLocus_nonempty 0))

/-- The zero-sphere `TauCeti.unitSphereLocus 0` is not a rational variety. -/
theorem not_isRationalVariety_unitSphereLocus_zero :
    ¬ IsRationalVariety (TauCeti.unitSphereLocus 0) :=
  fun h ↦ not_isZariskiIrreducible_unitSphereLocus_zero h.isZariskiIrreducible

end IrreducibilityAndSpheres

/-! ### 4. Plane cuspidal cubic and separation witnesses -/

section CuspAndWitnesses

private lemma cusp_div_powers {x y : ℝ} (hc : y ^ 2 = x ^ 3) (hx : x ≠ 0) :
    (y / x) ^ 2 = x ∧ (y / x) ^ 3 = y := by
  refine ⟨by rw [div_pow, hc]; field_simp [hx], ?_⟩
  have h3 : (y / x) ^ 3 = (y / x) ^ 2 * (y / x) := by ring
  rw [h3, div_pow, hc]; field_simp [hx]

/-- The plane cuspidal cubic `{z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}` is a real algebraic set. -/
theorem isAlgebraicSet_cusp : IsAlgebraicSet ℝ {z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3} :=
  isAlgebraicSet_iff_exists_eval_eq_zero.mpr
    ⟨X 1 ^ 2 - X 0 ^ 3, by ext z; simp [sub_eq_zero]⟩

/-- The plane cuspidal cubic `{z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}` is Zariski-irreducible. -/
theorem isZariskiIrreducible_cusp :
    IsZariskiIrreducible {z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3} := by
  let φ : ↥(univ : Set (Fin 1 → ℝ)) → {z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3} :=
    fun t ↦ ⟨![t.val 0 ^ 2, t.val 0 ^ 3], by simp [Set.mem_ofPred_eq]; ring⟩
  have hφ : IsRegularMap φ := fun j ↦ by
    fin_cases j
    · exact (IsRegularFunction.eval_mvPolynomial (X 0 ^ 2)).congr fun t ↦ by simp [φ]
    · exact (IsRegularFunction.eval_mvPolynomial (X 0 ^ 3)).congr fun t ↦ by simp [φ]
  have hsurj : Function.Surjective φ := fun ⟨z, hz⟩ ↦ by
    by_cases hx0 : z 0 = 0
    · have hy0 : z 1 = 0 := sq_eq_zero_iff.mp (by simpa [hx0] using hz)
      exact ⟨⟨0, mem_univ _⟩, Subtype.ext (funext fun j ↦ by fin_cases j <;> simp [φ, hx0, hy0])⟩
    · obtain ⟨h2, h3⟩ := cusp_div_powers hz hx0
      exact ⟨⟨fun _ ↦ z 1 / z 0, mem_univ _⟩,
        Subtype.ext (funext fun j ↦ by fin_cases j <;> assumption)⟩
  exact hφ.isZariskiIrreducible_of_surjective isZariskiIrreducible_univ hsurj

/-- The plane cuspidal cubic `{z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}` is a rational variety. -/
theorem isRationalVariety_cusp : IsRationalVariety {z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3} := by
  let C : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}
  let U : Set (Fin 2 → ℝ) := C \ {0}
  let V : Set (Fin 1 → ℝ) := (univ : Set (Fin 1 → ℝ)) \ {0}
  have hU_xne : ∀ u : U, u.val 0 ≠ 0 := fun u h0 ↦ by
    have h1 : u.val 1 = 0 := sq_eq_zero_iff.mp (by simpa [C, h0] using u.property.1)
    exact u.property.2 (funext fun j ↦ by fin_cases j <;> simp [h0, h1])
  have hU_yne : ∀ u : U, u.val 1 ≠ 0 :=
      fun u h1 ↦ hU_xne u (by simpa [C, h1] using u.property.1.symm)
  let f : U → V := fun u ↦
    ⟨fun _ ↦ u.val 1 / u.val 0, mem_univ _, fun h0 ↦ div_ne_zero (hU_yne u) (hU_xne u)
        (congrFun h0 0)⟩
  let g : V → U := fun t ↦
    ⟨![t.val 0 ^ 2, t.val 0 ^ 3], ⟨by simp [C, Set.mem_ofPred_eq]; ring, fun h0 ↦
      t.property.2 (funext fun i ↦ by
        rw [Fin.eq_zero i]; exact eq_zero_of_pow_eq_zero (congrFun h0 0))⟩⟩
  have hf : IsRegularMap f := fun j ↦ by
    rw [Fin.eq_zero j]
    exact (IsRegularFunction.div_mvPolynomial (P := X 1) (Q := X 0)
      fun u ↦ by simpa using hU_xne u).congr fun u ↦ by simp [f]
  have hg : IsRegularMap g := fun j ↦ by
    fin_cases j
    · exact (IsRegularFunction.eval_mvPolynomial (X 0 ^ 2)).congr fun t ↦ by simp [g]
    · exact (IsRegularFunction.eval_mvPolynomial (X 0 ^ 3)).congr fun t ↦ by simp [g]
  have hiso : AreBiregularlyIsomorphic U V := by
    refine ⟨f, g, hf, hg, funext fun u ↦ Subtype.ext (funext fun j ↦ ?_),
      funext fun t ↦ Subtype.ext (funext fun i ↦ ?_)⟩
    · obtain ⟨h2, h3⟩ := cusp_div_powers u.property.1 (hU_xne u); fin_cases j <;> assumption
    · rw [Fin.eq_zero i]
      have ht0 : t.val 0 ≠ 0 :=
          fun h0 ↦ t.property.2 (funext fun k ↦ by rw [Fin.eq_zero k]; exact h0)
      change t.val 0 ^ 3 / t.val 0 ^ 2 = t.val 0; field_simp [ht0]
  refine ⟨isAlgebraicSet_cusp, isZariskiIrreducible_cusp, 1, U, V,
    ⟨{0}, isAlgebraicSet_singleton 0, rfl⟩, ⟨1, by simp [C], fun h ↦ one_ne_zero (congrFun h 0)⟩,
    ⟨{0}, isAlgebraicSet_singleton 0, rfl⟩,
    ⟨1, mem_univ _, fun h ↦ one_ne_zero (congrFun h 0)⟩, hiso⟩

/-- The plane cuspidal cubic `{z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}` is retract rational. -/
theorem isRetractRational_cusp : IsRetractRational {z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3} :=
  isRationalVariety_cusp.isRetractRational

private lemma not_hasFDerivAt_cusp_retract {f₁ : (Fin 2 → ℝ) → ℝ} {L : (Fin 2 → ℝ) →L[ℝ] ℝ}
    {W Ω : Set (Fin 2 → ℝ)} (hL : HasFDerivAt f₁ L 0) (hf₁0 : f₁ 0 = 0)
    (hW : W ∈ 𝓝 (0 : Fin 2 → ℝ)) (hΩ : Ω ∈ 𝓝 (0 : Fin 2 → ℝ)) (hnonneg : ∀ x ∈ W, 0 ≤ f₁ x)
    (hfix : ∀ t : ℝ, ![t ^ 2, t ^ 3] ∈ Ω → f₁ ![t ^ 2, t ^ 3] = t ^ 2) : False := by
  have hbound : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), ‖f₁ x - f₁ 0 - L (x - 0)‖ ≤ (1 / 4 : ℝ) * ‖x - 0‖ :=
    hL.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 4)
  let a : ℝ := L ![1, 0]; let b : ℝ := L ![0, 1]
  have hL_eval : ∀ x y : ℝ, L ![x, y] = x * a + y * b := fun x y ↦ by
    have hvec : (![x, y] : Fin 2 → ℝ) = x • (![1, 0] : Fin 2 → ℝ) + y • (![0, 1] : Fin 2 → ℝ) :=
      funext fun j ↦ by fin_cases j <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let c : ℝ → (Fin 2 → ℝ) := fun t ↦ ![t ^ 2, t ^ 3]
  have hc_tendsto : Tendsto c (𝓝 (0 : ℝ)) (𝓝 (0 : Fin 2 → ℝ)) := by
    have hc_cont : Continuous c := continuous_pi fun j ↦ by
      fin_cases j
      · simpa [c] using continuous_pow 2
      · simpa [c] using continuous_pow 3
    exact (funext fun j ↦ by fin_cases j <;> simp [c] : c 0 = 0) ▸ hc_cont.tendsto 0
  have habs : Tendsto (abs : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using continuous_abs.tendsto (0 : ℝ)
  have htb : Tendsto (fun t : ℝ ↦ |t| * |b|) (𝓝 0) (𝓝 0) := by
    simpa using habs.mul (tendsto_const_nhds (x := |b|))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp <|
    (hc_tendsto.eventually hΩ).and ((hc_tendsto.eventually hbound).and
      ((habs.eventually (Iio_mem_nhds one_pos)).and
        (htb.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))))
  let t : ℝ := δ₁ / 2
  have ht_pos : 0 < t := half_pos hδ₁_pos
  obtain ⟨hctΩ, hct_bd, ht_lt1, htb_le⟩ := hδ₁ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; dsimp only [t]; linarith)
  have ht1 : t < 1 := by rwa [abs_of_pos ht_pos] at ht_lt1
  have hnorm_ct : ‖c t‖ ≤ t ^ 2 := (pi_norm_le_iff_of_nonneg (sq_nonneg t)).mpr fun j ↦ by
    fin_cases j
    · simp [c, Real.norm_eq_abs]
    · simp only [c, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs,
        abs_pow, abs_of_pos ht_pos]
      calc t ^ 3 = t ^ 2 * t := by ring
        _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left ht1.le (sq_nonneg t)
        _ = t ^ 2 := mul_one _
  have ha_ge : (1 / 2 : ℝ) ≤ a := by
    rw [sub_zero, hfix t hctΩ, hf₁0, sub_zero, hL_eval, Real.norm_eq_abs] at hct_bd
    have hbd' := hct_bd.trans (mul_le_mul_of_nonneg_left hnorm_ct (by norm_num))
    have ht2 : 0 < t ^ 2 := sq_pos_iff.mpr ht_pos.ne'
    rw [show t ^ 2 - (t ^ 2 * a + t ^ 3 * b) = t ^ 2 * (1 - a - t * b) by ring, abs_mul,
      abs_of_pos ht2, mul_comm (1 / 4 : ℝ) (t ^ 2)] at hbd'
    have h2 : 1 - a - t * b ≤ 1 / 4 := (abs_le.mp (le_of_mul_le_mul_left hbd' ht2)).2
    have htb' : t * |b| ≤ 1 / 4 := by rwa [abs_of_pos ht_pos] at htb_le
    have h3 : t * b ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (le_abs_self b) ht_pos.le).trans htb'
    linarith
  let ray : ℝ → (Fin 2 → ℝ) := fun s ↦ ![-s, 0]
  have hray_tendsto : Tendsto ray (𝓝 (0 : ℝ)) (𝓝 (0 : Fin 2 → ℝ)) := by
    have hray_cont : Continuous ray := continuous_pi fun j ↦ by
      fin_cases j
      · simpa [ray] using continuous_neg
      · simpa [ray] using continuous_const
    exact (funext fun j ↦ by fin_cases j <;> simp [ray] : ray 0 = 0) ▸ hray_cont.tendsto 0
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
    ((hray_tendsto.eventually hW).and (hray_tendsto.eventually hbound))
  let s : ℝ := δ₂ / 2
  have hs_pos : 0 < s := half_pos hδ₂_pos
  obtain ⟨hsW, hs_bd⟩ := hδ₂ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; dsimp only [s]; linarith)
  have hnorm_ray : ‖ray s‖ ≤ s := (pi_norm_le_iff_of_nonneg hs_pos.le).mpr fun j ↦ by
    fin_cases j
    · simp only [ray, Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs, abs_neg,
        abs_of_pos hs_pos, le_refl]
    · simp only [ray, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, norm_zero, hs_pos.le]
  rw [sub_zero, hf₁0, sub_zero, hL_eval, Real.norm_eq_abs] at hs_bd
  have hupper : f₁ (ray s) - (-s * a + 0 * b) ≤ (1 / 4 : ℝ) * s :=
    (abs_le.mp (hs_bd.trans (mul_le_mul_of_nonneg_left hnorm_ray (by norm_num)))).2
  have hsa : s * (1 / 2 : ℝ) ≤ s * a := mul_le_mul_of_nonneg_left ha_ge hs_pos.le
  exact (by linarith : f₁ (ray s) < 0).not_ge (hnonneg (ray s) hsW)

/-- The plane cuspidal cubic `{z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}` is not uniformly retract
rational: any local Zariski-open retraction around `(0, 0)` extends to a real-analytic map on a
Euclidean neighborhood of `(0, 0)` fixing `(t^2, t^3)` for small `t`, forcing its first coordinate
to have positive `x`-partial derivative at `(0, 0)` and hence to take negative values at `(-δ, 0)`,
contradicting `x^3 = y^2 ≥ 0` on the cusp. -/
theorem not_isUniformlyRetractRational_cusp :
    ¬ IsUniformlyRetractRational {z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3} := by
  intro h
  let C : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}
  have h0C : (0 : Fin 2 → ℝ) ∈ C := by simp [C]
  obtain ⟨n, U₀, V₀, i₀, r₀, hU₀, h0U₀, hV₀, hi₀, hr₀, hri₀⟩ := h.2 ⟨0, h0C⟩
  obtain ⟨P, Q, hQne, hi₀_eq⟩ := hi₀.exists_common_denominator
  obtain ⟨P', Q', hQ'ne, hr₀_eq⟩ := hr₀.exists_common_denominator
  let I : (Fin 2 → ℝ) → (Fin n → ℝ) := fun x j ↦ eval x (P j) / eval x Q
  let R : (Fin n → ℝ) → (Fin 2 → ℝ) := fun v k ↦ eval v (P' k) / eval v Q'
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ R (I x)
  let f₁ : (Fin 2 → ℝ) → ℝ := fun x ↦ F x 0
  have hI_on : ∀ x : U₀, I x.val = (i₀ x).val := fun x ↦ funext fun j ↦ (hi₀_eq x j).symm
  have hR_on : ∀ v : V₀, R v.val = (r₀ v).val := fun v ↦ funext fun k ↦ (hr₀_eq v k).symm
  have hF_on : ∀ x : U₀, F x.val = x.val := fun x ↦ by
    change R (I x.val) = x.val; rw [hI_on x, hR_on (i₀ x)]
    exact congrArg Subtype.val (congrFun hri₀ x)
  have hI0_V₀ : I 0 ∈ V₀ := by rw [hI_on ⟨0, h0U₀⟩]; exact (i₀ ⟨0, h0U₀⟩).property
  have hI_an : AnalyticAt ℝ I 0 := AnalyticAt.pi fun j ↦
    (AnalyticOnNhd.eval_mvPolynomial (P j) 0 (mem_univ 0)).div
      (AnalyticOnNhd.eval_mvPolynomial Q 0 (mem_univ 0)) (hQne ⟨0, h0U₀⟩)
  have hf₁_an : AnalyticAt ℝ f₁ 0 :=
    ((AnalyticOnNhd.eval_mvPolynomial (P' 0) (I 0) (mem_univ _)).div
      (AnalyticOnNhd.eval_mvPolynomial Q' (I 0) (mem_univ _)) (hQ'ne ⟨I 0, hI0_V₀⟩)).comp hI_an
  obtain ⟨Ω_V, hΩ_V_open, hV₀_eq⟩ := hV₀.exists_isOpen_inter
  have hV₀_open : IsOpen V₀ := by simpa [hV₀_eq] using hΩ_V_open
  obtain ⟨Ω_U, hΩ_U_open, hU₀_eq⟩ := hU₀.exists_isOpen_inter
  refine not_hasFDerivAt_cusp_retract hf₁_an.differentiableAt.hasFDerivAt
    (congrFun (hF_on ⟨0, h0U₀⟩) 0) (hI_an.continuousAt (hV₀_open.mem_nhds hI0_V₀))
    (hΩ_U_open.mem_nhds (hU₀_eq ▸ h0U₀).2) (fun x hxV ↦ ?_) (fun t htΩ ↦ ?_)
  · have hFxC : F x ∈ C := hU₀.subset (by
      change R (I x) ∈ U₀; rw [hR_on ⟨I x, hxV⟩]; exact (r₀ ⟨I x, hxV⟩).property)
    have hcub : 0 ≤ f₁ x ^ 3 := by change 0 ≤ F x 0 ^ 3; rw [← hFxC]; exact sq_nonneg (F x 1)
    by_contra hlt; push Not at hlt
    have hneg : f₁ x ^ 3 < 0 := by
      rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_iff.mpr hlt.ne) hlt
    exact hneg.not_ge hcub
  · have hct_U₀ : ![t ^ 2, t ^ 3] ∈ U₀ :=
      hU₀_eq ▸ ⟨by simp [Set.mem_ofPred_eq]; ring, htΩ⟩
    simpa [f₁] using congrFun (hF_on ⟨![t ^ 2, t ^ 3], hct_U₀⟩) 0

/-- Negative `[Nontrivial]` witness for `AreBiregularlyIsomorphic`: the two-point zero-sphere
`TauCeti.unitSphereLocus 0` is not biregularly isomorphic to the singleton `{(0 : Fin 1 → ℝ)}`. -/
theorem not_areBiregularlyIsomorphic_unitSphereLocus_zero_singleton :
    ¬ AreBiregularlyIsomorphic (TauCeti.unitSphereLocus 0)
      ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) := by
  rintro ⟨f, g, _, _, hgf, _⟩
  let a : TauCeti.unitSphereLocus 0 :=
    ⟨TauCeti.northPoleVec 0, TauCeti.northPoleVec_mem_unitSphereLocus 0⟩
  let b : TauCeti.unitSphereLocus 0 :=
    ⟨-TauCeti.northPoleVec 0, TauCeti.neg_northPoleVec_mem_unitSphereLocus 0⟩
  have hfab : f a = f b := Subtype.ext ((mem_singleton_iff.mp (f a).property).trans
    (mem_singleton_iff.mp (f b).property).symm)
  have hab : a = b := (congrFun hgf a).symm.trans ((congrArg g hfab).trans (congrFun hgf b))
  exact northPoleVec_ne_neg 0 (congrArg Subtype.val hab)

/-- Negative `[Nontrivial]` witness for `IsRationallyConnected`: the closed half-line
`{z : Fin 1 → ℝ | 0 ≤ z 0}` is not rationally connected (since it is not an algebraic set). -/
theorem not_isRationallyConnected_setOf_nonneg :
    ¬ IsRationallyConnected {z : Fin 1 → ℝ | 0 ≤ z 0} :=
  fun h ↦ not_isAlgebraicSet_setOf_nonneg_fin_one ℝ h.isAlgebraicSet

end CuspAndWitnesses

end MvPolynomial

end

namespace PaperLib.Geometry.RetractRational

open MvPolynomial Set Topology

/-! ### 5. Product permanence of uniform retract rationality -/

private lemma isZariskiOpenIn_zariskiProd {K σ τ : Type*} [Field K]
    {U₁ Y₁ : Set (σ → K)} {U₂ Y₂ : Set (τ → K)}
    (hU₁ : IsZariskiOpenIn U₁ Y₁) (hU₂ : IsZariskiOpenIn U₂ Y₂) :
    IsZariskiOpenIn (zariskiProd U₁ U₂) (zariskiProd Y₁ Y₂) := by
  obtain ⟨W₁, hW₁, rfl⟩ := hU₁
  obtain ⟨W₂, hW₂, rfl⟩ := hU₂
  refine ⟨zariskiProd W₁ univ ∪ zariskiProd univ W₂,
    (hW₁.zariskiProd isAlgebraicSet_univ).union (isAlgebraicSet_univ.zariskiProd hW₂), ?_⟩
  ext z
  simp only [mem_zariskiProd_iff, mem_sdiff, mem_union, mem_univ, and_true, true_and]
  tauto

/-- **Product permanence**: the affine product `MvPolynomial.zariskiProd Y₁ Y₂` of two uniformly
retract rational algebraic sets over any field `K` is uniformly retract rational. -/
public theorem isUniformlyRetractRational_zariskiProd {K σ τ : Type*} [Field K]
    {Y₁ : Set (σ → K)} {Y₂ : Set (τ → K)}
    (hY₁ : IsUniformlyRetractRational Y₁) (hY₂ : IsUniformlyRetractRational Y₂) :
    IsUniformlyRetractRational (MvPolynomial.zariskiProd Y₁ Y₂) := by
  rw [isUniformlyRetractRational_iff] at hY₁ hY₂ ⊢
  refine ⟨hY₁.1.zariskiProd hY₂.1, fun p ↦ ?_⟩
  let p₁ : Y₁ := ⟨p.val ∘ Sum.inl, (mem_zariskiProd_iff.mp p.property).1⟩
  let p₂ : Y₂ := ⟨p.val ∘ Sum.inr, (mem_zariskiProd_iff.mp p.property).2⟩
  obtain ⟨n₁, U₁, V₁, i₁, r₁, hU₁, hp₁, hV₁, hi₁, hr₁, hri₁⟩ := hY₁.2 p₁
  obtain ⟨n₂, U₂, V₂, i₂, r₂, hU₂, hp₂, hV₂, hi₂, hr₂, hri₂⟩ := hY₂.2 p₂
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let V : Set (Fin (n₁ + n₂) → K) := (· ∘ e) ⁻¹' MvPolynomial.zariskiProd V₁ V₂
  have hVopen : IsZariskiOpenIn V univ := by
    obtain ⟨W, hW, hVeq⟩ := isZariskiOpenIn_zariskiProd hV₁ hV₂
    refine ⟨(· ∘ e) ⁻¹' W, hW.preimage_comp e, ?_⟩
    ext w
    have hw := congrArg (w ∘ e ∈ ·) hVeq
    simpa [V, mem_zariskiProd_iff] using hw
  let iProd : MvPolynomial.zariskiProd U₁ U₂ → MvPolynomial.zariskiProd V₁ V₂ := fun z ↦
    ⟨Sum.elim (i₁ ⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp z.property).1⟩).val
        (i₂ ⟨z.val ∘ Sum.inr, (mem_zariskiProd_iff.mp z.property).2⟩).val,
      sumElim_mem_zariskiProd_iff.mpr ⟨(i₁ _).property, (i₂ _).property⟩⟩
  have hiProd : IsRegularMap iProd :=
    (hi₁.comp (IsRegularMap.fst_zariskiProd U₁ U₂)).sumElim_zariskiProd
      (hi₂.comp (IsRegularMap.snd_zariskiProd U₁ U₂))
  let rProd : MvPolynomial.zariskiProd V₁ V₂ → MvPolynomial.zariskiProd U₁ U₂ := fun w ↦
    ⟨Sum.elim (r₁ ⟨w.val ∘ Sum.inl, (mem_zariskiProd_iff.mp w.property).1⟩).val
        (r₂ ⟨w.val ∘ Sum.inr, (mem_zariskiProd_iff.mp w.property).2⟩).val,
      sumElim_mem_zariskiProd_iff.mpr ⟨(r₁ _).property, (r₂ _).property⟩⟩
  have hrProd : IsRegularMap rProd :=
    (hr₁.comp (IsRegularMap.fst_zariskiProd V₁ V₂)).sumElim_zariskiProd
      (hr₂.comp (IsRegularMap.snd_zariskiProd V₁ V₂))
  let toV : MvPolynomial.zariskiProd V₁ V₂ → V := fun w ↦
    ⟨w.val ∘ e.symm, by
      change (w.val ∘ e.symm) ∘ e ∈ MvPolynomial.zariskiProd V₁ V₂
      rw [show (w.val ∘ e.symm) ∘ e = w.val from funext fun k ↦ by simp]
      exact w.property⟩
  let fromV : V → MvPolynomial.zariskiProd V₁ V₂ := fun v ↦ ⟨v.val ∘ e, v.property⟩
  have htoV : IsRegularMap toV := fun j ↦ IsRegularFunction.coord (e.symm j)
  have hfromV : IsRegularMap fromV := fun j ↦ IsRegularFunction.coord (e j)
  refine ⟨n₁ + n₂, MvPolynomial.zariskiProd U₁ U₂, V, toV ∘ iProd, rProd ∘ fromV,
    isZariskiOpenIn_zariskiProd hU₁ hU₂, mem_zariskiProd_iff.mpr ⟨hp₁, hp₂⟩, hVopen,
    htoV.comp hiProd, hrProd.comp hfromV, funext fun z ↦ Subtype.ext (funext fun k ↦ ?_)⟩
  have hfv : fromV (toV (iProd z)) = iProd z :=
    Subtype.ext (funext fun j ↦ by change (iProd z).val (e.symm (e j)) = (iProd z).val j; simp)
  change (rProd (fromV (toV (iProd z)))).val k = z.val k
  rw [hfv]
  cases k with
  | inl a =>
    have h1 := congrArg (fun u : U₁ ↦ u.val a)
      (congrFun hri₁ ⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp z.property).1⟩)
    simpa [rProd, iProd, Function.comp_def] using h1
  | inr b =>
    have h2 := congrArg (fun u : U₂ ↦ u.val b)
      (congrFun hri₂ ⟨z.val ∘ Sum.inr, (mem_zariskiProd_iff.mp z.property).2⟩)
    simpa [rProd, iProd, Function.comp_def] using h2

/-! ### 6. Pointwise rational connectedness and sphere witnesses -/

/-- A real affine variety `Y ⊆ σ → ℝ` is *pointwise rationally connected* if it is an algebraic set
such that any two points `y₀, y₁ ∈ Y` in the same Euclidean connected component of `Y` are joined
by a regular map `γ : ℝ → Y` with `γ(0) = y₀` and `γ(1) = y₁`. -/
public def IsPointwiseRationallyConnected {σ : Type*} (Y : Set (σ → ℝ)) : Prop :=
  IsAlgebraicSet ℝ Y ∧
    ∀ y₀ y₁ : Y, connectedComponent y₀ = connectedComponent y₁ →
      ∃ γ : ↥(Set.univ : Set (Fin 1 → ℝ)) → Y, IsRegularMap γ ∧
        γ ⟨0, Set.mem_univ _⟩ = y₀ ∧
        γ ⟨fun _ ↦ 1, Set.mem_univ _⟩ = y₁

/-- Characterization of `PaperLib.Geometry.RetractRational.IsPointwiseRationallyConnected`. -/
public theorem isPointwiseRationallyConnected_iff {σ : Type*} {Y : Set (σ → ℝ)} :
    IsPointwiseRationallyConnected Y ↔
      IsAlgebraicSet ℝ Y ∧
        ∀ y₀ y₁ : Y, connectedComponent y₀ = connectedComponent y₁ →
          ∃ γ : ↥(Set.univ : Set (Fin 1 → ℝ)) → Y, IsRegularMap γ ∧
            γ ⟨0, Set.mem_univ _⟩ = y₀ ∧
            γ ⟨fun _ ↦ 1, Set.mem_univ _⟩ = y₁ := Iff.rfl

/-- Every pointwise rationally connected real affine variety is an algebraic set. -/
public theorem IsPointwiseRationallyConnected.isAlgebraicSet {σ : Type*} {Y : Set (σ → ℝ)}
    (hY : IsPointwiseRationallyConnected Y) : IsAlgebraicSet ℝ Y := hY.1

/-- Every pointwise rationally connected real affine variety is rationally connected (taking the
Zariski-open dense subset `U = Y`). -/
public theorem IsPointwiseRationallyConnected.isRationallyConnected {σ : Type*} {Y : Set (σ → ℝ)}
    (hY : IsPointwiseRationallyConnected Y) : IsRationallyConnected Y :=
  ⟨hY.1, Y, isZariskiOpenIn_self Y, isZariskiDenseIn_self Y, fun y₀ y₁ hcc ↦ hY.2 y₀ y₁ hcc⟩

/-- Pointwise rational connectedness of real algebraic sets is preserved under biregular
isomorphism. -/
public theorem IsPointwiseRationallyConnected.of_areBiregularlyIsomorphic {σ τ : Type*}
    {Y : Set (σ → ℝ)} {Z : Set (τ → ℝ)}
    (hY : IsPointwiseRationallyConnected Y) (hZ : IsAlgebraicSet ℝ Z)
    (hiso : AreBiregularlyIsomorphic Y Z) : IsPointwiseRationallyConnected Z := by
  obtain ⟨f, g, hf, hg, _, hfg⟩ := hiso
  refine ⟨hZ, fun z₀ z₁ hcc ↦ ?_⟩
  have hpre : IsPreconnected (g '' connectedComponent z₀) :=
    isPreconnected_connectedComponent.image g hg.continuous.continuousOn
  have hsub : g '' connectedComponent z₀ ⊆ connectedComponent (g z₀) :=
    hpre.subset_connectedComponent ⟨z₀, mem_connectedComponent, rfl⟩
  have hccY : connectedComponent (g z₀) = connectedComponent (g z₁) :=
    connectedComponent_eq (hsub ⟨z₁, hcc ▸ mem_connectedComponent, rfl⟩)
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := hY.2 (g z₀) (g z₁) hccY
  exact ⟨f ∘ γ, hf.comp hγ,
    by change f (γ ⟨0, mem_univ _⟩) = z₀; rw [hγ0]; exact congrFun hfg z₀,
    by change f (γ ⟨fun _ ↦ 1, mem_univ _⟩) = z₁; rw [hγ1]; exact congrFun hfg z₁⟩

/-- Two biregularly isomorphic real algebraic sets are pointwise rationally connected
simultaneously. -/
public theorem isPointwiseRationallyConnected_iff_of_areBiregularlyIsomorphic {σ τ : Type*}
    {Y : Set (σ → ℝ)} {Z : Set (τ → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) (hZ : IsAlgebraicSet ℝ Z)
    (hiso : AreBiregularlyIsomorphic Y Z) :
    IsPointwiseRationallyConnected Y ↔ IsPointwiseRationallyConnected Z :=
  ⟨fun h ↦ h.of_areBiregularlyIsomorphic hZ hiso,
    fun h ↦ h.of_areBiregularlyIsomorphic hY hiso.symm⟩

/-- Every affine space `Set.univ : Set (σ → ℝ)` is pointwise rationally connected via straight-line
segments. -/
public theorem isPointwiseRationallyConnected_univ {σ : Type*} :
    IsPointwiseRationallyConnected (Set.univ : Set (σ → ℝ)) := by
  refine ⟨isAlgebraicSet_univ, fun y₀ y₁ _ ↦ ?_⟩
  let γ : ↥(Set.univ : Set (Fin 1 → ℝ)) → ↥(Set.univ : Set (σ → ℝ)) :=
    fun t ↦ ⟨fun i ↦ (1 - t.val 0) * y₀.val i + t.val 0 * y₁.val i, mem_univ _⟩
  refine ⟨γ, fun i ↦ ?_, Subtype.ext (funext fun i ↦ by simp [γ]),
    Subtype.ext (funext fun i ↦ by simp [γ])⟩
  exact ((IsRegularFunction.const 1).sub (IsRegularFunction.coord 0)).mul
      (IsRegularFunction.const (y₀.val i)) |>.add
    ((IsRegularFunction.coord 0).mul (IsRegularFunction.const (y₁.val i)))

private lemma exists_regular_line_in_biregular_chart {σ : Type*} {U Y : Set (σ → ℝ)} {n : ℕ}
    (hUY : U ⊆ Y) (hiso : AreBiregularlyIsomorphic U (Set.univ : Set (Fin n → ℝ)))
    {y₀ y₁ : Y} (hy₀ : y₀.val ∈ U) (hy₁ : y₁.val ∈ U) :
    ∃ γ : ↥(Set.univ : Set (Fin 1 → ℝ)) → Y, IsRegularMap γ ∧
      γ ⟨0, Set.mem_univ _⟩ = y₀ ∧ γ ⟨fun _ ↦ 1, Set.mem_univ _⟩ = y₁ := by
  obtain ⟨f, g, _, hg, hgf, _⟩ := hiso
  let w₀ := f ⟨y₀.val, hy₀⟩
  let w₁ := f ⟨y₁.val, hy₁⟩
  let ℓ : ↥(Set.univ : Set (Fin 1 → ℝ)) → ↥(Set.univ : Set (Fin n → ℝ)) :=
    fun t ↦ ⟨fun j ↦ (1 - t.val 0) * w₀.val j + t.val 0 * w₁.val j, mem_univ _⟩
  have hℓ : IsRegularMap ℓ := fun j ↦
    ((IsRegularFunction.const 1).sub (IsRegularFunction.coord 0)).mul
        (IsRegularFunction.const (w₀.val j)) |>.add
      ((IsRegularFunction.coord 0).mul (IsRegularFunction.const (w₁.val j)))
  refine ⟨Set.inclusion hUY ∘ g ∘ ℓ, (hg.comp hℓ).comp_inclusion hUY, ?_, ?_⟩
  · have h0 : ℓ ⟨0, mem_univ _⟩ = w₀ := Subtype.ext (funext fun j ↦ by simp [ℓ])
    change Set.inclusion hUY (g (ℓ ⟨0, mem_univ _⟩)) = y₀
    rw [h0, show g w₀ = ⟨y₀.val, hy₀⟩ from congrFun hgf ⟨y₀.val, hy₀⟩]
  · have h1 : ℓ ⟨fun _ ↦ 1, mem_univ _⟩ = w₁ := Subtype.ext (funext fun j ↦ by simp [ℓ])
    change Set.inclusion hUY (g (ℓ ⟨fun _ ↦ 1, mem_univ _⟩)) = y₁
    rw [h1, show g w₁ = ⟨y₁.val, hy₁⟩ from congrFun hgf ⟨y₁.val, hy₁⟩]

private lemma exists_regular_line_poles_unitSphereLocus {n : ℕ} (hn : 1 ≤ n) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ γ : ↥(Set.univ : Set (Fin 1 → ℝ)) → TauCeti.unitSphereLocus n, IsRegularMap γ ∧
      (γ ⟨0, Set.mem_univ _⟩).val = sgn • TauCeti.northPoleVec n ∧
      (γ ⟨fun _ ↦ 1, Set.mem_univ _⟩).val = (-sgn) • TauCeti.northPoleVec n := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let S : MvPolynomial (Fin 1) ℝ := C 1 - C 2 * X 0
  let Q : MvPolynomial (Fin 1) ℝ := C 1 + S ^ 2
  have hQne : ∀ t : ↥(Set.univ : Set (Fin 1 → ℝ)), eval t.val Q ≠ 0 := fun t ↦ by
    have hpos : 0 < 1 + (1 - 2 * t.val 0) ^ 2 := by positivity
    simpa [Q, S] using hpos.ne'
  let i₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩
  have hmem : ∀ t : ↥(Set.univ : Set (Fin 1 → ℝ)),
      (fun j : Fin (n + 1) ↦
        if j = 0 then eval t.val (C (2 * sgn) * S) / eval t.val Q
        else if j = i₁ then eval t.val (S ^ 2 - C 1) / eval t.val Q else 0) ∈
      TauCeti.unitSphereLocus n := fun t ↦ by
    rw [TauCeti.mem_unitSphereLocus_iff]
    let s := 1 - 2 * t.val 0
    have hsum : ∑ j : Fin (n + 1),
        (if j = 0 then 2 * sgn * s / (1 + s ^ 2)
          else if j = i₁ then (s ^ 2 - 1) / (1 + s ^ 2) else (0 : ℝ)) ^ 2 =
        (2 * sgn * s / (1 + s ^ 2)) ^ 2 + ((s ^ 2 - 1) / (1 + s ^ 2)) ^ 2 := by
      rcases n with _ | m
      · omega
      · have hi₁ : i₁ = (0 : Fin (m + 1)).succ := rfl
        simp only [Fin.sum_univ_succ, Fin.succ_ne_zero, ↓reduceIte, hi₁, Fin.succ_inj,
          zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
    have hval : (2 * sgn * s / (1 + s ^ 2)) ^ 2 + ((s ^ 2 - 1) / (1 + s ^ 2)) ^ 2 = 1 := by
      have hden : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp
      linear_combination 4 * s ^ 2 * hsgn2
    simpa [Q, S, s] using hsum.trans hval
  let γ : ↥(Set.univ : Set (Fin 1 → ℝ)) → TauCeti.unitSphereLocus n :=
    fun t ↦ ⟨_, hmem t⟩
  have hγreg : IsRegularMap γ := fun j ↦ by
    by_cases hj0 : j = 0
    · subst hj0
      exact (IsRegularFunction.div_mvPolynomial (P := C (2 * sgn) * S) hQne).congr
        fun t ↦ by simp [γ]
    · by_cases hj1 : j = i₁
      · subst hj1
        exact (IsRegularFunction.div_mvPolynomial (P := S ^ 2 - C 1) hQne).congr
          fun t ↦ by simp [γ, hj0]
      · exact (IsRegularFunction.const 0).congr fun t ↦ by simp [γ, hj0, hj1]
  refine ⟨γ, hγreg, funext fun j ↦ ?_, funext fun j ↦ ?_⟩
  · cases j using Fin.cases with
    | zero =>
      simp only [γ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, TauCeti.northPoleVec_zero]
      simp [Q, S]; ring
    | succ k =>
      simp only [γ, Fin.succ_ne_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        TauCeti.northPoleVec_succ, mul_zero]
      split_ifs <;> simp [Q, S]
  · cases j using Fin.cases with
    | zero =>
      simp only [γ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, TauCeti.northPoleVec_zero]
      simp [Q, S]; ring
    | succ k =>
      simp only [γ, Fin.succ_ne_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        TauCeti.northPoleVec_succ, mul_zero]
      split_ifs
      · simp [Q, S]; norm_num
      · simp

/-- Every unit sphere `TauCeti.unitSphereLocus n` (`n : ℕ`, including `n = 0`) is unconditionally
pointwise rationally connected. -/
public theorem isPointwiseRationallyConnected_unitSphereLocus (n : ℕ) :
    IsPointwiseRationallyConnected (TauCeti.unitSphereLocus n) := by
  refine ⟨(isUniformlyRetractRational_unitSphereLocus n).isAlgebraicSet, fun y₀ y₁ hcc ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hxy : y₀ = y₁
    · subst hxy
      exact ⟨fun _ ↦ y₀, IsRegularMap.const y₀, rfl, rfl⟩
    · exfalso
      have h0 : y₀.val 0 ^ 2 = 1 := by
        have h := TauCeti.mem_unitSphereLocus_iff.mp y₀.property
        rwa [Fin.sum_univ_one] at h
      have h1 : y₁.val 0 ^ 2 = 1 := by
        have h := TauCeti.mem_unitSphereLocus_iff.mp y₁.property
        rwa [Fin.sum_univ_one] at h
      have hne0 : y₀.val 0 ≠ y₁.val 0 := fun heq ↦
        hxy (Subtype.ext (funext fun j ↦ by rw [Fin.eq_zero j]; exact heq))
      have hcases0 : y₀.val 0 = 1 ∨ y₀.val 0 = -1 := sq_eq_one_iff.mp h0
      have hcases1 : y₁.val 0 = 1 ∨ y₁.val 0 = -1 := sq_eq_one_iff.mp h1
      let Upos : Set (TauCeti.unitSphereLocus 0) := {z | 0 < z.val 0}
      have hclopen : IsClopen Upos := by
        refine ⟨?_, isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtypeVal)⟩
        have heq_cl : Upos = {z : TauCeti.unitSphereLocus 0 | 0 ≤ z.val 0} := by
          ext z
          have hz : z.val 0 = 1 ∨ z.val 0 = -1 := sq_eq_one_iff.mp (by
            have h := TauCeti.mem_unitSphereLocus_iff.mp z.property
            rwa [Fin.sum_univ_one] at h)
          rcases hz with hz | hz <;> (simp only [Upos, Set.mem_ofPred_eq, hz]; norm_num)
        rw [heq_cl]
        exact isClosed_le continuous_const ((continuous_apply 0).comp continuous_subtypeVal)
      rcases hcases0 with hy0 | hy0 <;> rcases hcases1 with hy1 | hy1
      · exact hne0 (hy0.trans hy1.symm)
      · have hsub := hclopen.connectedComponent_subset (show y₀ ∈ Upos by simp [Upos, hy0])
        have hy1_in : y₁ ∈ Upos := hsub (hcc ▸ mem_connectedComponent)
        linarith [show 0 < y₁.val 0 from hy1_in]
      · have hsub := hclopen.connectedComponent_subset (show y₁ ∈ Upos by simp [Upos, hy1])
        have hy0_in : y₀ ∈ Upos := hsub (hcc.symm ▸ mem_connectedComponent)
        linarith [show 0 < y₀.val 0 from hy0_in]
      · exact hne0 (hy0.trans hy1.symm)
  · by_cases hN : y₀.val ≠ TauCeti.northPoleVec n ∧ y₁.val ≠ TauCeti.northPoleVec n
    · exact exists_regular_line_in_biregular_chart sdiff_subset
        (areBiregularlyIsomorphic_unitSphereLocus_sdiff_northPoleVec n)
        ⟨y₀.property, hN.1⟩ ⟨y₁.property, hN.2⟩
    · by_cases hS : y₀.val ≠ -TauCeti.northPoleVec n ∧ y₁.val ≠ -TauCeti.northPoleVec n
      · exact exists_regular_line_in_biregular_chart sdiff_subset
          (areBiregularlyIsomorphic_unitSphereLocus_sdiff_neg_northPoleVec n)
          ⟨y₀.property, hS.1⟩ ⟨y₁.property, hS.2⟩
      · by_cases hsame : y₀ = y₁
        · subst hsame
          exact ⟨fun _ ↦ y₀, IsRegularMap.const y₀, rfl, rfl⟩
        · have hpoles : (y₀.val = TauCeti.northPoleVec n ∧ y₁.val = -TauCeti.northPoleVec n) ∨
              (y₀.val = -TauCeti.northPoleVec n ∧ y₁.val = TauCeti.northPoleVec n) := by
            have hN' : y₀.val = TauCeti.northPoleVec n ∨ y₁.val = TauCeti.northPoleVec n := by
              by_contra hc; push Not at hc; exact hN hc
            have hS' : y₀.val = -TauCeti.northPoleVec n ∨ y₁.val = -TauCeti.northPoleVec n := by
              by_contra hc; push Not at hc; exact hS hc
            have hne_poles : TauCeti.northPoleVec n ≠ -TauCeti.northPoleVec n := fun heq ↦ by
              have h0 := congrFun heq 0
              simp [TauCeti.northPoleVec_zero] at h0; linarith
            rcases hN' with h0N | h1N <;> rcases hS' with h0S | h1S
            · exact absurd (h0N.symm.trans h0S) hne_poles
            · exact Or.inl ⟨h0N, h1S⟩
            · exact Or.inr ⟨h0S, h1N⟩
            · exact absurd (h1N.symm.trans h1S) hne_poles
          rcases hpoles with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_regular_line_poles_unitSphereLocus hn 1 (Or.inl rfl)
            exact ⟨γ, hγ, Subtype.ext (hγ0.trans (by simpa using h0.symm)),
              Subtype.ext (hγ1.trans (by simpa using h1.symm))⟩
          · obtain ⟨γ, hγ, hγ0, hγ1⟩ :=
              exists_regular_line_poles_unitSphereLocus hn (-1) (Or.inr rfl)
            exact ⟨γ, hγ, Subtype.ext (hγ0.trans (by simpa using h0.symm)),
              Subtype.ext (hγ1.trans (by simpa using h1.symm))⟩

/-- The zero-sphere `TauCeti.unitSphereLocus 0` is rationally connected. -/
public theorem isRationallyConnected_unitSphereLocus_zero :
    IsRationallyConnected (TauCeti.unitSphereLocus 0) :=
  (isPointwiseRationallyConnected_unitSphereLocus 0).isRationallyConnected

end PaperLib.Geometry.RetractRational
