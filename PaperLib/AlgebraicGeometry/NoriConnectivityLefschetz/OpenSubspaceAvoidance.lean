/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SmoothAvoidance
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.Topology.Category.TopPair
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Homology.ShortComplex.LeftHomology
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.Singular.Basic
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.DirectedUnion
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Relative
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Singular.Straightening
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv

/-!
# Smooth Avoidance and Relative Homology Vanishing on Open Subspaces

This module extends the real-differentiable avoidance and homology-vanishing machinery from
`SmoothAvoidance` over `ℚ` on `E` to arbitrary open subspaces `O ⊆ E` and arbitrary coefficient
rings `R`:

1. **Open convex subspace avoidance**: for a nonempty open convex subset `C ⊆ E` and a subset `Z`
   with `IsOpen (C \ Z)` and `CoveredByDiff Z m`, `C \ Z` is path-connected when
   `m + 2 ≤ dim_ℝ E`, has vanishing singular homology `H_p(C \ Z; R) = 0` for `1 ≤ p` when
   `m + p + 2 ≤ dim_ℝ E`, and satisfies relative homology vanishing `H_q(C, C \ Z; R) = 0` for
   all `C` (including `C = ∅`) when `m + q < dim_ℝ E` over any ring `R`.
2. **Finite unions of open convex sets**: by induction on the number of convex open pieces via
   the relative Mayer–Vietoris sequence of two pairs
   (`TopCat.isZero_singularHomology_ofInclusion_union`), `H_q(⋃ i, C_i, (⋃ i, C_i) \ Z; R) = 0`
   whenever `m + q < dim_ℝ E`.
3. **Arbitrary open subspaces via directed union of Euclidean balls**: expressing `(O, O \ Z)` as
   the filtered colimit of `(U_F, U_F \ Z)` over finite collections `F` of open Euclidean balls in
   `O` (`TopPair.isColimitMapCoconeSingularHomology`), `H_q(O, O \ Z; R) = 0` whenever
   `m + q < dim_ℝ E`, inducing epimorphisms on `H_q(-; R)` for `m + q < dim_ℝ E` and
   isomorphisms on `H_q(-; R)` for `m + q + 1 < dim_ℝ E`.

## Main declarations

* `AlgebraicGeometry.pathConnectedSpace_openConvex_sdiff_of_coveredByDiff`:
  codimension-2 path-connectedness of `C \ Z` for nonempty open convex `C`.
* `AlgebraicGeometry.isZero_singularHomology_openConvex_sdiff_of_coveredByDiff`:
  vanishing of `H_p(C \ Z; R)` for `1 ≤ p` and `m + p + 2 ≤ dim_ℝ E` over any ring `R`.
* `AlgebraicGeometry.isZero_relHomology_openConvex_of_coveredByDiff`:
  vanishing of `H_q(C, C \ Z; R)` for open convex `C` and `m + q < dim_ℝ E` over any ring `R`.
* `AlgebraicGeometry.isZero_relHomology_finUnion_openConvex_of_coveredByDiff`:
  vanishing of `H_q(⋃ i, C_i, (⋃ i, C_i) \ Z; R)` for finite unions of open convex sets.
* `AlgebraicGeometry.isZero_relHomology_of_isOpen_of_coveredByDiff`,
  `AlgebraicGeometry.isZero_relHomology_of_isOpen_of_isClosed`,
  `AlgebraicGeometry.isZero_relHomology_subtype_of_isOpen_of_coveredByDiff`:
  vanishing of `H_q(O, O \ Z; R)` for arbitrary open subsets `O ⊆ E`.
* `AlgebraicGeometry.epi_singularHomologyMap_inclusion_of_isOpen_of_coveredByDiff`,
  `AlgebraicGeometry.isIso_singularHomologyMap_inclusion_of_isOpen_of_coveredByDiff`:
  surjectivity and isomorphism on `H_q(-; R)` for the inclusion `O \ Z ↪ O`.

## References

* Yuliy Baryshnikov, Joseph Root, *A Topological Proof of The Gibbard-Satterthwaite Theorem*,
  arXiv:2309.03123 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology AlgebraicTopology Convexity
open scoped Simplicial

namespace AlgebraicGeometry

universe u

/-! ### Section 1: Generic-cone avoidance and homology vanishing on open convex subsets -/

section OpenConvexAvoidance

/-- For a subset `Z ⊆ E` with `CoveredByDiff Z m` and a `p`-simplex with vertices
`v : Fin (p + 1) → E` whose convex hull avoids `Z`, the set of bad cone apexes
`{w ∈ E | ∃ x ∈ conv(v), segment ℝ w x ∩ Z ≠ ∅}` is `CoveredByDiff` of dimension `m + p + 1`. -/
private lemma coveredByDiff_coneShadow {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {m : ℕ} (hZ : CoveredByDiff Z m) {p : ℕ} (v : Fin (p + 1) → E)
    (hconv : ∀ t : StdSimplex ℝ (Fin (p + 1)),
      (∑ i, t.weights i • v i) ∉ Z) :
    CoveredByDiff
      ({w | ∃ t : StdSimplex ℝ (Fin (p + 1)),
        ∃ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • w + r • (∑ i, t.weights i • v i) ∈ Z} : Set E)
      (m + p + 1) := by
  let aff : (Fin p → ℝ) → E := fun u ↦
    (∑ j : Fin p, u j • v j.castSucc) + (1 - ∑ j : Fin p, u j) • v (Fin.last p)
  have haff_diff : Differentiable ℝ aff := by
    have h1 : Differentiable ℝ (fun u : Fin p → ℝ ↦ ∑ j : Fin p, u j • v j.castSucc) :=
      Differentiable.fun_sum fun j _ ↦
        (differentiable_apply j).smul (differentiable_const _)
    have h2 : Differentiable ℝ (fun u : Fin p → ℝ ↦ (1 - ∑ j : Fin p, u j) • v (Fin.last p)) :=
      ((differentiable_const _).sub
        (Differentiable.fun_sum fun j _ ↦ differentiable_apply j)).smul (differentiable_const _)
    exact h1.add h2
  let tDom : Set (E × (Fin p → ℝ) × ℝ) :=
    (Set.univ : Set E) ×ˢ ((Set.univ : Set (Fin p → ℝ)) ×ˢ Set.Iio (1 : ℝ))
  let dom : Set (E × (Fin p → ℝ) × ℝ) :=
    Z ×ˢ ((Set.univ : Set (Fin p → ℝ)) ×ˢ Set.Iio (1 : ℝ))
  let Ψ : (E × (Fin p → ℝ) × ℝ) → E := fun q ↦
    (1 - q.2.2)⁻¹ • (q.1 - q.2.2 • aff q.2.1)
  have hΨ_diff : DifferentiableOn ℝ Ψ tDom := by
    have hinv : DifferentiableOn ℝ (fun q : E × (Fin p → ℝ) × ℝ ↦ (1 - q.2.2)⁻¹) tDom :=
      ((differentiableOn_const 1).sub
        (differentiable_snd.comp differentiable_snd).differentiableOn).inv
        fun q hq ↦ sub_ne_zero.2 (ne_of_gt hq.2.2)
    have hfcomp : DifferentiableOn ℝ (fun q : E × (Fin p → ℝ) × ℝ ↦ q.1) tDom :=
      differentiable_fst.differentiableOn
    have haffcomp : DifferentiableOn ℝ
        (fun q : E × (Fin p → ℝ) × ℝ ↦ q.2.2 • aff q.2.1) tDom :=
      (differentiable_snd.comp differentiable_snd).differentiableOn.smul
        (haff_diff.comp (differentiable_fst.comp differentiable_snd)).differentiableOn
    exact hinv.smul (hfcomp.sub haffcomp)
  have hp1 : CoveredByDiff ((Set.univ : Set (Fin p → ℝ)) ×ˢ Set.Iio (1 : ℝ)) (p + 1) :=
    (CoveredByDiff.of_finrank_le (Set.univ : Set (Fin p → ℝ))
      (by simp)).prod
      (CoveredByDiff.of_finrank_le (Set.Iio (1 : ℝ)) (by simp))
  have hdom_cov : CoveredByDiff dom (m + p + 1) := by
    simpa [add_assoc] using hZ.prod hp1
  have hdom_sub : dom ⊆ tDom :=
    Set.prod_mono (Set.subset_univ _) (Set.prod_mono Set.Subset.rfl Set.Subset.rfl)
  refine (hdom_cov.image_differentiableOn hΨ_diff hdom_sub).mono ?_
  rintro w ⟨t, r, ⟨hr0, hr1⟩, hmem⟩
  have hr_lt : r < 1 := by
    refine lt_of_le_of_ne hr1 ?_
    rintro rfl
    simp only [sub_self, zero_smul, zero_add, one_smul] at hmem
    exact hconv t hmem
  let z : E := (1 - r) • w + r • (∑ i, t.weights i • v i)
  let u : Fin p → ℝ := fun j ↦ t.weights j.castSucc
  have hsum : ∑ i : Fin (p + 1), t.weights i • v i = aff u := by
    rw [Fin.sum_univ_castSucc]
    have hlast : t.weights (Fin.last p) = 1 - ∑ j : Fin p, u j := by
      have htot := t.total
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_castSucc] at htot
      linarith
    simp [aff, u, hlast]
  refine ⟨(z, u, r), ⟨hmem, trivial, hr_lt⟩, ?_⟩
  simp only [Ψ, z, ← hsum, add_sub_cancel_right]
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 (ne_of_gt hr_lt)), one_smul]

/-- **Open convex codimension-2 path-connectedness**: if `C ⊆ E` is nonempty, open, and convex,
`C \ Z` is open, `CoveredByDiff Z m`, and `m + 2 ≤ dim_ℝ E`, then `C \ Z` is path-connected
(any two points `x, y ∈ C \ Z` are joined via a two-segment path through a generic apex `v₀`
outside the `(m + 1)`-dimensional cone shadows of `{x}` and `{y}`). -/
theorem pathConnectedSpace_openConvex_sdiff_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C Z : Set E} (hCopen : IsOpen C) (hCconv : Convex ℝ C) (hCne : C.Nonempty)
    (hCZ : IsOpen (C \ Z)) {m : ℕ} (hcov : CoveredByDiff Z m)
    (hm : m + 2 ≤ Module.finrank ℝ E) :
    PathConnectedSpace ↥(C \ Z) := by
  obtain ⟨x₀, hx₀C, hx₀Z⟩ := hcov.exists_notMem_of_isOpen (by omega) hCopen hCne
  have hCZne : (C \ Z).Nonempty := ⟨x₀, hx₀C, hx₀Z⟩
  refine PathConnectedSpace.mk ⟨⟨x₀, hx₀C, hx₀Z⟩⟩ fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
  let bad (z : E) : Set E :=
    {w | ∃ t : StdSimplex ℝ (Fin 1),
      ∃ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • w + r • (∑ i, t.weights i • (fun _ ↦ z) i) ∈ Z}
  have hbad_cov : ∀ z ∉ Z, CoveredByDiff (bad z) (m + 0 + 1) := fun z hz ↦
    coveredByDiff_coneShadow hcov (fun _ : Fin 1 ↦ z) fun t ↦ by
      have ht : t.weights 0 = 1 := by
        have htot := t.total
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at htot
        exact htot
      simpa [Fin.sum_univ_one, ht] using hz
  obtain ⟨v₀, hv₀CZ, hv₀⟩ :=
    ((hbad_cov x hx.2).union (hbad_cov y hy.2)).exists_notMem_of_isOpen (by omega) hCZ hCZne
  have hseg : ∀ (z : E), z ∈ C → v₀ ∉ bad z →
      ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • v₀ + r • z ∈ C \ Z := by
    intro z hzC hbad r hr
    refine ⟨hCconv hv₀CZ.1 hzC (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r), fun hmem ↦ ?_⟩
    refine hbad ⟨StdSimplex.single 0, r, hr, ?_⟩
    simpa [Fin.sum_univ_one] using hmem
  have hvx : ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • v₀ + r • x ∈ C \ Z :=
    hseg x hx.1 (fun h ↦ hv₀ (Or.inl h))
  have hvy : ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • v₀ + r • y ∈ C \ Z :=
    hseg y hy.1 (fun h ↦ hv₀ (Or.inr h))
  let γ₁ : Path (⟨v₀, hv₀CZ⟩ : ↥(C \ Z)) ⟨x, hx⟩ :=
    { toFun := fun t ↦ ⟨(1 - (t : ℝ)) • v₀ + (t : ℝ) • x, hvx t t.property⟩
      continuous_toFun := by fun_prop
      source' := by apply Subtype.ext; simp
      target' := by apply Subtype.ext; simp }
  let γ₂ : Path (⟨v₀, hv₀CZ⟩ : ↥(C \ Z)) ⟨y, hy⟩ :=
    { toFun := fun t ↦ ⟨(1 - (t : ℝ)) • v₀ + (t : ℝ) • y, hvy t t.property⟩
      continuous_toFun := by fun_prop
      source' := by apply Subtype.ext; simp
      target' := by apply Subtype.ext; simp }
  exact ⟨γ₁.symm.trans γ₂⟩

/-- The trivial `ConvexRetract` presenting a real normed space `E` as its own convex carrier. -/
private def selfConvexRetract (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TauCeti.ConvexRetract E E where
  carrier := Set.univ
  convex := convex_univ
  embed := ContinuousMap.id E
  embed_mem _ := trivial
  retraction := ⟨Subtype.val, continuous_subtypeVal⟩
  retraction_embed _ := rfl

/-- The affine subcomplex of `TopCat.toSSet.obj (TopCat.of ↥U)` consisting of singular simplices
in `U ⊆ E` that are affine in `E`, with vertices satisfying `P`. -/
private def affineSubcomplex {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (P : ∀ {n : SimplexCategoryᵒᵖ},
      (Fin (n.unop.len + 1) → ↥U) → Prop)
    (hP : ∀ {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (v : Fin (n.unop.len + 1) → ↥U),
      P v → P (v ∘ θ.unop.toOrderHom)) :
    (TopCat.toSSet.obj (TopCat.of ↥U)).Subcomplex where
  obj n := { σ | (∀ t, ((TopCat.of ↥U).toSSetObjEquiv n σ t).val =
        (selfConvexRetract E).affineSimplex
          (fun i ↦ ((TopCat.of ↥U).toSSetObjEquiv n σ (.single i)).val) t) ∧
      P (fun i ↦ (TopCat.of ↥U).toSSetObjEquiv n σ (.single i)) }
  map {n m} θ σ hσ := by
    have hnat (t) : (TopCat.of ↥U).toSSetObjEquiv m ((TopCat.toSSet.obj (TopCat.of ↥U)).map θ σ) t =
        (TopCat.of ↥U).toSSetObjEquiv n σ (t.map θ.unop.toOrderHom) :=
      TopCat.toSSetObjEquiv_naturality_apply θ.unop σ t
    have hverts : (fun i ↦ (TopCat.of ↥U).toSSetObjEquiv m
        ((TopCat.toSSet.obj (TopCat.of ↥U)).map θ σ) (.single i)) =
        (fun i ↦ (TopCat.of ↥U).toSSetObjEquiv n σ (.single i)) ∘ θ.unop.toOrderHom := by
      ext i
      rw [hnat, StdSimplex.map_single]
      rfl
    refine ⟨fun t ↦ ?_, ?_⟩
    · rw [hnat, hσ.1, (selfConvexRetract E).affineSimplex_map]
      congr 1
      ext i
      exact (congrFun (congrArg (fun f j ↦ (f j).val) hverts) i).symm
    · rw [hverts]
      exact hP θ _ hσ.2

/-- A chain map `φ : K ⟶ L` in `ModuleCat R` which is an isomorphism in degree `p ≥ 1` and a
monomorphism in degree `p - 1` (for `ComplexShape.down ℕ`) induces an epimorphism on `H_p`. -/
private lemma epi_homologyMap_of_isIso_of_mono {R : Type u} [Ring R]
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L) {p : ℕ} (hp : 1 ≤ p)
    (hiso : IsIso (φ.f p)) (hmono : Mono (φ.f (p - 1))) :
    Epi (HomologicalComplex.homologyMap φ p) := by
  let S₁ := K.sc p
  let S₂ := L.sc p
  let ψ : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor _ _ p).map φ
  have hτ₂ : IsIso ψ.τ₂ := hiso
  have hτ₃ : Mono ψ.τ₃ := by
    have hrel : (ComplexShape.down ℕ).Rel p (p - 1) := by
      change (p - 1) + 1 = p
      omega
    have heq : (ComplexShape.down ℕ).next p = p - 1 :=
      (ComplexShape.down ℕ).next_eq' hrel
    change Mono (φ.f ((ComplexShape.down ℕ).next p))
    rwa [heq]
  have : IsIso (ShortComplex.cyclesMap ψ) :=
    ShortComplex.isIso_cyclesMap_of_isIso_of_mono' ψ hτ₂ hτ₃
  exact ShortComplex.epi_homologyMap_of_epi_cyclesMap' ψ inferInstance

/-- An injective function in `Type 0` induces a monomorphism after applying `sigmaConst.obj M`
in `ModuleCat R`. -/
private lemma mono_sigmaConst_map_of_injective {R : Type u} [Ring R] (M : ModuleCat.{u} R)
    {X Y : Type 0} (f : X ⟶ Y) (hf : Function.Injective f) :
    Mono ((sigmaConst.obj M).map f) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have hz : IsZero ((sigmaConst.obj M).obj X) :=
      (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun x ↦ isEmptyElim x)
    exact ⟨fun g h _ ↦ hz.eq_of_tgt g h⟩
  · let r : Y ⟶ X := TypeCat.ofHom fun y ↦ if h : ∃ x, f x = y then h.choose else x₀
    have hrf : f ≫ r = 𝟙 X := by
      ext x
      have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
      exact hf (by simp [r, hex, hex.choose_spec])
    have hmap : (sigmaConst.obj M).map f ≫ (sigmaConst.obj M).map r = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, hrf, CategoryTheory.Functor.map_id]
    exact mono_of_mono_fac hmap

/-- A star-shaped subset `W ⊆ U` around `v₀ ∈ W` is contractible. -/
private lemma contractibleSpace_starShaped {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {v₀ : E} (hv₀ : v₀ ∈ U) :
    ContractibleSpace ↥({x | ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • v₀ + r • x.val ∈ U} : Set ↥U) := by
  let W : Set ↥U := {x | ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • v₀ + r • x.val ∈ U}
  have hv₀W : (⟨v₀, hv₀⟩ : ↥U) ∈ W := fun r _ ↦ by
    have : (1 - r) • v₀ + r • v₀ = v₀ := by rw [← add_smul, sub_add_cancel, one_smul]
    rwa [this]
  have hmem : ∀ (t : unitInterval) (x : ↥W),
      (1 - (t : ℝ)) • v₀ + (t : ℝ) • x.val.val ∈ U := fun t x ↦ x.property t t.property
  have hmemW : ∀ (t : unitInterval) (x : ↥W),
      (⟨(1 - (t : ℝ)) • v₀ + (t : ℝ) • x.val.val, hmem t x⟩ : ↥U) ∈ W := by
    intro t x r hr
    have hcalc : (1 - r) • v₀ + r • ((1 - (t : ℝ)) • v₀ + (t : ℝ) • x.val.val) =
        (1 - r * (t : ℝ)) • v₀ + (r * (t : ℝ)) • x.val.val := by
      rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      congr 2
      ring
    rw [hcalc]
    exact x.property (r * t) ⟨mul_nonneg hr.1 t.property.1, by nlinarith [hr.1, hr.2,
        t.property.1, t.property.2]⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.const ↥W (⟨⟨v₀, hv₀⟩, hv₀W⟩ : ↥W))
      (ContinuousMap.id ↥W) :=
    { toFun := fun p ↦ ⟨⟨(1 - (p.1 : ℝ)) • v₀ +
        (p.1 : ℝ) • p.2.val.val, hmem p.1 p.2⟩, hmemW p.1 p.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        fun_prop
      map_zero_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; simp
      map_one_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; simp }
  exact ⟨⟨{
    toFun := ContinuousMap.const ↥W ()
    invFun := ContinuousMap.const Unit (⟨⟨v₀, hv₀⟩, hv₀W⟩ : ↥W)
    left_inv := ⟨H⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

private abbrev FiniteSubset (α : Type 0) := { V : Set α // V.Finite }

private instance (α : Type 0) : IsDirectedOrder (FiniteSubset α) :=
  ⟨fun A B ↦ ⟨⟨A.val ∪ B.val, A.property.union B.property⟩, Set.subset_union_left,
      Set.subset_union_right⟩⟩

private instance (α : Type 0) : Nonempty (FiniteSubset α) := ⟨⟨∅, Set.finite_empty⟩⟩

/-- **Open convex complement homology vanishing**: if `C ⊆ E` is nonempty, open, and convex,
`C \ Z` is open, `CoveredByDiff Z m`, `1 ≤ p`, and `m + p + 2 ≤ dim_ℝ E`, then `H_p(C \ Z; R) = 0`
for every ring `R`. -/
theorem isZero_singularHomology_openConvex_sdiff_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C Z : Set E} (hCopen : IsOpen C) (hCconv : Convex ℝ C) (hCne : C.Nonempty)
    (hCZ : IsOpen (C \ Z)) {m : ℕ} (hcov : CoveredByDiff Z m)
    {p : ℕ} (hp : 1 ≤ p) (hdim : m + p + 2 ≤ Module.finrank ℝ E)
    {R : Type u} [Ring R] :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) p).obj (ModuleCat.of R R)).obj
      (TopCat.of ↥(C \ Z))) := by
  let RMod : ModuleCat.{u} R := ModuleCat.of R R
  let U : Set E := C \ Z
  obtain ⟨x₀, hx₀C, hx₀Z⟩ := hcov.exists_notMem_of_isOpen (by omega) hCopen hCne
  have hUne : U.Nonempty := ⟨x₀, hx₀C, hx₀Z⟩
  let XU : TopCat.{0} := TopCat.of ↥U
  let Rret := selfConvexRetract E
  -- 1. Open cover of `U` by open convex balls inside `U`.
  let ι := { b : ↥U × ℝ // 0 < b.2 ∧ Metric.ball b.1.val b.2 ⊆ U }
  let ℬ : ι → Set XU := fun b ↦ Subtype.val ⁻¹' Metric.ball b.val.1.val b.val.2
  have hℬ_open : ∀ b, IsOpen (ℬ b) := fun b ↦
    Metric.isOpen_ball.preimage continuous_subtypeVal
  have hℬ_cov : ⋃ b, ℬ b = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 hCZ x.val x.property
    exact Set.mem_iUnion.2 ⟨⟨(x, r), hr0, hball⟩, Metric.mem_ball_self hr0⟩
  let S : (TopCat.toSSet.obj XU).Subcomplex := XU.smallSingularSubcomplex ℬ
  have hS_iso : IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap S.ι RMod) p) :=
    TauCeti.isIso_homologyMap_smallSingularChainι RMod ℬ hℬ_open hℬ_cov p
  -- 2. All-affine subcomplex `S_aff`, finite-vertex subcomplexes `S_aff_V`, and `≤ p`-vertex
  --    skeleta `S_skel_V`.
  let S_aff : (TopCat.toSSet.obj XU).Subcomplex :=
    affineSubcomplex U (fun _ ↦ True) (fun _ _ _ ↦ trivial)
  let S_aff_V (V : FiniteSubset ↥U) : (TopCat.toSSet.obj XU).Subcomplex :=
    affineSubcomplex U (fun v ↦ ∀ i, v i ∈ V.val) (fun _ _ hv j ↦ hv _)
  let S_skel_V (V : FiniteSubset ↥U) : (TopCat.toSSet.obj XU).Subcomplex :=
    affineSubcomplex U
      (fun v ↦ (∀ i, v i ∈ V.val) ∧ ∃ w : Fin (p + 1) → ↥V.val, ∀ i, ∃ j, v i = (w j).val)
      (fun θ v hv ↦ ⟨fun j ↦ hv.1 _,
        let ⟨w, hw⟩ := hv.2
        ⟨w, fun j ↦ hw (θ.unop.toOrderHom j)⟩⟩)
  -- 3. Straightening on `S` and straight-line homotopy `𝟙 S ≃ strS`, factoring through `S_aff`.
  have hball_aff : ∀ {n : SimplexCategoryᵒᵖ} (σ : (S : SSet).obj n) (b : ι),
      Set.range (XU.toSSetObjEquiv n σ.val) ⊆ ℬ b →
      ∀ t, Rret.affineSimplex (fun i ↦ (XU.toSSetObjEquiv n σ.val (.single i)).val) t ∈
        Metric.ball b.val.1.val b.val.2 := by
    intro n σ b hb t
    rw [Rret.affineSimplex_def]
    exact (convex_ball b.val.1.val b.val.2).sum_mem (fun i _ ↦ t.nonneg i) (by simp)
      fun i _ ↦ hb ⟨.single i, rfl⟩
  have hball_cyl : ∀ {n : SimplexCategoryᵒᵖ} (σ : (S : SSet).obj n) (b : ι),
      Set.range (XU.toSSetObjEquiv n σ.val) ⊆ ℬ b →
      ∀ (α : Fin (n.unop.len + 1) → Fin 2) (t),
      (1 - (t.map α).weights 1) • (XU.toSSetObjEquiv n σ.val t).val +
        (t.map α).weights 1 •
          Rret.affineSimplex (fun i ↦ (XU.toSSetObjEquiv n σ.val (.single i)).val) t ∈
        Metric.ball b.val.1.val b.val.2 := by
    intro n σ b hb α t
    exact (convex_ball b.val.1.val b.val.2) (hb ⟨t, rfl⟩) (hball_aff σ b hb t)
      (sub_nonneg.2 (StdSimplex.weights_apply_le_one _ _)) ((t.map α).nonneg 1)
      (sub_add_cancel 1 _)
  let strRaw (n : SimplexCategoryᵒᵖ) (σ : (S : SSet).obj n) :
      (TopCat.toSSet.obj XU).obj n :=
    (XU.toSSetObjEquiv n).symm
      ⟨fun t ↦ ⟨Rret.affineSimplex (fun i ↦ (XU.toSSetObjEquiv n σ.val (.single i)).val) t,
          let ⟨b, hb⟩ := (TopCat.mem_smallSingularSubcomplex_iff XU ℬ σ.val).1 σ.property
          b.property.2 (hball_aff σ b hb t)⟩,
        (Rret.continuous_affineSimplex _).subtype_mk _⟩
  have hstr_memS : ∀ n (σ : (S : SSet).obj n), strRaw n σ ∈ S.obj n := by
    intro n σ
    obtain ⟨b, hb⟩ := (TopCat.mem_smallSingularSubcomplex_iff XU ℬ σ.val).1 σ.property
    refine (TopCat.mem_smallSingularSubcomplex_iff XU ℬ _).2 ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [strRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk]
    exact hball_aff σ b hb t
  have hstr_memAff : ∀ n (σ : (S : SSet).obj n), strRaw n σ ∈ S_aff.obj n := by
    intro n σ
    refine ⟨fun t ↦ ?_, trivial⟩
    change (XU.toSSetObjEquiv n (strRaw n σ) t).val =
      Rret.affineSimplex (fun i ↦ (XU.toSSetObjEquiv n (strRaw n σ) (.single i)).val) t
    simp only [strRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk, Rret.affineSimplex_single]
    rfl
  let strS : (S : SSet) ⟶ (S : SSet) :=
    { app := fun n ↦ ↾fun σ ↦ ⟨strRaw n σ, hstr_memS n σ⟩
      naturality := fun n m θ ↦ by
        ext σ
        apply Subtype.ext
        apply (XU.toSSetObjEquiv m).injective
        ext t
        have hnat : XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ (strRaw n σ)) t =
            XU.toSSetObjEquiv n (strRaw n σ) (t.map θ.unop.toOrderHom) :=
          TopCat.toSSetObjEquiv_naturality_apply θ.unop (strRaw n σ) t
        have hnatσ : ∀ i, XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ σ.val) (.single i) =
            XU.toSSetObjEquiv n σ.val (.single (θ.unop.toOrderHom i)) := fun i ↦
          (TopCat.toSSetObjEquiv_naturality_apply θ.unop σ.val (.single i)).trans
            (by rw [StdSimplex.map_single]; rfl)
        simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply]
        change (XU.toSSetObjEquiv m (strRaw m ((S : SSet).map θ σ)) t).val =
          (XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ (strRaw n σ)) t).val
        rw [hnat]
        simp only [strRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk,
          Rret.affineSimplex_map]
        have hv : (fun i ↦ (XU.toSSetObjEquiv m ((S : SSet).map θ σ).val (.single i)).val) =
            (fun i ↦ (XU.toSSetObjEquiv n σ.val (.single i)).val) ∘ θ.unop.toOrderHom := by
          ext i
          change (XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ σ.val) (.single i)).val = _
          rw [hnatσ]; rfl
        rw [hv] }
  let strS_aff : (S : SSet) ⟶ (S_aff : SSet) :=
    { app := fun n ↦ ↾fun σ ↦ ⟨strRaw n σ, hstr_memAff n σ⟩
      naturality := fun n m θ ↦ by
        ext σ
        apply Subtype.ext
        exact congrArg (fun f : (S : SSet).obj n ⟶ (S : SSet).obj m ↦ (f σ).val)
          (strS.naturality θ) }
  have hstr_fac : strS_aff ≫ S_aff.ι = strS ≫ S.ι := by
    ext n σ; rfl
  let cylRaw (n : SimplexCategoryᵒᵖ) (q : ((S : SSet) ⊗ Δ[1]).obj n) :
      (TopCat.toSSet.obj XU).obj n :=
    (XU.toSSetObjEquiv n).symm
      ⟨fun t ↦ ⟨(1 - (t.map (SSet.stdSimplex.objEquiv q.2).toOrderHom).weights 1) •
            (XU.toSSetObjEquiv n q.1.val t).val +
          (t.map (SSet.stdSimplex.objEquiv q.2).toOrderHom).weights 1 •
            Rret.affineSimplex (fun i ↦ (XU.toSSetObjEquiv n q.1.val (.single i)).val) t,
          let ⟨b, hb⟩ := (TopCat.mem_smallSingularSubcomplex_iff XU ℬ q.1.val).1 q.1.property
          b.property.2 (hball_cyl q.1 b hb _ t)⟩, by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous (fun t ↦ (XU.toSSetObjEquiv n q.1.val t).val) :=
          continuous_subtypeVal.comp (XU.toSSetObjEquiv n q.1.val).continuous
        have h2 : Continuous
            (Rret.affineSimplex (fun i ↦ (XU.toSSetObjEquiv n q.1.val (.single i)).val)) :=
          Rret.continuous_affineSimplex _
        have hw : Continuous (fun t : StdSimplex ℝ (Fin (n.unop.len + 1)) ↦
            (t.map (SSet.stdSimplex.objEquiv q.2).toOrderHom).weights 1) :=
          (StdSimplex.continuous_weights_apply ℝ 1).comp (StdSimplex.continuous_map ℝ _)
        exact ((continuous_const.sub hw).smul h1).add (hw.smul h2)⟩
  have hcyl_memS : ∀ n (q : ((S : SSet) ⊗ Δ[1]).obj n), cylRaw n q ∈ S.obj n := by
    intro n q
    obtain ⟨b, hb⟩ := (TopCat.mem_smallSingularSubcomplex_iff XU ℬ q.1.val).1 q.1.property
    refine (TopCat.mem_smallSingularSubcomplex_iff XU ℬ _).2 ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [cylRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk]
    exact hball_cyl q.1 b hb _ t
  let cylS : (S : SSet) ⊗ Δ[1] ⟶ (S : SSet) :=
    { app := fun n ↦ ↾fun q ↦ ⟨cylRaw n q, hcyl_memS n q⟩
      naturality := fun n m θ ↦ by
        ext q
        apply Subtype.ext
        apply (XU.toSSetObjEquiv m).injective
        ext t
        have hnat : XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ (cylRaw n q)) t =
            XU.toSSetObjEquiv n (cylRaw n q) (t.map θ.unop.toOrderHom) :=
          TopCat.toSSetObjEquiv_naturality_apply θ.unop (cylRaw n q) t
        have hnatσ : ∀ s, XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ q.1.val) s =
            XU.toSSetObjEquiv n q.1.val (s.map θ.unop.toOrderHom) := fun s ↦
          TopCat.toSSetObjEquiv_naturality_apply θ.unop q.1.val s
        have hα : ⇑(SSet.stdSimplex.objEquiv
            (((S : SSet) ⊗ Δ[1]).map θ q).2).toOrderHom =
            ⇑(SSet.stdSimplex.objEquiv q.2).toOrderHom ∘ ⇑(ConcreteCategory.hom θ.unop) := rfl
        simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply]
        change (XU.toSSetObjEquiv m (cylRaw m (((S : SSet) ⊗ Δ[1]).map θ q)) t).val =
          (XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ (cylRaw n q)) t).val
        rw [hnat]
        simp only [cylRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk,
          StdSimplex.map_map, Rret.affineSimplex_map]
        have hv : (fun i ↦ (XU.toSSetObjEquiv m (((S : SSet) ⊗ Δ[1]).map θ q).1.val
            (.single i)).val) =
            (fun i ↦ (XU.toSSetObjEquiv n q.1.val (.single i)).val) ∘ θ.unop.toOrderHom := by
          ext i
          change (XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ q.1.val) (.single i)).val = _
          rw [hnatσ, StdSimplex.map_single]
          rfl
        have htσ : (XU.toSSetObjEquiv m (((S : SSet) ⊗ Δ[1]).map θ q).1.val t).val =
            (XU.toSSetObjEquiv n q.1.val (t.map θ.unop.toOrderHom)).val := by
          change (XU.toSSetObjEquiv m ((TopCat.toSSet.obj XU).map θ q.1.val) t).val = _
          rw [hnatσ]
        rw [hv, htσ, hα]
        rfl }
  let H_strS : SSet.Homotopy (𝟙 (S : SSet)) strS :=
    SSet.Homotopy.mk' cylS
      (by
        ext n σ
        apply (XU.toSSetObjEquiv n).injective
        ext t
        have hα : ⇑(SSet.stdSimplex.objEquiv (SSet.ι₀.app n σ).2).toOrderHom = fun _ ↦ 0 := rfl
        simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply,
          NatTrans.id_app, types_id_apply]
        change (XU.toSSetObjEquiv n (cylRaw n (SSet.ι₀.app n σ)) t).val =
          (XU.toSSetObjEquiv n σ.val t).val
        simp only [cylRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk, hα]
        have h0 : (t.map (fun _ : Fin (n.unop.len + 1) ↦ (0 : Fin 2))).weights 1 = 0 := by
          rw [StdSimplex.map_const]; simp
        rw [h0]; simp; rfl)
      (by
        ext n σ
        apply (XU.toSSetObjEquiv n).injective
        ext t
        have hα : ⇑(SSet.stdSimplex.objEquiv (SSet.ι₁.app n σ).2).toOrderHom = fun _ ↦ 1 := rfl
        simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply]
        change (XU.toSSetObjEquiv n (cylRaw n (SSet.ι₁.app n σ)) t).val =
          (XU.toSSetObjEquiv n (strRaw n σ) t).val
        simp only [cylRaw, strRaw, Equiv.apply_symm_apply, ContinuousMap.coe_mk, hα]
        have h1 : (t.map (fun _ : Fin (n.unop.len + 1) ↦ (1 : Fin 2))).weights 1 = 1 := by
          rw [StdSimplex.map_const]; simp
        rw [h1]; simp; rfl)
  let HFun := (SSet.chainComplexFunctor.{0} (ModuleCat.{u} R)).obj RMod ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) p
  have hstr_hom : HFun.map strS = 𝟙 _ := by
    change HomologicalComplex.homologyMap (SSet.chainComplexMap strS RMod) p = 𝟙 _
    rw [← (H_strS.chainComplexMap RMod).homologyMap_eq p]
    have hid : SSet.chainComplexMap (𝟙 (S : SSet)) RMod = 𝟙 _ :=
      ((SSet.chainComplexFunctor.{0} (ModuleCat.{u} R)).obj RMod).map_id _
    rw [hid, HomologicalComplex.homologyMap_id]
  -- 4. Express `S_aff` as the filtered colimit of `S_aff_V V` over `V : FiniteSubset ↥U`.
  let F_aff : FiniteSubset ↥U ⥤ SSet.{0} :=
    { obj := fun V ↦ (S_aff_V V : SSet)
      map := fun {V₁ V₂} f ↦ SSet.Subcomplex.homOfLE
        (fun _ _ hσ ↦ ⟨hσ.1, fun i ↦ f.le (hσ.2 i)⟩) }
  let c_aff : Cocone F_aff :=
    { pt := (S_aff : SSet)
      ι :=
        { app := fun V ↦ SSet.Subcomplex.homOfLE (fun _ _ hσ ↦ ⟨hσ.1, trivial⟩)
          naturality := fun _ _ _ ↦ by ext _ _; rfl } }
  have hc_colim : IsColimit c_aff :=
    evaluationJointlyReflectsColimits _ fun n ↦ by
      refine Types.FilteredColimit.isColimitOf' _ _ (fun σ ↦ ?_) (fun V x y hxy ↦ ?_)
      · let V : FiniteSubset ↥U :=
          ⟨Set.range fun i ↦ XU.toSSetObjEquiv n σ.val (.single i), Set.finite_range _⟩
        refine ⟨V, ⟨σ.val, σ.property.1, fun i ↦ ⟨i, rfl⟩⟩, ?_⟩
        apply Subtype.ext; rfl
      · refine ⟨V, 𝟙 V, ?_⟩
        change x = y
        exact Subtype.ext (congrArg (fun z : (S_aff : SSet).obj n ↦ z.val) hxy)
  have hH_colim : IsColimit (HFun.mapCocone c_aff) :=
    isColimitOfPreserves HFun hc_colim
  -- 5. Show `H_p(S_aff.ι) = 0` by checking on each finite-vertex piece `S_aff_V V`.
  have hSaff_zero : HFun.map S_aff.ι = 0 := by
    refine hH_colim.hom_ext fun V ↦ ?_
    rw [comp_zero]
    let j_V : (S_skel_V V : SSet) ⟶ (S_aff_V V : SSet) :=
      SSet.Subcomplex.homOfLE fun _ _ hσ ↦ ⟨hσ.1, hσ.2.1⟩
    have hj_epi : Epi (HFun.map j_V) := by
      refine epi_homologyMap_of_isIso_of_mono (SSet.chainComplexMap j_V RMod) hp ?_ ?_
      · have hbij : Function.Bijective (j_V.app (Opposite.op ⦋p⦌)) := by
          refine ⟨fun a b h ↦ Subtype.ext (congrArg (fun z : (S_aff_V V : SSet).obj
              (Opposite.op ⦋p⦌) ↦ z.val) h), fun σ ↦ ?_⟩
          let w : Fin (p + 1) → ↥V.val := fun i ↦
            ⟨XU.toSSetObjEquiv (Opposite.op ⦋p⦌) σ.val (.single i), σ.property.2 i⟩
          exact ⟨⟨σ.val, σ.property.1, σ.property.2, w, fun i ↦ ⟨i, rfl⟩⟩, Subtype.ext rfl⟩
        have : IsIso (j_V.app (Opposite.op ⦋p⦌)) := (isIso_iff_bijective _).2 hbij
        exact inferInstanceAs (IsIso ((sigmaConst.obj RMod).map (j_V.app (Opposite.op ⦋p⦌))))
      · have hinj : Function.Injective (j_V.app (Opposite.op ⦋p - 1⦌)) :=
          fun a b h ↦ Subtype.ext
            (congrArg (fun z : (S_aff_V V : SSet).obj (Opposite.op ⦋p - 1⦌) ↦ z.val) h)
        exact mono_sigmaConst_map_of_injective RMod (j_V.app (Opposite.op ⦋p - 1⦌)) hinj
    apply (cancel_epi (HFun.map j_V)).1
    rw [comp_zero]
    have : Finite ↥V.val := V.property.to_subtype
    let tuples := { v : Fin (p + 1) → ↥V.val //
      ∀ t : StdSimplex ℝ (Fin (p + 1)), (∑ i, t.weights i • (v i).val.val) ∉ Z }
    have : Finite tuples := Subtype.finite
    have hbad : CoveredByDiff
        (⋃ v : tuples, ({w | ∃ t : StdSimplex ℝ (Fin (p + 1)),
          ∃ r ∈ Set.Icc (0 : ℝ) 1,
            (1 - r) • w + r • (∑ i, t.weights i • (v.val i).val.val) ∈ Z} : Set E)) (m + p + 1) :=
      CoveredByDiff.iUnion fun v ↦ coveredByDiff_coneShadow hcov (fun i ↦
          (v.val i).val.val) v.property
    obtain ⟨v₀, hv₀U, hv₀⟩ := hbad.exists_notMem_of_isOpen (by omega) hCZ hUne
    have hv₀_cone : ∀ (v : Fin (p + 1) → ↥V.val),
        (∀ t : StdSimplex ℝ (Fin (p + 1)), (∑ i, t.weights i • (v i).val.val) ∉ Z) →
        ∀ (t : StdSimplex ℝ (Fin (p + 1))) (r : ℝ), r ∈ Set.Icc (0 : ℝ) 1 →
        (1 - r) • v₀ + r • (∑ i, t.weights i • (v i).val.val) ∉ Z := by
      intro v hv t r hr hZmem
      exact hv₀ (Set.mem_iUnion.2 ⟨⟨v, hv⟩, t, r, hr, hZmem⟩)
    let W : Set ↥U := {x | ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • v₀ + r • x.val ∈ U}
    have hW_contr : ContractibleSpace ↥W := contractibleSpace_starShaped hv₀U
    have hskel_in_W : ∀ {n : SimplexCategoryᵒᵖ} (σ : (S_skel_V V : SSet).obj n) (t),
        XU.toSSetObjEquiv n σ.val t ∈ W := by
      intro n σ t r hr
      let verts := fun i ↦ XU.toSSetObjEquiv n σ.val (.single i)
      obtain ⟨w, hw⟩ := σ.property.2.2
      have hμ_ex : ∀ k : Fin (p + 1), ∃ i : Fin (n.unop.len + 1),
          (∃ i', verts i' = (w k).val) → verts i = (w k).val := fun k ↦ by
        by_cases h : ∃ i', verts i' = (w k).val
        · obtain ⟨i, hi⟩ := h
          exact ⟨i, fun _ ↦ hi⟩
        · exact ⟨0, fun h' ↦ (h h').elim⟩
      let μ : Fin (p + 1) → Fin (n.unop.len + 1) := fun k ↦ (hμ_ex k).choose
      have hμ : ∀ k, (∃ i', verts i' = (w k).val) → verts (μ k) = (w k).val :=
        fun k ↦ (hμ_ex k).choose_spec
      let v : Fin (p + 1) → ↥V.val := fun k ↦ ⟨verts (μ k), σ.property.2.1 (μ k)⟩
      have hκ_ex : ∀ i, ∃ k, (v k).val = verts i := fun i ↦ by
        obtain ⟨k, hk⟩ := hw i
        exact ⟨k, (hμ k ⟨i, hk⟩).trans hk.symm⟩
      let κ : Fin (n.unop.len + 1) → Fin (p + 1) := fun i ↦ (hκ_ex i).choose
      have hκ : ∀ i, (v (κ i)).val = verts i := fun i ↦ (hκ_ex i).choose_spec
      have hv_good : ∀ s : StdSimplex ℝ (Fin (p + 1)),
          (∑ k, s.weights k • (v k).val.val) ∉ Z := by
        intro s
        have hEq : ∑ k, s.weights k • (v k).val.val =
            (XU.toSSetObjEquiv n σ.val (s.map μ)).val := by
          rw [σ.property.1 (s.map μ), Rret.affineSimplex_map, Rret.affineSimplex_def]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [v, Rret, selfConvexRetract, verts]; rfl
        rw [hEq]
        exact (XU.toSSetObjEquiv n σ.val (s.map μ)).property.2
      have hpt : (XU.toSSetObjEquiv n σ.val t).val = ∑ k, (t.map κ).weights k • (v k).val.val := by
        rw [σ.property.1 t, Rret.affineSimplex_def]
        have hmap := Rret.affineSimplex_map κ (fun k ↦ (v k).val.val) t
        rw [Rret.affineSimplex_def, Rret.affineSimplex_def] at hmap
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmap.symm
        change t.weights i • (verts i).val = t.weights i • (v (κ i)).val.val
        rw [hκ i]
      refine ⟨hCconv hv₀U.1 (XU.toSSetObjEquiv n σ.val t).property.1
        (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r), ?_⟩
      rw [hpt]
      exact hv₀_cone v hv_good (t.map κ) r hr
    let inclW : TopCat.of ↥W ⟶ XU := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
    let facW : (S_skel_V V : SSet) ⟶ TopCat.toSSet.obj (TopCat.of ↥W) :=
      { app := fun n ↦ ↾fun σ ↦ ((TopCat.of ↥W).toSSetObjEquiv n).symm
          ⟨fun t ↦ ⟨XU.toSSetObjEquiv n σ.val t, hskel_in_W σ t⟩,
            (XU.toSSetObjEquiv n σ.val).continuous.subtype_mk _⟩
        naturality := fun n m θ ↦ by
          ext σ
          apply ((TopCat.of ↥W).toSSetObjEquiv m).injective
          ext t
          simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply,
            Equiv.apply_symm_apply]
          have h1 := TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of ↥W) θ.unop
            (((TopCat.of ↥W).toSSetObjEquiv n).symm
              ⟨fun s ↦ ⟨XU.toSSetObjEquiv n σ.val s, hskel_in_W σ s⟩,
                (XU.toSSetObjEquiv n σ.val).continuous.subtype_mk _⟩) t
          have h2 := TopCat.toSSetObjEquiv_naturality_apply (X := XU) θ.unop σ.val t
          exact (congrArg (fun x : ↥W ↦ x.val.val) h1).trans
            (congrArg Subtype.val h2).symm }
    have hfacW : j_V ≫ c_aff.ι.app V ≫ S_aff.ι = facW ≫ TopCat.toSSet.map inclW := by
      ext n σ
      apply (XU.toSSetObjEquiv n).injective
      ext t
      simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply]
      rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
      simp [facW, inclW, j_V, c_aff, Equiv.apply_symm_apply]; rfl
    have hW0 : IsZero (HFun.obj (TopCat.toSSet.obj (TopCat.of ↥W))) :=
      TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace RMod (TopCat.of ↥W)
        (Nat.pos_iff_ne_zero.1 hp)
    calc
      HFun.map j_V ≫ (HFun.mapCocone c_aff).ι.app V ≫ HFun.map S_aff.ι
        = HFun.map (j_V ≫ c_aff.ι.app V ≫ S_aff.ι) := by
          simp only [Functor.mapCocone_ι_app, Functor.map_comp]
      _ = HFun.map facW ≫ HFun.map (TopCat.toSSet.map inclW) := by
          rw [hfacW, Functor.map_comp]
      _ = 0 := by
          rw [hW0.eq_of_tgt (HFun.map facW) 0, zero_comp]
  -- 6. Combine `hS_iso`, `hstr_hom`, `hstr_fac`, and `hSaff_zero` to conclude `H_p(U; R) = 0`.
  have hSι_zero : HFun.map S.ι = 0 := by
    calc
      HFun.map S.ι
        = HFun.map strS ≫ HFun.map S.ι := by rw [hstr_hom, Category.id_comp]
      _ = HFun.map (strS ≫ S.ι) := (HFun.map_comp _ _).symm
      _ = HFun.map (strS_aff ≫ S_aff.ι) := by rw [hstr_fac]
      _ = HFun.map strS_aff ≫ HFun.map S_aff.ι := HFun.map_comp _ _
      _ = 0 := by rw [hSaff_zero, comp_zero]
  have : IsIso (HFun.map S.ι) := hS_iso
  change IsZero (HFun.obj (TopCat.toSSet.obj XU))
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_epi (HFun.map S.ι)).1 (by rw [Category.comp_id, comp_zero, hSι_zero])

/-- **Open convex relative homology vanishing**: if `C ⊆ E` is open and convex (possibly empty),
`C \ Z` is open, `CoveredByDiff Z m`, and `m + q < dim_ℝ E`, then `H_q(C, C \ Z; R) = 0` for
every ring `R`. -/
theorem isZero_relHomology_openConvex_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C Z : Set E} (hCopen : IsOpen C) (hCconv : Convex ℝ C) (hCZ : IsOpen (C \ Z))
    {m q : ℕ} (hcov : CoveredByDiff Z m) (hdim : m + q < Module.finrank ℝ E)
    {R : Type u} [Ring R] :
    IsZero ((TopPair.ofInclusion (X := TopCat.of E)
      (Set.sdiff_subset (s := C) (t := Z))).singularHomology (ModuleCat.of R R) q) := by
  let RMod : ModuleCat.{u} R := ModuleCat.of R R
  let P := TopPair.ofInclusion (X := TopCat.of E) (Set.sdiff_subset (s := C) (t := Z))
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · have : IsEmpty P.fst := ⟨fun x ↦ x.property⟩
    have : IsEmpty P.snd := ⟨fun x ↦ x.property.1⟩
    cases q with
    | zero =>
      have h0 := TauCeti.isZero_singularHomology_of_isEmpty RMod P.fst 0
      exact IsZero.of_epi_eq_zero (P.singularHomologyπ RMod 0) (h0.eq_of_src _ _)
    | succ k =>
      have h1 := TauCeti.isZero_singularHomology_of_isEmpty RMod P.fst (k + 1)
      have h3 := TauCeti.isZero_singularHomology_of_isEmpty RMod P.snd k
      exact (P.singularHomology_exact_relative RMod (k + 1) k rfl).isZero_X₂
        (h1.eq_of_src _ _) (h3.eq_of_tgt _ _)
  · have hC_contr : ContractibleSpace ↥P.fst := hCconv.contractibleSpace hCne
    have hC_pc : PathConnectedSpace ↥P.fst := inferInstance
    cases q with
    | zero =>
      obtain ⟨x₀, hx₀C, hx₀Z⟩ := hcov.exists_notMem_of_isOpen (by omega) hCopen hCne
      let ptMap : TopCat.of PUnit.{1} ⟶ P.snd :=
        TopCat.ofHom ⟨fun _ ↦ ⟨x₀, hx₀C, hx₀Z⟩, continuous_const⟩
      have hcomp_iso : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj RMod).map
          (ptMap ≫ P.map)) := by
        have : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj RMod).map (ptMap ≫ P.map) ≫
            P.fst.singularHomology₀ε RMod) := by
          rw [TauCeti.singularHomologyMap_singularHomology₀ε RMod (ptMap ≫ P.map)]
          infer_instance
        exact IsIso.of_isIso_comp_right
          (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj RMod).map (ptMap ≫ P.map))
          (P.fst.singularHomology₀ε RMod)
      have hmap_epi : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) RMod 0) := by
        have : Epi (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj RMod).map ptMap ≫
            ((singularHomologyFunctor (ModuleCat.{u} R) 0).obj RMod).map P.map) := by
          rw [← CategoryTheory.Functor.map_comp]; infer_instance
        exact epi_of_epi (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj RMod).map ptMap)
          (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj RMod).map P.map)
      have hπ_zero : P.singularHomologyπ RMod 0 = 0 :=
        (P.singularHomology_exact_space RMod 0).epi_f_iff.mp hmap_epi
      exact IsZero.of_epi_eq_zero (P.singularHomologyπ RMod 0) hπ_zero
    | succ k =>
      have hC_zero : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (k + 1)).obj RMod).obj
          P.fst) :=
        TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace RMod P.fst (Nat.succ_ne_zero k)
      cases k with
      | zero =>
        have hpc : PathConnectedSpace ↥(C \ Z) :=
          pathConnectedSpace_openConvex_sdiff_of_coveredByDiff hCopen hCconv hCne hCZ hcov
            (by omega)
        have : PathConnectedSpace ↥P.snd := hpc
        have hmap_iso : IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) RMod 0) := by
          have : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj RMod).map P.map ≫
              P.fst.singularHomology₀ε RMod) := by
            rw [TauCeti.singularHomologyMap_singularHomology₀ε RMod P.map]
            infer_instance
          exact IsIso.of_isIso_comp_right
            (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj RMod).map P.map)
            (P.fst.singularHomology₀ε RMod)
        have hδ0 : P.singularHomologyδ RMod 1 0 rfl = 0 :=
          (P.singularHomology_exact_subspace RMod 1 0 rfl).mono_g_iff.mp
            (inferInstanceAs (Mono (SSet.homologyMap (TopCat.toSSet.map P.map) RMod 0)))
        exact (P.singularHomology_exact_relative RMod 1 0 rfl).isZero_X₂
          (hC_zero.eq_of_src _ _) hδ0
      | succ r =>
        have hU_zero : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (r + 1)).obj RMod).obj
            P.snd) :=
          isZero_singularHomology_openConvex_sdiff_of_coveredByDiff hCopen hCconv hCne hCZ hcov
            (Nat.succ_pos r) (by omega)
        exact (P.singularHomology_exact_relative RMod (r + 2) (r + 1) rfl).isZero_X₂
          (hC_zero.eq_of_src _ _) (hU_zero.eq_of_tgt _ _)

end OpenConvexAvoidance

/-! ### Section 2: Finite unions of open convex sets via relative Mayer–Vietoris -/

section FinUnionConvex

/-- **Finite union of open convex sets relative homology vanishing**: if `C : Fin n → Set E`
consists of open convex sets, `(⋃ i, C i) \ Z` is open, `CoveredByDiff Z m`, and
`m + q < dim_ℝ E`, then `H_q(⋃ i, C i, (⋃ i, C i) \ Z; R) = 0` for every ring `R`. -/
theorem isZero_relHomology_finUnion_openConvex_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {C : Fin n → Set E} (hCopen : ∀ i, IsOpen (C i))
    (hCconv : ∀ i, Convex ℝ (C i)) {Z : Set E} (hCZ : IsOpen ((⋃ i, C i) \ Z))
    {m q : ℕ} (hcov : CoveredByDiff Z m) (hdim : m + q < Module.finrank ℝ E)
    {R : Type u} [Ring R] :
    IsZero ((TopPair.ofInclusion (X := TopCat.of E)
      (Set.sdiff_subset (s := ⋃ i, C i) (t := Z))).singularHomology (ModuleCat.of R R) q) := by
  let RMod : ModuleCat.{u} R := ModuleCat.of R R
  revert C
  induction n generalizing q with
  | zero =>
    intro C hCopen hCconv hCZ
    have h0 : (⋃ i : Fin 0, C i) = ∅ := Set.iUnion_of_empty C
    have h0Z : (⋃ i : Fin 0, C i) \ Z = ∅ \ Z := by rw [h0]
    rw [TopPair.isZero_singularHomology_ofInclusion_congr RMod _ _ h0 h0Z]
    exact isZero_relHomology_openConvex_of_coveredByDiff isOpen_empty convex_empty
      (by simp) hcov hdim
  | succ n ih =>
    intro C hCopen hCconv hCZ
    let U : Set E := ⋃ i : Fin n, C i.castSucc
    let V : Set E := C (Fin.last n)
    have hUopen : IsOpen U := isOpen_iUnion fun i ↦ hCopen i.castSucc
    have hVopen : IsOpen V := hCopen (Fin.last n)
    have hUV : U ∪ V = ⋃ i : Fin (n + 1), C i := by
      ext x
      simp only [U, V, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨i, hi⟩ | hx)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last n, hx⟩
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (fun hi ↦ Or.inr hi) (fun j hj ↦ Or.inl ⟨j, hj⟩) i hi
    have hUZ_eq : U \ Z = U ∩ ((⋃ i : Fin (n + 1), C i) \ Z) := by
      rw [← hUV]
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
      tauto
    have hVZ_eq : V \ Z = V ∩ ((⋃ i : Fin (n + 1), C i) \ Z) := by
      rw [← hUV]
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
      tauto
    have hUZopen : IsOpen (U \ Z) := hUZ_eq ▸ hUopen.inter hCZ
    have hVZopen : IsOpen (V \ Z) := hVZ_eq ▸ hVopen.inter hCZ
    have hAC : IsZero ((TopPair.ofInclusion (X := TopCat.of E)
        (Set.sdiff_subset (s := U) (t := Z))).singularHomology RMod q) :=
      ih hdim (C := fun i ↦ C i.castSucc) (fun i ↦ hCopen i.castSucc) (fun i ↦ hCconv i.castSucc)
        hUZopen
    have hBD : IsZero ((TopPair.ofInclusion (X := TopCat.of E)
        (Set.sdiff_subset (s := V) (t := Z))).singularHomology RMod q) :=
      isZero_relHomology_openConvex_of_coveredByDiff hVopen (hCconv (Fin.last n)) hVZopen hcov hdim
    let D : Fin n → Set E := fun i ↦ C i.castSucc ∩ V
    have hDopen : ∀ i, IsOpen (D i) := fun i ↦ (hCopen i.castSucc).inter hVopen
    have hDconv : ∀ i, Convex ℝ (D i) := fun i ↦ (hCconv i.castSucc).inter (hCconv (Fin.last n))
    have hD_union : (⋃ i : Fin n, D i) = U ∩ V := by
      ext x
      simp [D, U]
    have hDZ_eq : (⋃ i : Fin n, D i) \ Z = (U ∩ V) ∩ ((⋃ i : Fin (n + 1), C i) \ Z) := by
      rw [hD_union, ← hUV]
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
      tauto
    have hDZopen : IsOpen ((⋃ i : Fin n, D i) \ Z) :=
      hDZ_eq ▸ (hUopen.inter hVopen).inter hCZ
    have hDZ_inter : (⋃ i : Fin n, D i) \ Z = (U \ Z) ∩ (V \ Z) := by
      rw [hD_union]
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    have hUVZ_union : (U \ Z) ∪ (V \ Z) = (⋃ i : Fin (n + 1), C i) \ Z := by
      rw [← hUV]
      ext x
      simp only [Set.mem_sdiff, Set.mem_union]
      tauto
    have hUnion := TopCat.isZero_singularHomology_ofInclusion_union (X := TopCat.of E)
      RMod (Set.sdiff_subset (s := U) (t := Z)) (Set.sdiff_subset (s := V) (t := Z))
      (hUopen.preimage continuous_subtypeVal) (hVopen.preimage continuous_subtypeVal)
      (hUZopen.preimage continuous_subtypeVal) (hVZopen.preimage continuous_subtypeVal)
      hAC hBD fun k hk ↦ by
        rw [← TopPair.isZero_singularHomology_ofInclusion_congr RMod
          (Set.sdiff_subset (s := ⋃ i, D i) (t := Z))
          (Set.inter_subset_inter Set.sdiff_subset Set.sdiff_subset) hD_union hDZ_inter k]
        exact ih (by omega) (C := D) hDopen hDconv hDZopen
    exact (TopPair.isZero_singularHomology_ofInclusion_congr RMod
      (Set.union_subset_union Set.sdiff_subset Set.sdiff_subset)
      (Set.sdiff_subset (s := ⋃ i, C i) (t := Z)) hUV hUVZ_union q).1 hUnion

end FinUnionConvex

/-! ### Section 3: Arbitrary open subspaces via directed union of open balls -/

section OpenSubspace

/-- **Open subspace relative homology vanishing**: for any open subset `O ⊆ E`, any `Z ⊆ E` with
`IsOpen (O \ Z)` and `CoveredByDiff Z m`, and any `m + q < dim_ℝ E`, `H_q(O, O \ Z; R) = 0` for
every ring `R`. -/
theorem isZero_relHomology_of_isOpen_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O Z : Set E} (hO : IsOpen O) (hOZ : IsOpen (O \ Z))
    {m q : ℕ} (hcov : CoveredByDiff Z m) (hdim : m + q < Module.finrank ℝ E)
    {R : Type u} [Ring R] :
    IsZero ((TopPair.ofInclusion (X := TopCat.of E)
      (Set.sdiff_subset (s := O) (t := Z))).singularHomology (ModuleCat.of R R) q) := by
  let RMod : ModuleCat.{u} R := ModuleCat.of R R
  let BallInO := { b : E × ℝ // 0 < b.2 ∧ Metric.ball b.1 b.2 ⊆ O }
  let U : Finset BallInO → Set E := fun F ↦ ⋃ b ∈ F, Metric.ball b.val.1 b.val.2
  have hUO : ∀ F, U F ⊆ O := fun F ↦ Set.iUnion₂_subset fun b _ ↦ b.property.2
  have hUmono : Monotone U := fun _ _ h ↦ Set.biUnion_subset_biUnion_left h
  let 𝒟 : Finset BallInO ⥤ TopPair.{0} :=
    { obj := fun F ↦ TopPair.ofInclusion (X := TopCat.of E) (Set.sdiff_subset (s := U F) (t := Z))
      map := fun {F₁ F₂} f ↦ TopPair.ofInclusionMap (X := TopCat.of E) (Y := TopCat.of E)
        (Set.sdiff_subset (s := U F₁) (t := Z)) (Set.sdiff_subset (s := U F₂) (t := Z))
        (ContinuousMap.inclusion (hUmono f.le))
        (fun _ hx ↦ ⟨hUmono f.le hx.1, hx.2⟩)
      map_id := fun F ↦ by
        refine MorphismProperty.Comma.Hom.ext
          (TopCat.hom_ext (DFunLike.ext _ _ fun x ↦ Subtype.ext ?_))
          (TopCat.hom_ext (DFunLike.ext _ _ fun x ↦ ?_))
        · exact TopPair.ofInclusionMap_snd_apply (ContinuousMap.inclusion (hUmono (𝟙 F).le)) _ x
        · exact TopPair.ofInclusionMap_fst_apply (ContinuousMap.inclusion (hUmono (𝟙 F).le)) _ x
      map_comp := fun {F₁ F₂ F₃} f g ↦ by
        refine MorphismProperty.Comma.Hom.ext
          (TopCat.hom_ext (DFunLike.ext _ _ fun x ↦ Subtype.ext ?_))
          (TopCat.hom_ext (DFunLike.ext _ _ fun x ↦ ?_))
        · simp only [MorphismProperty.Comma.comp_left, TopCat.hom_comp]
          erw [TopPair.ofInclusionMap_snd_apply, TopPair.ofInclusionMap_snd_apply,
            TopPair.ofInclusionMap_snd_apply]
          rfl
        · simp only [MorphismProperty.Comma.comp_right, TopCat.hom_comp, ContinuousMap.comp_apply]
          erw [TopPair.ofInclusionMap_fst_apply, TopPair.ofInclusionMap_fst_apply,
            TopPair.ofInclusionMap_fst_apply]
          rfl }
  let c : Cocone 𝒟 :=
    { pt := TopPair.ofInclusion (X := TopCat.of E) (Set.sdiff_subset (s := O) (t := Z))
      ι :=
        { app := fun F ↦ TopPair.ofInclusionMap (X := TopCat.of E) (Y := TopCat.of E)
            (Set.sdiff_subset (s := U F) (t := Z)) (Set.sdiff_subset (s := O) (t := Z))
            (ContinuousMap.inclusion (hUO F))
            (fun _ hx ↦ ⟨hUO F hx.1, hx.2⟩)
          naturality := fun {F₁ F₂} f ↦ by
            dsimp
            rw [Category.comp_id]
            refine MorphismProperty.Comma.Hom.ext
              (TopCat.hom_ext (DFunLike.ext _ _ fun x ↦ Subtype.ext ?_))
              (TopCat.hom_ext (DFunLike.ext _ _ fun x ↦ ?_))
            · simp only [MorphismProperty.Comma.comp_left, TopCat.hom_comp]
              erw [TopPair.ofInclusionMap_snd_apply, TopPair.ofInclusionMap_snd_apply,
                TopPair.ofInclusionMap_snd_apply]
              rfl
            · simp only [MorphismProperty.Comma.comp_right, TopCat.hom_comp,
                ContinuousMap.comp_apply]
              erw [TopPair.ofInclusionMap_fst_apply, TopPair.ofInclusionMap_fst_apply,
                TopPair.ofInclusionMap_fst_apply]
              rfl } }
  have hc : IsColimit ((TopPair.singularHomologyFunctor RMod q).mapCocone c) := by
    refine TopPair.isColimitMapCoconeSingularHomology RMod q c (fun F ↦ ?_)
      (fun K hK ↦ ?_) (fun K hK ↦ ?_)
    · have heq : (⇑(ConcreteCategory.hom (TopPair.Hom.fst (c.ι.app F))) : ↥(U F) → ↥O) =
          Set.inclusion (hUO F) := by
        ext x
        exact TopPair.ofInclusionMap_fst_apply (ContinuousMap.inclusion (hUO F)) _ x
      rw [heq]
      exact Topology.IsEmbedding.inclusion (hUO F)
    · let B : BallInO → Set ↥O := fun b ↦ (Subtype.val : ↥O → E) ⁻¹' Metric.ball b.val.1 b.val.2
      have hBopen : ∀ b, IsOpen (B b) := fun b ↦
        Metric.isOpen_ball.preimage continuous_subtypeVal
      have hBcov : ∀ x ∈ K, ∃ b : BallInO, x ∈ B b := fun x _ ↦ by
        obtain ⟨r, hr0, hrO⟩ := Metric.isOpen_iff.1 hO x.val x.property
        exact ⟨⟨(x.val, r), hr0, hrO⟩, Metric.mem_ball_self hr0⟩
      obtain ⟨F, hKF⟩ := hK.elim_finite_subcover B hBopen fun x hx ↦ Set.mem_iUnion.2 (hBcov x hx)
      refine ⟨F, fun x hx ↦ ?_⟩
      obtain ⟨b, hbF, hxb⟩ := Set.mem_iUnion₂.1 (hKF hx)
      exact ⟨⟨x.val, Set.mem_iUnion₂.2 ⟨b, hbF, hxb⟩⟩,
        TopPair.ofInclusionMap_fst_apply (ContinuousMap.inclusion (hUO F)) _ _⟩
    · let B' : BallInO → Set ↥(O \ Z) :=
        fun b ↦ (Subtype.val : ↥(O \ Z) → E) ⁻¹' Metric.ball b.val.1 b.val.2
      have hB'open : ∀ b, IsOpen (B' b) := fun b ↦
        Metric.isOpen_ball.preimage continuous_subtypeVal
      have hB'cov : ∀ x ∈ K, ∃ b : BallInO, x ∈ B' b := fun x _ ↦ by
        obtain ⟨r, hr0, hrO⟩ := Metric.isOpen_iff.1 hO x.val x.property.1
        exact ⟨⟨(x.val, r), hr0, hrO⟩, Metric.mem_ball_self hr0⟩
      obtain ⟨F, hKF⟩ := hK.elim_finite_subcover B' hB'open
        fun x hx ↦ Set.mem_iUnion.2 (hB'cov x hx)
      refine ⟨F, fun x hx ↦ ?_⟩
      obtain ⟨b, hbF, hxb⟩ := Set.mem_iUnion₂.1 (hKF hx)
      exact ⟨⟨x.val, ⟨Set.mem_iUnion₂.2 ⟨b, hbF, hxb⟩, x.property.2⟩⟩,
        Subtype.ext (TopPair.ofInclusionMap_snd_apply (ContinuousMap.inclusion (hUO F)) _ _)⟩
  have hF : ∀ F : Finset BallInO, IsZero ((𝒟.obj F).singularHomology RMod q) := by
    intro F
    let e : Fin F.card ≃ F := F.equivFin.symm
    let C : Fin F.card → Set E := fun i ↦ Metric.ball (e i).val.val.1 (e i).val.val.2
    have hCopen : ∀ i, IsOpen (C i) := fun _ ↦ Metric.isOpen_ball
    have hCconv : ∀ i, Convex ℝ (C i) := fun _ ↦ convex_ball _ _
    have hC_eq : (⋃ i, C i) = U F := by
      ext x
      simp only [C, U, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e i, (e i).property, hi⟩
      · rintro ⟨b, hbF, hxb⟩
        exact ⟨e.symm ⟨b, hbF⟩, by simpa using hxb⟩
    have hCZ_eq : (⋃ i, C i) \ Z = (⋃ i, C i) ∩ (O \ Z) := by
      rw [hC_eq]
      ext x
      exact ⟨fun ⟨hxU, hxZ⟩ ↦ ⟨hxU, hUO F hxU, hxZ⟩, fun ⟨hxU, _, hxZ⟩ ↦ ⟨hxU, hxZ⟩⟩
    have hCZopen : IsOpen ((⋃ i, C i) \ Z) :=
      hCZ_eq ▸ (isOpen_iUnion hCopen).inter hOZ
    rw [← TopPair.isZero_singularHomology_ofInclusion_congr RMod
      (Set.sdiff_subset (s := ⋃ i, C i) (t := Z))
      (Set.sdiff_subset (s := U F) (t := Z)) hC_eq (by rw [hC_eq]) q]
    exact isZero_relHomology_finUnion_openConvex_of_coveredByDiff hCopen hCconv hCZopen hcov hdim
  have hzero : IsZero ((TopPair.singularHomologyFunctor RMod q).obj c.pt) :=
    (IsZero.iff_id_eq_zero _).2 <| hc.hom_ext fun F ↦
      ((hF F).of_iso (eqToIso (TopPair.singularHomologyFunctor_obj (𝒟.obj F) RMod q))).eq_of_src _ _
  exact hzero.of_iso (eqToIso (TopPair.singularHomologyFunctor_obj c.pt RMod q)).symm

/-- **Open subspace relative homology vanishing for closed `Z`**: if `O ⊆ E` is open, `Z ⊆ E`
is closed, `CoveredByDiff Z m`, and `m + q < dim_ℝ E`, then `H_q(O, O \ Z; R) = 0` for every
ring `R`. -/
theorem isZero_relHomology_of_isOpen_of_isClosed {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O Z : Set E} (hO : IsOpen O) (hZ : IsClosed Z)
    {m q : ℕ} (hcov : CoveredByDiff Z m) (hdim : m + q < Module.finrank ℝ E)
    {R : Type u} [Ring R] :
    IsZero ((TopPair.ofInclusion (X := TopCat.of E)
      (Set.sdiff_subset (s := O) (t := Z))).singularHomology (ModuleCat.of R R) q) :=
  isZero_relHomology_of_isOpen_of_coveredByDiff hO (hO.sdiff hZ) hcov hdim

/-- **Subtype-form open subspace relative homology vanishing**: for open `O ⊆ E` and `Z ⊆ E`
with `IsOpen (O \ Z)`, `CoveredByDiff Z m`, and `m + q < dim_ℝ E`, the pair
`(O, Subtype.val ⁻¹' Zᶜ)` has vanishing relative homology in degree `q` over any ring `R`. -/
theorem isZero_relHomology_subtype_of_isOpen_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O Z : Set E} (hO : IsOpen O) (hOZ : IsOpen (O \ Z))
    {m q : ℕ} (hcov : CoveredByDiff Z m) (hdim : m + q < Module.finrank ℝ E)
    {R : Type u} [Ring R] :
    IsZero ((TopPair.ofSubset (X := TopCat.of ↥O)
      ((Subtype.val : ↥O → E) ⁻¹' Zᶜ)).singularHomology (ModuleCat.of R R) q) := by
  let RMod : ModuleCat.{u} R := ModuleCat.of R R
  have h0 := isZero_relHomology_of_isOpen_of_coveredByDiff hO hOZ hcov hdim (R := R)
  have hpre : (Subtype.val : ↥O → E) ⁻¹' Zᶜ = (Subtype.val : ↥O → E) ⁻¹' (O \ Z) := by
    ext ⟨x, hxO⟩
    simp
  let e : TopPair.ofSubset (X := TopCat.of ↥O) ((Subtype.val : ↥O → E) ⁻¹' Zᶜ) ≅
      TopPair.ofInclusion (X := TopCat.of E) (Set.sdiff_subset (s := O) (t := Z)) :=
    eqToIso (by rw [hpre]) ≪≫
      TopPair.ofSubsetPreimageValIso (X := TopCat.of E) (Set.sdiff_subset (s := O) (t := Z))
  have hIso : ((TopPair.ofSubset (X := TopCat.of ↥O)
      ((Subtype.val : ↥O → E) ⁻¹' Zᶜ)).singularHomology RMod q) ≅
      ((TopPair.ofInclusion (X := TopCat.of E)
        (Set.sdiff_subset (s := O) (t := Z))).singularHomology RMod q) :=
    (eqToIso (TopPair.singularHomologyFunctor_obj _ RMod q)).symm ≪≫
      (TopPair.singularHomologyFunctor RMod q).mapIso e ≪≫
      eqToIso (TopPair.singularHomologyFunctor_obj _ RMod q)
  exact h0.of_iso hIso

/-- **Codimension surjectivity on open subspaces**: when `O ⊆ E` is open, `O \ Z` is open,
`CoveredByDiff Z m`, and `m + q < dim_ℝ E`, the inclusion `O \ Z ↪ O` induces an epimorphism
`H_q(O \ Z; R) ⟶ H_q(O; R)` for every ring `R`. -/
theorem epi_singularHomologyMap_inclusion_of_isOpen_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O Z : Set E} (hO : IsOpen O) (hOZ : IsOpen (O \ Z))
    {m q : ℕ} (hcov : CoveredByDiff Z m) (hdim : m + q < Module.finrank ℝ E)
    {R : Type u} [Ring R] :
    Epi (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
      (TopCat.ofHom ⟨Set.inclusion (Set.sdiff_subset (s := O) (t := Z)),
        continuous_inclusion Set.sdiff_subset⟩)) := by
  rw [TauCeti.singularHomologyFunctor_obj_map]
  exact (TopPair.ofInclusion (X := TopCat.of E)
    (Set.sdiff_subset (s := O) (t := Z))).epi_homologyMap_map_of_isZero
    (ModuleCat.of R R) (isZero_relHomology_of_isOpen_of_coveredByDiff hO hOZ hcov hdim)

/-- **Codimension isomorphism on open subspaces**: when `O ⊆ E` is open, `O \ Z` is open,
`CoveredByDiff Z m`, and `m + q + 1 < dim_ℝ E`, the inclusion `O \ Z ↪ O` induces an
isomorphism `H_q(O \ Z; R) ≅ H_q(O; R)` for every ring `R`. -/
theorem isIso_singularHomologyMap_inclusion_of_isOpen_of_coveredByDiff {E : Type 0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O Z : Set E} (hO : IsOpen O) (hOZ : IsOpen (O \ Z))
    {m q : ℕ} (hcov : CoveredByDiff Z m) (hdim : m + q + 1 < Module.finrank ℝ E)
    {R : Type u} [Ring R] :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
      (TopCat.ofHom ⟨Set.inclusion (Set.sdiff_subset (s := O) (t := Z)),
        continuous_inclusion Set.sdiff_subset⟩)) := by
  rw [TauCeti.singularHomologyFunctor_obj_map]
  exact (TopPair.ofInclusion (X := TopCat.of E)
    (Set.sdiff_subset (s := O) (t := Z))).isIso_homologyMap_map_of_isZero
    (ModuleCat.of R R)
    (isZero_relHomology_of_isOpen_of_coveredByDiff hO hOZ hcov (by omega))
    (isZero_relHomology_of_isOpen_of_coveredByDiff hO hOZ hcov (by omega))

end OpenSubspace

end AlgebraicGeometry

end
