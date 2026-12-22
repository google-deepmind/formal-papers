/-
Copyright (c) 2026 PaperLib. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib
-/
module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.RealizationPullback

/-!
# Geometric Realization of Minimal Kan Fibrations as Serre Fibrations

This module proves that the geometric realization `|q| : |M| ⟶ |B|` of every minimal Kan
fibration `q : M ⟶ B` in `SSet.{u}` is a Serre fibration
(`SSet.mem_serreFibrations_toTop_of_isMinimalFibration`).

## Proof outline

1. By the compactness reduction `SSet.mem_serreFibrations_toTop_of_forall_finite` (from
   `RealizationPullback.lean`), it suffices to prove the theorem when the base `A` is finite.
2. Over a finite simplicial set `A`, we prove by strong induction on the number of nondegenerate
   simplices of `A` that `|q| : |M| ⟶ |A|` is locally trivial (`IsLocallyTrivialMap`), i.e.,
   every point `b : |A|` admits an open neighborhood `V` and a fiber-preserving homeomorphism
   `|q| ⁻¹' V ≃ₜ V × F`.
   * At each inductive step we peel off a top-dimensional nondegenerate `d`-simplex via
     `SSet.exists_peel_simplex_of_finite`, yielding a pushout `A ≅ A' ∪_{∂Δ[d]} Δ[d]`.
   * Over the open cell interior `|A| \ |A'|`, triviality follows directly from
     `SSet.exists_trivialization_toTop_pullback_stdSimplex`.
   * Over a point `b' ∈ |A'|`, an inductive trivialization over `V' ⊆ |A'|` extends across the
     `d`-cell: trivially when `d = 0` (disjoint union), and via the radial collar retraction
     `SSet.stdSimplexComplBarycenterHomeo` when `d = n + 1`, using
     `SSet.isPullback_toTop_of_finite` on the boundary and properness of the quotient map
     `|A'| ⊕ |Δ[n + 1]| → |A|` (`SSet.isQuotientMap_prodMap_restrictPreimage_of_isProperMap`) for
     continuity of the inverse without assuming local compactness of the fiber.
3. Finally, on each clopen fiber-type component containing the image of a cube homotopy, local
   triviality furnishes `Bundle.Trivialization F₀`, so
   `TauCeti.hasHomotopyLiftingProperty_cube_of_exists_trivialization` yields the homotopy lifting
   property for cubes.

## Main declarations

* `SSet.mem_serreFibrations_toTop_of_isMinimalFibration`
-/

public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MorphismProperty HomotopicalAlgebra Convexity unitInterval

open scoped Topology

universe u

namespace SSet

private def IsLocallyTrivialMap {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  ∀ b : B, ∃ (V : Set B) (_ : IsOpen V) (_ : b ∈ V)
    (F : Type u) (_ : TopologicalSpace F) (φ : (p ⁻¹' V) ≃ₜ V × F),
    ∀ z : p ⁻¹' V, (φ z).1.val = p z.val

private noncomputable def homeoOfIsQuotientMapInj {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Topology.IsQuotientMap f) (hinj : Function.Injective f) : X ≃ₜ Y :=
  let e : X ≃ Y := Equiv.ofBijective f ⟨hinj, hf.surjective⟩
  { toEquiv := e
    continuous_toFun := hf.continuous
    continuous_invFun := by
      rw [hf.continuous_iff]
      convert continuous_id using 1
      funext x
      exact e.symm_apply_apply x }

private lemma homeoOfIsQuotientMapInj_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Topology.IsQuotientMap f) (hinj : Function.Injective f) (x : X) :
    homeoOfIsQuotientMapInj hf hinj x = f x := rfl

private lemma isQuotientMap_restrictPreimage_right {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Z} {g : Y → Z} (hq : Topology.IsQuotientMap (Sum.elim f g))
    {U : Set Z} (hU : IsOpen U) (hdisj : ∀ x, f x ∉ U) :
    Topology.IsQuotientMap (U.restrictPreimage g) := by
  have hqU := isQuotientMap_restrictPreimage_of_isOpen hq hU
  have hsurj : Function.Surjective (U.restrictPreimage g) := by
    rintro ⟨z, hz⟩
    obtain ⟨x | y, rfl⟩ := hq.surjective z
    · exact absurd hz (hdisj x)
    · exact ⟨⟨y, hz⟩, rfl⟩
  refine ⟨.of_isOpen_preimage_iff_isOpen fun W ↦
      ⟨fun hW ↦ ?_, fun hW ↦ hW.preimage (hq.continuous.comp continuous_inr).restrictPreimage⟩,
    hsurj⟩
  rw [← hqU.isCoinducing.isOpen_preimage]
  have hopen_sum : IsOpen (Sum.inr '' ((Subtype.val : g ⁻¹' U → Y) ''
      (U.restrictPreimage g ⁻¹' W)) : Set (X ⊕ Y)) :=
    Topology.IsOpenEmbedding.inr.isOpenMap _
      ((hU.preimage (hq.continuous.comp continuous_inr)).isOpenMap_subtypeVal _ hW)
  have hpre : (U.restrictPreimage (Sum.elim f g) ⁻¹' W) =
      (Subtype.val : Sum.elim f g ⁻¹' U → X ⊕ Y) ⁻¹'
        (Sum.inr '' ((Subtype.val : g ⁻¹' U → Y) '' (U.restrictPreimage g ⁻¹' W))) := by
    ext ⟨x | y, h⟩
    · exact absurd h (hdisj x)
    · simp only [Set.mem_preimage, Set.mem_image, Sum.inr.injEq, exists_eq_right,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun hw ↦ ⟨h, hw⟩, fun ⟨_, hw⟩ ↦ hw⟩
  rw [hpre]
  exact hopen_sum.preimage continuous_subtypeVal

private noncomputable def collarRadialProj {n : ℕ} (w : StdSimplex ℝ (Fin (n + 2)))
    (hw : w ≠ stdSimplexBarycenter (n + 1)) : StdSimplex ℝ (Fin (n + 2)) where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦
    (w.weights k - stdSimplexMinWeight w) / (1 - ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w)
  nonneg k := by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    have hlt : ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w < 1 :=
      (mul_stdSimplexMinWeight_le_one w).lt_of_ne
        (mt (mul_stdSimplexMinWeight_eq_one_iff w).1 hw)
    exact div_nonneg (sub_nonneg.2 (stdSimplexMinWeight_le w k)) (sub_pos.2 hlt).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    have hlt : ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w < 1 :=
      (mul_stdSimplexMinWeight_le_one w).lt_of_ne
        (mt (mul_stdSimplexMinWeight_eq_one_iff w).1 hw)
    have hpos : 1 - ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w ≠ 0 := (sub_pos.2 hlt).ne'
    rw [← Finset.sum_div, Finset.sum_sub_distrib, w.total_of_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact div_self hpos

private lemma collarRadialProj_mem_boundary {n : ℕ} (w : StdSimplex ℝ (Fin (n + 2)))
    (hw : w ≠ stdSimplexBarycenter (n + 1)) :
    ∃ k : Fin (n + 2), (collarRadialProj w hw).weights k = 0 := by
  obtain ⟨k, hk⟩ := exists_weights_eq_stdSimplexMinWeight w
  exact ⟨k, by simp [collarRadialProj, hk]⟩

private lemma collarRadialProj_of_boundary {n : ℕ} (w : StdSimplex ℝ (Fin (n + 2)))
    (hbd : ∃ k : Fin (n + 2), w.weights k = 0) (hw : w ≠ stdSimplexBarycenter (n + 1)) :
    collarRadialProj w hw = w := by
  have hm : stdSimplexMinWeight w = 0 := (stdSimplexMinWeight_eq_zero_iff w).2 hbd
  apply StdSimplex.ext
  ext k
  simp [collarRadialProj, hm]

private lemma continuous_collarRadialProj (n : ℕ) :
    Continuous fun w : {w : StdSimplex ℝ (Fin (n + 2)) // w ≠ stdSimplexBarycenter (n + 1)} ↦
      collarRadialProj w.val w.property := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).continuous_iff,
    continuous_pi_iff]
  intro k
  have hnum : Continuous fun w : {w : StdSimplex ℝ (Fin (n + 2)) //
      w ≠ stdSimplexBarycenter (n + 1)} ↦ w.val.weights k - stdSimplexMinWeight w.val :=
    ((StdSimplex.continuous_weights_apply ℝ k).comp continuous_subtypeVal).sub
      ((continuous_stdSimplexMinWeight (n + 1)).comp continuous_subtypeVal)
  have hden : Continuous fun w : {w : StdSimplex ℝ (Fin (n + 2)) //
      w ≠ stdSimplexBarycenter (n + 1)} ↦ 1 - ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w.val :=
    continuous_const.sub (continuous_const.mul
      ((continuous_stdSimplexMinWeight (n + 1)).comp continuous_subtypeVal))
  refine hnum.div hden fun w ↦ ?_
  have hlt : ((n + 2 : ℕ) : ℝ) * stdSimplexMinWeight w.val < 1 :=
    (mul_stdSimplexMinWeight_le_one w.val).lt_of_ne
      (mt (mul_stdSimplexMinWeight_eq_one_iff w.val).1 w.property)
  exact (sub_pos.2 hlt).ne'

private lemma exists_collar_retraction (n : ℕ) :
    let N_Δ : Set |(Δ[n + 1] : SSet.{u})| :=
      Set.ofPred fun z ↦ ⦋n + 1⦌.toTopHomeo z ≠ stdSimplexBarycenter (n + 1)
    ∃ (hbd_ne : ∀ u : |(∂Δ[n + 1] : SSet.{u})|,
        toTop.map (boundary.{u} (n + 1)).ι u ∈ N_Δ)
      (r : N_Δ → |(∂Δ[n + 1] : SSet.{u})|),
      Continuous r ∧
      ∀ u : |(∂Δ[n + 1] : SSet.{u})|,
        r ⟨toTop.map (boundary.{u} (n + 1)).ι u, hbd_ne u⟩ = u := by
  intro N_Δ
  let μ_ce : Topology.IsClosedEmbedding (toTop.map (boundary.{u} (n + 1)).ι) :=
    isClosedEmbedding_toTop_map_of_mono (boundary.{u} (n + 1)).ι
  have hbd_ne : ∀ u : |(∂Δ[n + 1] : SSet.{u})|,
      toTop.map (boundary.{u} (n + 1)).ι u ∈ N_Δ := by
    intro u heq
    obtain ⟨k, hk⟩ := (mem_range_toTopHomeo_comp_boundary_ι_iff
      (⦋n + 1⦌.toTopHomeo (toTop.map (boundary.{u} (n + 1)).ι u))).1 ⟨u, by simp⟩
    rw [heq, stdSimplexBarycenter_weights] at hk
    exact (inv_ne_zero (by positivity)) hk
  let r_std : N_Δ → Set.range (toTop.map (boundary.{u} (n + 1)).ι) := fun z ↦
    ⟨⦋n + 1⦌.toTopHomeo.symm (collarRadialProj (⦋n + 1⦌.toTopHomeo z.val) z.property), by
      have hbd := collarRadialProj_mem_boundary (⦋n + 1⦌.toTopHomeo z.val) z.property
      exact (mem_range_toTopHomeo_comp_boundary_ι_iff _).2 hbd⟩
  let r : N_Δ → |(∂Δ[n + 1] : SSet.{u})| := fun z ↦ μ_ce.toHomeomorph.symm (r_std z)
  have hr_cont : Continuous r :=
    μ_ce.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk
      (⦋n + 1⦌.toTopHomeo.symm.continuous.comp
        ((continuous_collarRadialProj n).comp (Continuous.subtype_mk
          (⦋n + 1⦌.toTopHomeo.continuous.comp continuous_subtypeVal) fun z ↦ z.property)))
      fun z ↦ (r_std z).property)
  refine ⟨hbd_ne, r, hr_cont, fun u ↦ ?_⟩
  apply μ_ce.injective
  have hbd := (mem_range_toTopHomeo_comp_boundary_ι_iff
    (⦋n + 1⦌.toTopHomeo (toTop.map (boundary.{u} (n + 1)).ι u))).1 ⟨u, by simp⟩
  have hval : toTop.map (boundary.{u} (n + 1)).ι
      (r ⟨toTop.map (boundary.{u} (n + 1)).ι u, hbd_ne u⟩) =
      (r_std ⟨toTop.map (boundary.{u} (n + 1)).ι u, hbd_ne u⟩).val :=
    congrArg Subtype.val (μ_ce.toHomeomorph.apply_symm_apply
      (r_std ⟨toTop.map (boundary.{u} (n + 1)).ι u, hbd_ne u⟩))
  rw [hval]
  have hcol := collarRadialProj_of_boundary
    (⦋n + 1⦌.toTopHomeo (toTop.map (boundary.{u} (n + 1)).ι u)) hbd (hbd_ne u)
  exact (congrArg (fun x ↦ ⦋n + 1⦌.toTopHomeo.symm x) hcol).trans
    (⦋n + 1⦌.toTopHomeo.symm_apply_apply (toTop.map (boundary.{u} (n + 1)).ι u))

/-! ### 1. Extending Local Triviality across a Single Cell Attachment -/

private lemma isLocallyTrivialMap_extend_cell_zero {A M M' : SSet.{u}} {A' : A.Subcomplex}
    {g : (∂Δ[0] : SSet.{u}) ⟶ A'} {cell : (Δ[0] : SSet.{u}) ⟶ A}
    {q : M ⟶ A} {q' : M' ⟶ A'} {i'_M : M' ⟶ M} [Mono i'_M]
    (hpo_topA : IsPushout (toTop.map g) (toTop.map (boundary.{u} 0).ι)
      (toTop.map A'.ι) (toTop.map cell))
    (hpbX : IsPullback i'_M q' q A'.ι)
    (hpre_topA : (toTop.map cell) ⁻¹' Set.range (toTop.map A'.ι) =
      Set.range (toTop.map (boundary.{u} 0).ι))
    (hrange_iM : Set.range (toTop.map i'_M) = (toTop.map q) ⁻¹' Set.range (toTop.map A'.ι))
    {b' : |A'.toSSet|} {V' : Set |A'.toSSet|} (hV' : IsOpen V') (hbV' : b' ∈ V')
    {F' : Type u} [htopF' : TopologicalSpace F']
    (e' : (toTop.map q' ⁻¹' V') ≃ₜ V' × F')
    (he' : ∀ z : toTop.map q' ⁻¹' V', (e' z).1.val = toTop.map q' z.val) :
    ∃ (V : Set |A|) (_ : IsOpen V) (_ : toTop.map A'.ι b' ∈ V)
      (F : Type u) (_ : TopologicalSpace F) (φ : (toTop.map q ⁻¹' V) ≃ₜ V × F),
      ∀ z : toTop.map q ⁻¹' V, (φ z).1.val = toTop.map q z.val := by
  have hquotA := isQuotientMap_sumElim_of_isPushout hpo_topA
  have hempty_bd : IsEmpty |(∂Δ[0] : SSet.{u})| := by
    refine ⟨fun p ↦ ?_⟩
    obtain ⟨k, hk⟩ := (mem_range_toTopHomeo_comp_boundary_ι_iff
      (⦋0⦌.toTopHomeo (toTop.map (boundary.{u} 0).ι p))).1 ⟨p, by simp⟩
    have h1 : (⦋0⦌.toTopHomeo (toTop.map (boundary.{u} 0).ι p)).weights k = 1 := by
      have ht := (⦋0⦌.toTopHomeo (toTop.map (boundary.{u} 0).ι p)).total_of_fintype
      rw [Fin.sum_univ_one] at ht
      rwa [Fin.eq_zero k]
    linarith
  let V : Set |A| := toTop.map A'.ι '' V'
  have hi'_ce : Topology.IsClosedEmbedding (toTop.map A'.ι) :=
    isClosedEmbedding_toTop_map_of_mono A'.ι
  have hi'M_ce : Topology.IsClosedEmbedding (toTop.map i'_M) :=
    isClosedEmbedding_toTop_map_of_mono i'_M
  have hpreA' : toTop.map A'.ι ⁻¹' V = V' := Set.preimage_image_eq V' hi'_ce.injective
  have hprecell : toTop.map cell ⁻¹' V = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x', _, hx'⟩
    have hz' : z ∈ (toTop.map cell) ⁻¹' Set.range (toTop.map A'.ι) := ⟨x', hx'⟩
    rw [hpre_topA] at hz'
    obtain ⟨p, _⟩ := hz'
    exact hempty_bd.elim p
  have hVopen : IsOpen V := by
    rw [← hquotA.isCoinducing.isOpen_preimage, isOpen_sum_iff]
    exact ⟨hpreA'.symm ▸ hV', hprecell.symm ▸ isOpen_empty⟩
  let hV_homeo : (V' : Type u) ≃ₜ (V : Type u) :=
    { toFun := fun x ↦ ⟨toTop.map A'.ι x.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨hi'_ce.toHomeomorph.symm ⟨y.val, by
          rcases y.property with ⟨x, _, hx⟩; exact ⟨x, hx⟩⟩, by
        rcases y.property with ⟨x, hx, hxy⟩
        have heqx : hi'_ce.toHomeomorph.symm ⟨y.val, ⟨x, hxy⟩⟩ = x :=
          hi'_ce.injective ((congrArg Subtype.val
            (hi'_ce.toHomeomorph.apply_symm_apply ⟨y.val, ⟨x, hxy⟩⟩)).trans hxy.symm)
        simpa [heqx] using hx⟩
      left_inv := fun x ↦ Subtype.ext (hi'_ce.injective
        (congrArg Subtype.val
          (hi'_ce.toHomeomorph.apply_symm_apply ⟨toTop.map A'.ι x.val, ⟨x.val, rfl⟩⟩)))
      right_inv := fun y ↦ Subtype.ext (by
        change toTop.map A'.ι (hi'_ce.toHomeomorph.symm ⟨y.val, _⟩) = y.val
        exact congrArg Subtype.val (hi'_ce.toHomeomorph.apply_symm_apply ⟨y.val, by
          rcases y.property with ⟨x, _, hx⟩; exact ⟨x, hx⟩⟩))
      continuous_toFun := Continuous.subtype_mk
        ((toTop.map A'.ι).hom.continuous.comp continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk
        (hi'_ce.toHomeomorph.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtypeVal fun y ↦ by
            rcases y.property with ⟨x, _, hx⟩; exact ⟨x, hx⟩)) fun y ↦ by
          rcases y.property with ⟨x, hx, hxy⟩
          have heqx : hi'_ce.toHomeomorph.symm ⟨y.val, ⟨x, hxy⟩⟩ = x :=
            hi'_ce.injective ((congrArg Subtype.val
              (hi'_ce.toHomeomorph.apply_symm_apply ⟨y.val, ⟨x, hxy⟩⟩)).trans hxy.symm)
          simpa [heqx] using hx }
  have hM_pre : (toTop.map i'_M) '' (toTop.map q' ⁻¹' V') = toTop.map q ⁻¹' V := by
    ext m
    constructor
    · rintro ⟨m', hm', rfl⟩
      change toTop.map q (toTop.map i'_M m') ∈ V
      have h1 : toTop.map q (toTop.map i'_M m') = toTop.map A'.ι (toTop.map q' m') := by
        change (toTop.map i'_M ≫ toTop.map q) m' = (toTop.map q' ≫ toTop.map A'.ι) m'
        rw [← toTop.map_comp, ← toTop.map_comp, hpbX.w]
      rw [h1]
      exact ⟨toTop.map q' m', hm', rfl⟩
    · intro hm
      have hm_ran : m ∈ Set.range (toTop.map i'_M) := by
        rw [hrange_iM]
        rcases hm with ⟨x', _, hx'⟩
        exact ⟨x', hx'⟩
      obtain ⟨m', rfl⟩ := hm_ran
      refine ⟨m', ?_, rfl⟩
      change toTop.map q' m' ∈ V'
      rw [← hpreA']
      change toTop.map A'.ι (toTop.map q' m') ∈ V
      have h1 : toTop.map A'.ι (toTop.map q' m') = toTop.map q (toTop.map i'_M m') := by
        change (toTop.map q' ≫ toTop.map A'.ι) m' = (toTop.map i'_M ≫ toTop.map q) m'
        rw [← toTop.map_comp, ← toTop.map_comp, hpbX.w]
      rw [h1]
      exact hm
  let hM_homeo : (toTop.map q' ⁻¹' V' : Type u) ≃ₜ (toTop.map q ⁻¹' V : Type u) :=
    { toFun := fun z ↦ ⟨toTop.map i'_M z.val, (Set.ext_iff.1 hM_pre _).1 ⟨z.val, z.property, rfl⟩⟩
      invFun := fun z ↦ ⟨hi'M_ce.toHomeomorph.symm ⟨z.val, by
          have hz := (Set.ext_iff.1 hM_pre z.val).2 z.property
          rcases hz with ⟨m', _, hm'⟩; exact ⟨m', hm'⟩⟩, by
        have hz := (Set.ext_iff.1 hM_pre z.val).2 z.property
        rcases hz with ⟨m', hm', hmz⟩
        have heqm : hi'M_ce.toHomeomorph.symm ⟨z.val, ⟨m', hmz⟩⟩ = m' :=
          hi'M_ce.injective ((congrArg Subtype.val
            (hi'M_ce.toHomeomorph.apply_symm_apply ⟨z.val, ⟨m', hmz⟩⟩)).trans hmz.symm)
        simpa [heqm] using hm'⟩
      left_inv := fun z ↦ Subtype.ext (hi'M_ce.injective
        (congrArg Subtype.val
          (hi'M_ce.toHomeomorph.apply_symm_apply ⟨toTop.map i'_M z.val, ⟨z.val, rfl⟩⟩)))
      right_inv := fun z ↦ Subtype.ext (by
        change toTop.map i'_M (hi'M_ce.toHomeomorph.symm ⟨z.val, _⟩) = z.val
        exact congrArg Subtype.val (hi'M_ce.toHomeomorph.apply_symm_apply ⟨z.val, by
          have hz := (Set.ext_iff.1 hM_pre z.val).2 z.property
          rcases hz with ⟨m', _, hm'⟩; exact ⟨m', hm'⟩⟩))
      continuous_toFun := Continuous.subtype_mk
        ((toTop.map i'_M).hom.continuous.comp continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk
        (hi'M_ce.toHomeomorph.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtypeVal fun z ↦ by
            have hz := (Set.ext_iff.1 hM_pre z.val).2 z.property
            rcases hz with ⟨m', _, hm'⟩; exact ⟨m', hm'⟩)) fun z ↦ by
          have hz := (Set.ext_iff.1 hM_pre z.val).2 z.property
          rcases hz with ⟨m', hm', hmz⟩
          have heqm : hi'M_ce.toHomeomorph.symm ⟨z.val, ⟨m', hmz⟩⟩ = m' :=
            hi'M_ce.injective ((congrArg Subtype.val
              (hi'M_ce.toHomeomorph.apply_symm_apply ⟨z.val, ⟨m', hmz⟩⟩)).trans hmz.symm)
          simpa [heqm] using hm' }
  refine ⟨V, hVopen, ⟨b', hbV', rfl⟩, F', htopF',
    hM_homeo.symm.trans (e'.trans (hV_homeo.prodCongr (Homeomorph.refl F'))), fun z ↦ ?_⟩
  have hz' := he' (hM_homeo.symm z)
  change toTop.map A'.ι (e' (hM_homeo.symm z)).1.val = toTop.map q z.val
  rw [hz']
  have hw1 : toTop.map A'.ι (toTop.map q' (hM_homeo.symm z).val) =
      toTop.map q (toTop.map i'_M (hM_homeo.symm z).val) := by
    change (toTop.map q' ≫ toTop.map A'.ι) _ = (toTop.map i'_M ≫ toTop.map q) _
    rw [← toTop.map_comp, ← toTop.map_comp, hpbX.w]
  rw [hw1]
  exact congrArg (toTop.map q) (congrArg Subtype.val (hM_homeo.apply_symm_apply z))

private lemma isLocallyTrivialMap_extend_cell_interior {d : ℕ}
    {A M M' M_c M_bd : SSet.{u}} {A' : A.Subcomplex}
    {g : (∂Δ[d] : SSet.{u}) ⟶ A'} {cell : (Δ[d] : SSet.{u}) ⟶ A}
    {q : M ⟶ A} {i'_M : M' ⟶ M} {cell_M : M_c ⟶ M} {q_c : M_c ⟶ Δ[d]}
    {g_M : M_bd ⟶ M'} {i_M : M_bd ⟶ M_c}
    (hpo_topA : IsPushout (toTop.map g) (toTop.map (boundary.{u} d).ι)
      (toTop.map A'.ι) (toTop.map cell))
    (hpo_topM : IsPushout (toTop.map g_M) (toTop.map i_M)
      (toTop.map i'_M) (toTop.map cell_M))
    (hpbY : IsPullback cell_M q_c q cell)
    (hpre_topA : (toTop.map cell) ⁻¹' Set.range (toTop.map A'.ι) =
      Set.range (toTop.map (boundary.{u} d).ι))
    (hpre_topM : (toTop.map cell_M) ⁻¹' Set.range (toTop.map i'_M) =
      Set.range (toTop.map i_M))
    (hrange_iM : Set.range (toTop.map i'_M) = (toTop.map q) ⁻¹' Set.range (toTop.map A'.ι))
    {F_c : Type u} [htopFc : TopologicalSpace F_c]
    (e_c : |M_c| ≃ₜ F_c × |(Δ[d] : SSet.{u})|)
    (he_c_snd : ∀ m : |M_c|, (e_c m).2 = toTop.map q_c m)
    {b : |A|} (hb : b ∉ Set.range (toTop.map A'.ι)) :
    ∃ (V : Set |A|) (_ : IsOpen V) (_ : b ∈ V)
      (F : Type u) (_ : TopologicalSpace F) (φ : (toTop.map q ⁻¹' V) ≃ₜ V × F),
      ∀ z : toTop.map q ⁻¹' V, (φ z).1.val = toTop.map q z.val := by
  have hquotA := isQuotientMap_sumElim_of_isPushout hpo_topA
  have hquotM := isQuotientMap_sumElim_of_isPushout hpo_topM
  let U : Set |A| := (Set.range (toTop.map A'.ι))ᶜ
  have hUopen : IsOpen U := (isClosedEmbedding_toTop_map_of_mono A'.ι).isClosed_range.isOpen_compl
  have hpre_U : toTop.map cell ⁻¹' U = (Set.range (toTop.map (boundary.{u} d).ι))ᶜ := by
    ext z; simp [U, ← hpre_topA]
  have hcell_inj : Function.Injective (U.restrictPreimage (toTop.map cell)) := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
    apply Subtype.ext
    have hnot : z₁ ∉ Set.range (toTop.map (boundary.{u} d).ι) := (Set.ext_iff.1 hpre_U z₁).1 hz₁
    exact inj_outside_of_isPushout_topCat hpo_topA hnot (congrArg Subtype.val heq)
  have hcell_quot : Topology.IsQuotientMap (U.restrictPreimage (toTop.map cell)) :=
    isQuotientMap_restrictPreimage_right hquotA hUopen fun x' hx' ↦ hx' ⟨x', rfl⟩
  let e_U : (toTop.map cell ⁻¹' U) ≃ₜ U := homeoOfIsQuotientMapInj hcell_quot hcell_inj
  have hdisjM : ∀ m' : |M'|, toTop.map i'_M m' ∉ toTop.map q ⁻¹' U := fun m' h ↦ by
    have hmem : toTop.map i'_M m' ∈ (toTop.map q) ⁻¹' Set.range (toTop.map A'.ι) := by
      rw [← hrange_iM]; exact ⟨m', rfl⟩
    exact h hmem
  have hcellM_inj :
      Function.Injective ((toTop.map q ⁻¹' U).restrictPreimage (toTop.map cell_M)) := by
    rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
    apply Subtype.ext
    have hnot : m₁ ∉ Set.range (toTop.map i_M) := by
      rw [← hpre_topM]
      intro h
      have hmem : toTop.map cell_M m₁ ∈ (toTop.map q) ⁻¹' Set.range (toTop.map A'.ι) := by
        rw [← hrange_iM]; exact h
      exact hm₁ hmem
    exact inj_outside_of_isPushout_topCat hpo_topM hnot (congrArg Subtype.val heq)
  have hcellM_quot : Topology.IsQuotientMap
      ((toTop.map q ⁻¹' U).restrictPreimage (toTop.map cell_M)) :=
    isQuotientMap_restrictPreimage_right hquotM
      (hUopen.preimage (toTop.map q).hom.continuous) hdisjM
  let e_UM : (toTop.map cell_M ⁻¹' (toTop.map q ⁻¹' U)) ≃ₜ (toTop.map q ⁻¹' U) :=
    homeoOfIsQuotientMapInj hcellM_quot hcellM_inj
  let e_res : (toTop.map cell_M ⁻¹' (toTop.map q ⁻¹' U)) ≃ₜ (toTop.map cell ⁻¹' U) × F_c :=
    { toFun := fun m ↦ (⟨(e_c m.val).2, by
          have h1 : toTop.map cell (e_c m.val).2 = toTop.map q (toTop.map cell_M m.val) := by
            rw [he_c_snd]
            change (toTop.map q_c ≫ toTop.map cell) m.val = (toTop.map cell_M ≫ toTop.map q) m.val
            rw [← toTop.map_comp, ← toTop.map_comp, hpbY.w]
          change toTop.map cell (e_c m.val).2 ∈ U
          rw [h1]; exact m.property⟩, (e_c m.val).1)
      invFun := fun p ↦ ⟨e_c.symm (p.2, p.1.val), by
        change toTop.map q (toTop.map cell_M (e_c.symm (p.2, p.1.val))) ∈ U
        have h1 : toTop.map q (toTop.map cell_M (e_c.symm (p.2, p.1.val))) =
            toTop.map cell (toTop.map q_c (e_c.symm (p.2, p.1.val))) := by
          change (toTop.map cell_M ≫ toTop.map q) _ = (toTop.map q_c ≫ toTop.map cell) _
          rw [← toTop.map_comp, ← toTop.map_comp, hpbY.w]
        rw [h1, ← he_c_snd, e_c.apply_symm_apply]
        exact p.1.property⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Prod.ext (Subtype.ext (by simp)) (by simp)
      continuous_toFun :=
        (Continuous.subtype_mk (continuous_snd.comp (e_c.continuous.comp continuous_subtypeVal))
          fun m ↦ by
            have h1 : toTop.map cell (e_c m.val).2 = toTop.map q (toTop.map cell_M m.val) := by
              rw [he_c_snd]
              change (toTop.map q_c ≫ toTop.map cell) m.val = (toTop.map cell_M ≫ toTop.map q) m.val
              rw [← toTop.map_comp, ← toTop.map_comp, hpbY.w]
            change toTop.map cell (e_c m.val).2 ∈ U
            rw [h1]; exact m.property).prodMk
          (continuous_fst.comp (e_c.continuous.comp continuous_subtypeVal))
      continuous_invFun := Continuous.subtype_mk (e_c.symm.continuous.comp
        (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))) fun p ↦ by
          change toTop.map q (toTop.map cell_M (e_c.symm (p.2, p.1.val))) ∈ U
          have h1 : toTop.map q (toTop.map cell_M (e_c.symm (p.2, p.1.val))) =
              toTop.map cell (toTop.map q_c (e_c.symm (p.2, p.1.val))) := by
            change (toTop.map cell_M ≫ toTop.map q) _ = (toTop.map q_c ≫ toTop.map cell) _
            rw [← toTop.map_comp, ← toTop.map_comp, hpbY.w]
          rw [h1, ← he_c_snd, e_c.apply_symm_apply]
          exact p.1.property }
  let Φ : (toTop.map q ⁻¹' U) ≃ₜ U × F_c :=
    e_UM.symm.trans (e_res.trans (e_U.prodCongr (Homeomorph.refl F_c)))
  refine ⟨U, hUopen, hb, F_c, htopFc, Φ, fun z ↦ ?_⟩
  have hstep1 : (Φ z).1.val = toTop.map cell (e_c (e_UM.symm z).val).2 := by
    change (e_U (e_res (e_UM.symm z)).1).val = _
    rw [homeoOfIsQuotientMapInj_apply]
    rfl
  rw [hstep1, he_c_snd]
  have h1 : toTop.map cell (toTop.map q_c (e_UM.symm z).val) =
      toTop.map q (toTop.map cell_M (e_UM.symm z).val) := by
    change (toTop.map q_c ≫ toTop.map cell) _ = (toTop.map cell_M ≫ toTop.map q) _
    rw [← toTop.map_comp, ← toTop.map_comp, hpbY.w]
  have h2 : toTop.map cell_M (e_UM.symm z).val = z.val := by
    have ha := congrArg Subtype.val (e_UM.apply_symm_apply z)
    rwa [homeoOfIsQuotientMapInj_apply] at ha
  rw [h1, h2]

private lemma isLocallyTrivialMap_extend_cell_collar {n : ℕ}
    {A M M' M_c M_bd : SSet.{u}} {A' : A.Subcomplex} [A'.toSSet.Finite]
    {g : (∂Δ[n + 1] : SSet.{u}) ⟶ A'} {cell : (Δ[n + 1] : SSet.{u}) ⟶ A}
    {q : M ⟶ A} {q' : M' ⟶ A'} {i'_M : M' ⟶ M} [Mono i'_M]
    {cell_M : M_c ⟶ M} {q_c : M_c ⟶ Δ[n + 1]}
    {g_M : M_bd ⟶ M'} {i_M : M_bd ⟶ M_c} [Mono i_M] {q_bd : M_bd ⟶ ∂Δ[n + 1]}
    (hpo : IsPushout g (boundary.{u} (n + 1)).ι A'.ι cell)
    (hpo_topM : IsPushout (toTop.map g_M) (toTop.map i_M)
      (toTop.map i'_M) (toTop.map cell_M))
    (hpbX : IsPullback i'_M q' q A'.ι)
    (hpbY : IsPullback cell_M q_c q cell)
    (hpbCX : IsPullback g_M q_bd q' g)
    (hpbC : IsPullback i_M q_bd q_c (boundary.{u} (n + 1)).ι)
    (hw_M : g_M ≫ i'_M = i_M ≫ cell_M)
    (hi_M_q : i_M ≫ q_c = q_bd ≫ (boundary.{u} (n + 1)).ι)
    (hpre_topA : (toTop.map cell) ⁻¹' Set.range (toTop.map A'.ι) =
      Set.range (toTop.map (boundary.{u} (n + 1)).ι))
    (hpre_topM : (toTop.map cell_M) ⁻¹' Set.range (toTop.map i'_M) =
      Set.range (toTop.map i_M))
    {F_c : Type u} [TopologicalSpace F_c]
    (e_c : |M_c| ≃ₜ F_c × |(Δ[n + 1] : SSet.{u})|)
    (he_c_snd : ∀ m : |M_c|, (e_c m).2 = toTop.map q_c m)
    {b' : |A'.toSSet|} {V' : Set |A'.toSSet|} (hV' : IsOpen V') (hbV' : b' ∈ V')
    {F' : Type u} [htopF' : TopologicalSpace F']
    (e' : (toTop.map q' ⁻¹' V') ≃ₜ V' × F')
    (he' : ∀ z : toTop.map q' ⁻¹' V', (e' z).1.val = toTop.map q' z.val) :
    ∃ (V : Set |A|) (_ : IsOpen V) (_ : toTop.map A'.ι b' ∈ V)
      (F : Type u) (_ : TopologicalSpace F) (φ : (toTop.map q ⁻¹' V) ≃ₜ V × F),
      ∀ z : toTop.map q ⁻¹' V, (φ z).1.val = toTop.map q z.val := by
  have hpo_topA : IsPushout (toTop.map g) (toTop.map (boundary.{u} (n + 1)).ι)
      (toTop.map A'.ι) (toTop.map cell) := hpo.map toTop
  have hquotA := isQuotientMap_sumElim_of_isPushout hpo_topA
  have hquotM := isQuotientMap_sumElim_of_isPushout hpo_topM
  have : CompactSpace |A'.toSSet| := compactSpace_toTop_obj_of_finite A'.toSSet
  have : CompactSpace |(Δ[n + 1] : SSet.{u})| := compactSpace_toTop_obj_of_finite Δ[n + 1]
  have hproperA : IsProperMap (Sum.elim (⇑(toTop.map A'.ι)) (⇑(toTop.map cell))) :=
    hquotA.continuous.isProperMap
  let N_Δ : Set |(Δ[n + 1] : SSet.{u})| :=
    Set.ofPred fun z ↦ ⦋n + 1⦌.toTopHomeo z ≠ stdSimplexBarycenter (n + 1)
  have hN_open : IsOpen N_Δ := isOpen_ne.preimage ⦋n + 1⦌.toTopHomeo.continuous
  let μ_ce : Topology.IsClosedEmbedding (toTop.map (boundary.{u} (n + 1)).ι) :=
    isClosedEmbedding_toTop_map_of_mono (boundary.{u} (n + 1)).ι
  obtain ⟨hbd_ne, r, hr_cont, hr_bd⟩ := exists_collar_retraction.{u} n
  -- Open collar `W_Δ` and glued open set `V`.
  let W_Δ : Set |(Δ[n + 1] : SSet.{u})| :=
    Set.ofPred fun z ↦ ∃ hz : z ∈ N_Δ, toTop.map g (r ⟨z, hz⟩) ∈ V'
  have hW_open : IsOpen W_Δ := by
    have hopen_N : IsOpen (Set.ofPred fun z : N_Δ ↦ toTop.map g (r z) ∈ V') :=
      hV'.preimage ((toTop.map g).hom.continuous.comp hr_cont)
    have himg : (Subtype.val : N_Δ → _) ''
        (Set.ofPred fun z : N_Δ ↦ toTop.map g (r z) ∈ V') = W_Δ := by
      ext z
      exact ⟨fun ⟨⟨_, hz⟩, hm, heq⟩ ↦ heq ▸ ⟨hz, hm⟩, fun ⟨hz, hm⟩ ↦ ⟨⟨z, hz⟩, hm, rfl⟩⟩
    rw [← himg]
    exact hN_open.isOpenMap_subtypeVal _ hopen_N
  have hW_bd : ∀ u : |(∂Δ[n + 1] : SSet.{u})|,
      toTop.map (boundary.{u} (n + 1)).ι u ∈ W_Δ ↔ toTop.map g u ∈ V' := fun u ↦
    ⟨fun ⟨_, hm⟩ ↦ hr_bd u ▸ hm, fun hm ↦ ⟨hbd_ne u, by rwa [hr_bd u]⟩⟩
  let V : Set |A| := (toTop.map A'.ι '' V') ∪ (toTop.map cell '' W_Δ)
  have hgw : ∀ u : |(∂Δ[n + 1] : SSet.{u})|,
      toTop.map A'.ι (toTop.map g u) = toTop.map cell (toTop.map (boundary.{u} (n + 1)).ι u) := by
    intro u
    change (toTop.map g ≫ toTop.map A'.ι) u =
      (toTop.map (boundary.{u} (n + 1)).ι ≫ toTop.map cell) u
    rw [← toTop.map_comp, ← toTop.map_comp, hpo.w]
  have hpre_V_A' : toTop.map A'.ι ⁻¹' V = V' := by
    ext x'
    constructor
    · rintro (⟨x'', hx'', heq⟩ | ⟨z, hz, heq⟩)
      · exact (isClosedEmbedding_toTop_map_of_mono A'.ι).injective heq ▸ hx''
      · have hz_bd : z ∈ Set.range (toTop.map (boundary.{u} (n + 1)).ι) := by
          rw [← hpre_topA]; exact ⟨x', heq.symm⟩
        obtain ⟨u, rfl⟩ := hz_bd
        have hgu : toTop.map g u = x' :=
          (isClosedEmbedding_toTop_map_of_mono A'.ι).injective ((hgw u).trans heq)
        exact hgu ▸ (hW_bd u).1 hz
    · exact fun hx' ↦ Or.inl ⟨x', hx', rfl⟩
  have hpre_V_cell : toTop.map cell ⁻¹' V = W_Δ := by
    ext z
    constructor
    · rintro (⟨x', hx', heq⟩ | ⟨z', hz', heq⟩)
      · have hz_bd : z ∈ Set.range (toTop.map (boundary.{u} (n + 1)).ι) := by
          rw [← hpre_topA]; exact ⟨x', heq⟩
        obtain ⟨u, rfl⟩ := hz_bd
        have hgu : toTop.map g u = x' :=
          (isClosedEmbedding_toTop_map_of_mono A'.ι).injective ((hgw u).trans heq.symm)
        exact (hW_bd u).2 (hgu.symm ▸ hx')
      · by_cases hz_bd : z ∈ Set.range (toTop.map (boundary.{u} (n + 1)).ι)
        · obtain ⟨u, rfl⟩ := hz_bd
          have hgu_mem : toTop.map g u ∈ V' := by
            rw [← hpre_V_A']
            change toTop.map A'.ι (toTop.map g u) ∈ V
            rw [hgw u]
            exact Or.inr ⟨z', hz', heq⟩
          exact (hW_bd u).2 hgu_mem
        · exact (inj_outside_of_isPushout_topCat hpo_topA hz_bd heq.symm).symm ▸ hz'
    · exact fun hz ↦ Or.inr ⟨z, hz, rfl⟩
  have hVopen : IsOpen V := by
    rw [← hquotA.isCoinducing.isOpen_preimage, isOpen_sum_iff]
    exact ⟨hpre_V_A'.symm ▸ hV', hpre_V_cell.symm ▸ hW_open⟩
  -- Pullback homeomorphism `α : |M_bd| ≃ₜ {(m', u) | |q'| m' = |g| u}`.
  have hpb_topCX : IsPullback (toTop.map g_M) (toTop.map q_bd) (toTop.map q') (toTop.map g) := by
    have h := isPullback_toTop_of_finite q' g
    exact h.of_iso (toTop.mapIso hpbCX.isoPullback.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [← toTop.map_comp]) (by simp [← toTop.map_comp]) (by simp) (by simp)
  have hpb_topC : IsPullback (toTop.map i_M) (toTop.map q_bd)
      (toTop.map q_c) (toTop.map (boundary.{u} (n + 1)).ι) := by
    have h := isPullback_toTop_of_finite q_c (boundary.{u} (n + 1)).ι
    exact h.of_iso (toTop.mapIso hpbC.isoPullback.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [← toTop.map_comp]) (by simp [← toTop.map_comp]) (by simp) (by simp)
  let PB_CX := TopCat.pullbackConeIsLimit (toTop.map q') (toTop.map g)
  let α : |M_bd| ≃ₜ {p : toTop.obj M' × toTop.obj (∂Δ[n + 1] : SSet.{u}) //
      toTop.map q' p.1 = toTop.map g p.2} :=
    TopCat.homeoOfIso (IsLimit.conePointUniqueUpToIso hpb_topCX.isLimit PB_CX)
  have hα_fst : ∀ x : |M_bd|, (α x).val.1 = toTop.map g_M x := fun x ↦
    ConcreteCategory.congr_hom
      (IsLimit.conePointUniqueUpToIso_hom_comp hpb_topCX.isLimit PB_CX WalkingCospan.left) x
  have hα_snd : ∀ x : |M_bd|, (α x).val.2 = toTop.map q_bd x := fun x ↦
    ConcreteCategory.congr_hom
      (IsLimit.conePointUniqueUpToIso_hom_comp hpb_topCX.isLimit PB_CX WalkingCospan.right) x
  have hiM_ce : Topology.IsClosedEmbedding (toTop.map i_M) :=
    isClosedEmbedding_toTop_map_of_mono i_M
  have htoM'_ran : ∀ (f : F_c) (u : |(∂Δ[n + 1] : SSet.{u})|),
      e_c.symm (f, toTop.map (boundary.{u} (n + 1)).ι u) ∈ Set.range (toTop.map i_M) := by
    intro f u
    have hpbC_ty := (Types.isPullback_iff _ _ _ _).1 (hpb_topC.map (forget TopCat))
    have hqeq : toTop.map q_c (e_c.symm (f, toTop.map (boundary.{u} (n + 1)).ι u)) =
        toTop.map (boundary.{u} (n + 1)).ι u := by rw [← he_c_snd, e_c.apply_symm_apply]
    obtain ⟨m_bd, hm_bd1, _⟩ := hpbC_ty.2.2 _ u hqeq
    exact ⟨m_bd, hm_bd1⟩
  let toMbd : F_c × |(∂Δ[n + 1] : SSet.{u})| → |M_bd| := fun p ↦
    hiM_ce.toHomeomorph.symm ⟨e_c.symm (p.1, toTop.map (boundary.{u} (n + 1)).ι p.2),
      htoM'_ran p.1 p.2⟩
  have htoMbd_cont : Continuous toMbd :=
    hiM_ce.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk
      (e_c.symm.continuous.comp (continuous_fst.prodMk
        ((toTop.map (boundary.{u} (n + 1)).ι).hom.continuous.comp continuous_snd))) _)
  have htoMbd_iM : ∀ (f : F_c) (u : |(∂Δ[n + 1] : SSet.{u})|),
      toTop.map i_M (toMbd (f, u)) = e_c.symm (f, toTop.map (boundary.{u} (n + 1)).ι u) :=
    fun f u ↦ congrArg Subtype.val (hiM_ce.toHomeomorph.apply_symm_apply
      ⟨e_c.symm (f, toTop.map (boundary.{u} (n + 1)).ι u), htoM'_ran f u⟩)
  have htoMbd_qbd : ∀ (f : F_c) (u : |(∂Δ[n + 1] : SSet.{u})|),
      toTop.map q_bd (toMbd (f, u)) = u := by
    intro f u
    apply μ_ce.injective
    have h1 : toTop.map (boundary.{u} (n + 1)).ι (toTop.map q_bd (toMbd (f, u))) =
        toTop.map q_c (toTop.map i_M (toMbd (f, u))) := by
      change (toTop.map q_bd ≫ toTop.map (boundary.{u} (n + 1)).ι) _ =
        (toTop.map i_M ≫ toTop.map q_c) _
      rw [← toTop.map_comp, ← toTop.map_comp, hi_M_q]
    rw [h1, htoMbd_iM, ← he_c_snd, e_c.apply_symm_apply]
  have htoMbd_q' : ∀ (f : F_c) (u : |(∂Δ[n + 1] : SSet.{u})|),
      toTop.map q' (toTop.map g_M (toMbd (f, u))) = toTop.map g u := by
    intro f u
    have h1 : toTop.map q' (toTop.map g_M (toMbd (f, u))) =
        toTop.map g (toTop.map q_bd (toMbd (f, u))) := by
      change (toTop.map g_M ≫ toTop.map q') _ = (toTop.map q_bd ≫ toTop.map g) _
      rw [← toTop.map_comp, ← toTop.map_comp, hpbCX.w]
    rw [h1, htoMbd_qbd]
  have htoMbd_eq : ∀ m_bd : |M_bd|,
      toMbd ((e_c (toTop.map i_M m_bd)).1, toTop.map q_bd m_bd) = m_bd := by
    intro m_bd
    apply hiM_ce.injective
    rw [htoMbd_iM]
    have hq : toTop.map (boundary.{u} (n + 1)).ι (toTop.map q_bd m_bd) =
        (e_c (toTop.map i_M m_bd)).2 := by
      rw [he_c_snd]
      change (toTop.map q_bd ≫ toTop.map (boundary.{u} (n + 1)).ι) m_bd =
        (toTop.map i_M ≫ toTop.map q_c) m_bd
      rw [← toTop.map_comp, ← toTop.map_comp, hi_M_q]
    rw [hq, Prod.mk.eta, e_c.symm_apply_apply]
  -- Preimage identifications for `M'` and `M_c`.
  have hpre_M_M' : toTop.map i'_M ⁻¹' (toTop.map q ⁻¹' V) = toTop.map q' ⁻¹' V' := by
    ext m'
    change toTop.map q (toTop.map i'_M m') ∈ V ↔ toTop.map q' m' ∈ V'
    have h1 : toTop.map q (toTop.map i'_M m') = toTop.map A'.ι (toTop.map q' m') := by
      change (toTop.map i'_M ≫ toTop.map q) m' = (toTop.map q' ≫ toTop.map A'.ι) m'
      rw [← toTop.map_comp, ← toTop.map_comp, hpbX.w]
    rw [h1]
    exact Set.ext_iff.1 hpre_V_A' (toTop.map q' m')
  have hpre_M_Mc : toTop.map cell_M ⁻¹' (toTop.map q ⁻¹' V) = toTop.map q_c ⁻¹' W_Δ := by
    ext m
    change toTop.map q (toTop.map cell_M m) ∈ V ↔ toTop.map q_c m ∈ W_Δ
    have h1 : toTop.map q (toTop.map cell_M m) = toTop.map cell (toTop.map q_c m) := by
      change (toTop.map cell_M ≫ toTop.map q) m = (toTop.map q_c ≫ toTop.map cell) m
      rw [← toTop.map_comp, ← toTop.map_comp, hpbY.w]
    rw [h1]
    exact Set.ext_iff.1 hpre_V_cell (toTop.map q_c m)
  -- Forward map `fwd : |q| ⁻¹' V → V × F'`.
  let fwd_M' : (toTop.map q' ⁻¹' V') → F' := fun m' ↦ (e' m').2
  let fwd_Mc : (toTop.map q_c ⁻¹' W_Δ) → F' := fun m ↦
    (e' ⟨toTop.map g_M (toMbd ((e_c m.val).1, r ⟨toTop.map q_c m.val, m.property.1⟩)), by
      change toTop.map q' _ ∈ V'; rw [htoMbd_q']; exact m.property.2⟩).2
  have hfwd_Mc_cont : Continuous fwd_Mc :=
    continuous_snd.comp (e'.continuous.comp (Continuous.subtype_mk
      ((toTop.map g_M).hom.continuous.comp (htoMbd_cont.comp
        ((continuous_fst.comp (e_c.continuous.comp continuous_subtypeVal)).prodMk
          (hr_cont.comp (Continuous.subtype_mk
            ((toTop.map q_c).hom.continuous.comp continuous_subtypeVal) _))))) _))
  let π_M := Sum.elim (⇑(toTop.map i'_M)) (⇑(toTop.map cell_M))
  let π_MV := (toTop.map q ⁻¹' V).restrictPreimage π_M
  have hquot_MV : Topology.IsQuotientMap π_MV :=
    isQuotientMap_restrictPreimage_of_isOpen hquotM (hVopen.preimage (toTop.map q).hom.continuous)
  let eSM := sumElimPreimageHomeo hpre_M_M' hpre_M_Mc
  let fwd_sum : (π_M ⁻¹' (toTop.map q ⁻¹' V)) → F' := Sum.elim fwd_M' fwd_Mc ∘ eSM
  have hfwd_sum_cont : Continuous fwd_sum :=
    (Continuous.sumElim (continuous_snd.comp e'.continuous) hfwd_Mc_cont).comp eSM.continuous
  have hfwd_compat : ∀ x₁ x₂ : π_M ⁻¹' (toTop.map q ⁻¹' V),
      π_MV x₁ = π_MV x₂ → fwd_sum x₁ = fwd_sum x₂ := by
    have hcross : ∀ (m' : |M'|) (hm' : toTop.map i'_M m' ∈ toTop.map q ⁻¹' V)
        (m : |M_c|) (hm : toTop.map cell_M m ∈ toTop.map q ⁻¹' V),
        toTop.map i'_M m' = toTop.map cell_M m →
        fwd_M' ⟨m', hpre_M_M' ▸ hm'⟩ = fwd_Mc ⟨m, hpre_M_Mc ▸ hm⟩ := by
      intro m' hm' m hm heq
      have hm_ran : m ∈ Set.range (toTop.map i_M) := by rw [← hpre_topM]; exact ⟨m', heq⟩
      obtain ⟨m_bd, rfl⟩ := hm_ran
      have hm'eq : m' = toTop.map g_M m_bd := by
        apply (isClosedEmbedding_toTop_map_of_mono i'_M).injective
        rw [heq]
        change (toTop.map i_M ≫ toTop.map cell_M) m_bd = (toTop.map g_M ≫ toTop.map i'_M) m_bd
        rw [← toTop.map_comp, ← toTop.map_comp, hw_M]
      have hqc_eq : toTop.map q_c (toTop.map i_M m_bd) =
          toTop.map (boundary.{u} (n + 1)).ι (toTop.map q_bd m_bd) := by
        change (toTop.map i_M ≫ toTop.map q_c) m_bd =
          (toTop.map q_bd ≫ toTop.map (boundary.{u} (n + 1)).ι) m_bd
        rw [← toTop.map_comp, ← toTop.map_comp, hi_M_q]
      have hr_eq : r ⟨toTop.map q_c (toTop.map i_M m_bd),
          ((Set.ext_iff.1 hpre_M_Mc (toTop.map i_M m_bd)).1 hm).1⟩ = toTop.map q_bd m_bd := by
        have : (⟨toTop.map q_c (toTop.map i_M m_bd),
            ((Set.ext_iff.1 hpre_M_Mc (toTop.map i_M m_bd)).1 hm).1⟩ : N_Δ) =
            ⟨toTop.map (boundary.{u} (n + 1)).ι (toTop.map q_bd m_bd),
              hbd_ne (toTop.map q_bd m_bd)⟩ := Subtype.ext hqc_eq
        rw [this, hr_bd]
      dsimp [fwd_M', fwd_Mc]
      congr 2
      apply Subtype.ext
      change m' = toTop.map g_M (toMbd ((e_c (toTop.map i_M m_bd)).1,
        r ⟨toTop.map q_c (toTop.map i_M m_bd),
          ((Set.ext_iff.1 hpre_M_Mc (toTop.map i_M m_bd)).1 hm).1⟩))
      rw [hr_eq, htoMbd_eq, hm'eq]
    rintro ⟨x₁ | y₁, h₁⟩ ⟨x₂ | y₂, h₂⟩ heq
    · have hx : x₁ = x₂ :=
        (isClosedEmbedding_toTop_map_of_mono i'_M).injective (congrArg Subtype.val heq)
      subst hx; rfl
    · exact hcross x₁ h₁ y₂ h₂ (congrArg Subtype.val heq)
    · exact (hcross x₂ h₂ y₁ h₁ (congrArg Subtype.val heq).symm).symm
    · have hsub : toTop.map cell_M y₁ = toTop.map cell_M y₂ := congrArg Subtype.val heq
      by_cases hy₁ : y₁ ∈ Set.range (toTop.map i_M)
      · obtain ⟨m_bd, rfl⟩ := hy₁
        have hm' : toTop.map i'_M (toTop.map g_M m_bd) = toTop.map cell_M (toTop.map i_M m_bd) := by
          change (toTop.map g_M ≫ toTop.map i'_M) m_bd = (toTop.map i_M ≫ toTop.map cell_M) m_bd
          rw [← toTop.map_comp, ← toTop.map_comp, hw_M]
        have h1' : toTop.map i'_M (toTop.map g_M m_bd) ∈ toTop.map q ⁻¹' V := hm'.symm ▸ h₁
        exact (hcross _ h1' _ h₁ hm').symm.trans (hcross _ h1' _ h₂ (hm'.trans hsub))
      · have hy : y₁ = y₂ := inj_outside_of_isPushout_topCat hpo_topM hy₁ hsub
        subst hy; rfl
  let coord : (toTop.map q ⁻¹' V) → F' := fun z ↦ fwd_sum (hquot_MV.surjective z).choose
  have hcoord_comp : ∀ x : π_M ⁻¹' (toTop.map q ⁻¹' V), coord (π_MV x) = fwd_sum x :=
    fun x ↦ hfwd_compat _ x (hquot_MV.surjective (π_MV x)).choose_spec
  have hcoord_cont : Continuous coord := by
    rw [hquot_MV.continuous_iff]
    convert hfwd_sum_cont using 1
    exact funext hcoord_comp
  let fwd : (toTop.map q ⁻¹' V) → V × F' := fun z ↦ (⟨toTop.map q z.val, z.property⟩, coord z)
  have hfwd_cont : Continuous fwd :=
    (Continuous.subtype_mk ((toTop.map q).hom.continuous.comp continuous_subtypeVal) _).prodMk
      hcoord_cont
  -- Backward map `bwd : V × F' → |q| ⁻¹' V`.
  let π_A := Sum.elim (⇑(toTop.map A'.ι)) (⇑(toTop.map cell))
  let π_AV := V.restrictPreimage π_A
  have hquot_AVF : Topology.IsQuotientMap (Prod.map π_AV (id : F' → F')) :=
    isQuotientMap_prodMap_restrictPreimage_of_isProperMap hproperA hquotA.surjective V
  let bwd_A' : ↥V' × F' → toTop.map q ⁻¹' V := fun p ↦
    ⟨toTop.map i'_M (e'.symm p).val, (Set.ext_iff.1 hpre_M_M' _).2 (e'.symm p).property⟩
  have hbwd_A'_cont : Continuous bwd_A' :=
    Continuous.subtype_mk ((toTop.map i'_M).hom.continuous.comp
      (continuous_subtypeVal.comp e'.symm.continuous)) _
  let bwd_Δ_aux : ↥W_Δ × F' → |M_c| := fun p ↦
    let u : |(∂Δ[n + 1] : SSet.{u})| := r ⟨p.1.val, p.1.property.1⟩
    let m' : (toTop.map q' ⁻¹' V') := e'.symm (⟨toTop.map g u, p.1.property.2⟩, p.2)
    have hq'm' : toTop.map q' m'.val = toTop.map g u := by
      have := he' m'; rw [e'.apply_symm_apply] at this; exact this.symm
    e_c.symm ((e_c (toTop.map i_M (α.symm ⟨(m'.val, u), hq'm'⟩))).1, p.1.val)
  have hbwd_Δ_aux_cont : Continuous bwd_Δ_aux := by
    let u_fn : ↥W_Δ × F' → |(∂Δ[n + 1] : SSet.{u})| := fun p ↦ r ⟨p.1.val, p.1.property.1⟩
    have hu_cont : Continuous u_fn :=
      hr_cont.comp (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_fst) _)
    let m'_fn : ↥W_Δ × F' → (toTop.map q' ⁻¹' V') :=
      fun p ↦ e'.symm (⟨toTop.map g (u_fn p), p.1.property.2⟩, p.2)
    have hm'_cont : Continuous m'_fn :=
      e'.symm.continuous.comp
        ((Continuous.subtype_mk ((toTop.map g).hom.continuous.comp hu_cont) _).prodMk
          continuous_snd)
    let mbd_fn : ↥W_Δ × F' → |M_bd| := fun p ↦
      α.symm ⟨((m'_fn p).val, u_fn p), by
        have := he' (m'_fn p); rw [e'.apply_symm_apply] at this; exact this.symm⟩
    have hmbd_cont : Continuous mbd_fn :=
      α.symm.continuous.comp (Continuous.subtype_mk
        ((continuous_subtypeVal.comp hm'_cont).prodMk hu_cont) _)
    exact e_c.symm.continuous.comp
      ((continuous_fst.comp (e_c.continuous.comp
        ((toTop.map i_M).hom.continuous.comp hmbd_cont))).prodMk
        (continuous_subtypeVal.comp continuous_fst))
  have hbwd_Δ_q : ∀ p : ↥W_Δ × F', toTop.map q_c (bwd_Δ_aux p) = p.1.val := fun p ↦ by
    dsimp [bwd_Δ_aux]; rw [← he_c_snd, e_c.apply_symm_apply]
  let bwd_Δ : ↥W_Δ × F' → toTop.map q ⁻¹' V := fun p ↦
    ⟨toTop.map cell_M (bwd_Δ_aux p), (Set.ext_iff.1 hpre_M_Mc _).2 (by
      change toTop.map q_c (bwd_Δ_aux p) ∈ W_Δ; rw [hbwd_Δ_q]; exact p.1.property)⟩
  have hbwd_Δ_cont : Continuous bwd_Δ :=
    Continuous.subtype_mk ((toTop.map cell_M).hom.continuous.comp hbwd_Δ_aux_cont) _
  let eSA := sumElimPreimageHomeo hpre_V_A' hpre_V_cell
  let eDist := (eSA.prodCongr (Homeomorph.refl F')).trans Homeomorph.sumProdDistrib
  let bwd_sum : (π_A ⁻¹' V) × F' → toTop.map q ⁻¹' V := Sum.elim bwd_A' bwd_Δ ∘ eDist
  have hbwd_sum_cont : Continuous bwd_sum :=
    (Continuous.sumElim hbwd_A'_cont hbwd_Δ_cont).comp eDist.continuous
  have hbwd_compat : ∀ p₁ p₂ : (π_A ⁻¹' V) × F',
      Prod.map π_AV (id : F' → F') p₁ = Prod.map π_AV (id : F' → F') p₂ →
      bwd_sum p₁ = bwd_sum p₂ := by
    have hcross : ∀ (x' : |A'.toSSet|) (hx' : toTop.map A'.ι x' ∈ V)
        (z : |(Δ[n + 1] : SSet.{u})|) (hz : toTop.map cell z ∈ V) (y : F'),
        toTop.map A'.ι x' = toTop.map cell z →
        bwd_A' (⟨x', (Set.ext_iff.1 hpre_V_A' x').1 hx'⟩, y) =
          bwd_Δ (⟨z, (Set.ext_iff.1 hpre_V_cell z).1 hz⟩, y) := by
      intro x' hx' z hz y heq
      have hz_bd : z ∈ Set.range (toTop.map (boundary.{u} (n + 1)).ι) := by
        rw [← hpre_topA]; exact ⟨x', heq⟩
      obtain ⟨u, rfl⟩ := hz_bd
      have hgu : toTop.map g u = x' :=
        (isClosedEmbedding_toTop_map_of_mono A'.ι).injective ((hgw u).trans heq.symm)
      have hzW : toTop.map (boundary.{u} (n + 1)).ι u ∈ W_Δ := (Set.ext_iff.1 hpre_V_cell _).1 hz
      have hr_eq : r ⟨toTop.map (boundary.{u} (n + 1)).ι u, hzW.1⟩ = u := hr_bd u
      apply Subtype.ext
      dsimp [bwd_A', bwd_Δ, bwd_Δ_aux]
      let m' : (toTop.map q' ⁻¹' V') := e'.symm (⟨x', (Set.ext_iff.1 hpre_V_A' x').1 hx'⟩, y)
      have hq'm' : toTop.map q' m'.val = toTop.map g u := by
        rw [hgu]; have := he' m'; rw [e'.apply_symm_apply] at this; exact this.symm
      let m_bd : |M_bd| := α.symm ⟨(m'.val, u), hq'm'⟩
      have hm_bd_eq : toTop.map i_M m_bd =
          e_c.symm ((e_c (toTop.map i_M m_bd)).1, toTop.map (boundary.{u} (n + 1)).ι u) := by
        have h2 : (e_c (toTop.map i_M m_bd)).2 = toTop.map (boundary.{u} (n + 1)).ι u := by
          rw [he_c_snd]
          have h1 : toTop.map q_c (toTop.map i_M m_bd) =
              toTop.map (boundary.{u} (n + 1)).ι (toTop.map q_bd m_bd) := by
            change (toTop.map i_M ≫ toTop.map q_c) m_bd =
              (toTop.map q_bd ≫ toTop.map (boundary.{u} (n + 1)).ι) m_bd
            rw [← toTop.map_comp, ← toTop.map_comp, hi_M_q]
          rw [h1, ← hα_snd m_bd, α.apply_symm_apply]
        rw [← h2, Prod.mk.eta, e_c.symm_apply_apply]
      have hgm_bd : toTop.map g_M m_bd = m'.val := by rw [← hα_fst m_bd, α.apply_symm_apply]
      have hstep : toTop.map cell_M (e_c.symm ((e_c (toTop.map i_M m_bd)).1,
          toTop.map (boundary.{u} (n + 1)).ι u)) = toTop.map i'_M m'.val := by
        rw [← hm_bd_eq, ← hgm_bd]
        change (toTop.map i_M ≫ toTop.map cell_M) m_bd = (toTop.map g_M ≫ toTop.map i'_M) m_bd
        rw [← toTop.map_comp, ← toTop.map_comp, hw_M]
      have hp_eq : (⟨((e'.symm (⟨toTop.map g (r ⟨toTop.map (boundary.{u} (n + 1)).ι u, hzW.1⟩),
            hzW.2⟩, y)).val, r ⟨toTop.map (boundary.{u} (n + 1)).ι u, hzW.1⟩), by
            have := he' (e'.symm (⟨toTop.map g (r ⟨toTop.map (boundary.{u} (n + 1)).ι u, hzW.1⟩),
              hzW.2⟩, y))
            rw [e'.apply_symm_apply] at this; exact this.symm⟩ :
            {p : toTop.obj M' × toTop.obj (∂Δ[n + 1] : SSet.{u}) //
              toTop.map q' p.1 = toTop.map g p.2}) = ⟨(m'.val, u), hq'm'⟩ := by
        apply Subtype.ext
        simp only [hr_eq]
        exact Prod.ext (congrArg (fun v ↦ (e'.symm (v, y)).val) (Subtype.ext hgu)) rfl
      rw [← hstep]
      exact congrArg (fun p ↦ toTop.map cell_M (e_c.symm ((e_c (toTop.map i_M (α.symm p))).1,
        toTop.map (boundary.{u} (n + 1)).ι u))) hp_eq.symm
    rintro ⟨⟨x₁ | z₁, h₁⟩, y₁⟩ ⟨⟨x₂ | z₂, h₂⟩, y₂⟩ heq <;>
      (have hy : y₁ = y₂ := congrArg Prod.snd heq; subst hy)
    · have hx : x₁ = x₂ :=
        (isClosedEmbedding_toTop_map_of_mono A'.ι).injective (congrArg (fun p ↦ p.1.val) heq)
      subst hx; rfl
    · exact hcross x₁ h₁ z₂ h₂ y₁ (congrArg (fun p ↦ p.1.val) heq)
    · exact (hcross x₂ h₂ z₁ h₁ y₁ (congrArg (fun p ↦ p.1.val) heq).symm).symm
    · have h12 : toTop.map cell z₁ = toTop.map cell z₂ := congrArg (fun p ↦ p.1.val) heq
      by_cases hz₁ : z₁ ∈ Set.range (toTop.map (boundary.{u} (n + 1)).ι)
      · obtain ⟨u, rfl⟩ := hz₁
        have hmem' : toTop.map A'.ι (toTop.map g u) ∈ V := (hgw u).symm ▸ h₁
        exact (hcross _ hmem' _ h₁ y₁ (hgw u)).symm.trans
          (hcross _ hmem' _ h₂ y₁ ((hgw u).trans h12))
      · have hz : z₁ = z₂ := inj_outside_of_isPushout_topCat hpo_topA hz₁ h12
        subst hz; rfl
  let bwd : V × F' → toTop.map q ⁻¹' V := fun p ↦ bwd_sum (hquot_AVF.surjective p).choose
  have hbwd_comp : ∀ p : (π_A ⁻¹' V) × F',
      bwd (Prod.map π_AV (id : F' → F') p) = bwd_sum p :=
    fun p ↦ hbwd_compat _ p (hquot_AVF.surjective _).choose_spec
  have hbwd_cont : Continuous bwd := by
    rw [hquot_AVF.continuous_iff]
    convert hbwd_sum_cont using 1
    exact funext hbwd_comp
  have hleft : Function.LeftInverse bwd fwd := by
    intro z
    obtain ⟨x, hx⟩ := hquot_MV.surjective z
    rw [← hx]
    rcases x with ⟨m' | m, hm⟩
    · have hq : toTop.map q (toTop.map i'_M m') = toTop.map A'.ι (toTop.map q' m') := by
        change (toTop.map i'_M ≫ toTop.map q) m' = (toTop.map q' ≫ toTop.map A'.ι) m'
        rw [← toTop.map_comp, ← toTop.map_comp, hpbX.w]
      have hm'V' : toTop.map q' m' ∈ V' := (Set.ext_iff.1 hpre_M_M' m').1 hm
      have hqV : Sum.inl (toTop.map q' m') ∈ π_A ⁻¹' V := by
        change toTop.map A'.ι (toTop.map q' m') ∈ V
        rw [← hq]; exact hm
      have h1 : fwd (π_MV ⟨Sum.inl m', hm⟩) =
          Prod.map π_AV id (⟨Sum.inl (toTop.map q' m'), hqV⟩, fwd_M' ⟨m', hm'V'⟩) :=
        Prod.ext (Subtype.ext hq) (hcoord_comp ⟨Sum.inl m', hm⟩)
      rw [h1, hbwd_comp]
      apply Subtype.ext
      change toTop.map i'_M (e'.symm (⟨toTop.map q' m', _⟩, (e' ⟨m', hm'V'⟩).2)).val =
        toTop.map i'_M m'
      have hfst : (⟨toTop.map q' m', (Set.ext_iff.1 hpre_V_A' (toTop.map q' m')).1 hqV⟩ : V') =
          (e' ⟨m', hm'V'⟩).1 := Subtype.ext (he' ⟨m', hm'V'⟩).symm
      rw [hfst, Prod.mk.eta, e'.symm_apply_apply]
    · have hq : toTop.map q (toTop.map cell_M m) = toTop.map cell (toTop.map q_c m) := by
        change (toTop.map cell_M ≫ toTop.map q) m = (toTop.map q_c ≫ toTop.map cell) m
        rw [← toTop.map_comp, ← toTop.map_comp, hpbY.w]
      have hmW : toTop.map q_c m ∈ W_Δ := (Set.ext_iff.1 hpre_M_Mc m).1 hm
      have hqV : Sum.inr (toTop.map q_c m) ∈ π_A ⁻¹' V := by
        change toTop.map cell (toTop.map q_c m) ∈ V
        rw [← hq]; exact hm
      have h1 : fwd (π_MV ⟨Sum.inr m, hm⟩) =
          Prod.map π_AV id (⟨Sum.inr (toTop.map q_c m), hqV⟩, fwd_Mc ⟨m, hmW⟩) :=
        Prod.ext (Subtype.ext hq) (hcoord_comp ⟨Sum.inr m, hm⟩)
      rw [h1, hbwd_comp]
      apply Subtype.ext
      dsimp [bwd_sum, eDist, eSA, bwd_Δ, bwd_Δ_aux, fwd_Mc]
      let u : |(∂Δ[n + 1] : SSet.{u})| := r ⟨toTop.map q_c m, hmW.1⟩
      let m_bd₀ : |M_bd| := toMbd ((e_c m).1, u)
      have hm_bd₀_mem : toTop.map g_M m_bd₀ ∈ toTop.map q' ⁻¹' V' := by
        change toTop.map q' _ ∈ V'; rw [htoMbd_q']; exact hmW.2
      have hm'_eq : e'.symm (⟨toTop.map g u, hmW.2⟩,
          (e' ⟨toTop.map g_M m_bd₀, hm_bd₀_mem⟩).2) = ⟨toTop.map g_M m_bd₀, hm_bd₀_mem⟩ := by
        have hfst : (⟨toTop.map g u, hmW.2⟩ : V') =
            (e' ⟨toTop.map g_M m_bd₀, hm_bd₀_mem⟩).1 :=
          Subtype.ext ((htoMbd_q' (e_c m).1 u).symm.trans
            (he' ⟨toTop.map g_M m_bd₀, hm_bd₀_mem⟩).symm)
        rw [hfst, Prod.mk.eta, e'.symm_apply_apply]
      have hα_eq : α.symm ⟨((e'.symm (⟨toTop.map g u, hmW.2⟩,
          (e' ⟨toTop.map g_M m_bd₀, hm_bd₀_mem⟩).2)).val, u), by
            have := he' (e'.symm (⟨toTop.map g u, hmW.2⟩,
              (e' ⟨toTop.map g_M m_bd₀, hm_bd₀_mem⟩).2))
            rw [e'.apply_symm_apply] at this; exact this.symm⟩ = m_bd₀ := by
        apply α.injective
        rw [α.apply_symm_apply]
        exact Subtype.ext (Prod.ext (by rw [hα_fst]; exact congrArg Subtype.val hm'_eq)
          (by rw [hα_snd, htoMbd_qbd]))
      have heq_f : (e_c (toTop.map i_M m_bd₀)).1 = (e_c m).1 := by
        rw [htoMbd_iM, e_c.apply_symm_apply]
      have hstep : toTop.map cell_M (e_c.symm ((e_c (toTop.map i_M (α.symm
          ⟨((e'.symm (⟨toTop.map g u, hmW.2⟩,
            (e' ⟨toTop.map g_M m_bd₀, hm_bd₀_mem⟩).2)).val, u), by
              have := he' (e'.symm (⟨toTop.map g u, hmW.2⟩,
                (e' ⟨toTop.map g_M m_bd₀, hm_bd₀_mem⟩).2))
              rw [e'.apply_symm_apply] at this; exact this.symm⟩))).1, toTop.map q_c m)) =
          toTop.map cell_M m := by
        rw [hα_eq, heq_f, ← he_c_snd, Prod.mk.eta, e_c.symm_apply_apply]
      exact hstep
  have hright : Function.RightInverse bwd fwd := by
    intro q_vf
    obtain ⟨p, hp⟩ := hquot_AVF.surjective q_vf
    rw [← hp, hbwd_comp]
    rcases p with ⟨⟨x' | z, h⟩, y⟩
    · have hxV' : x' ∈ V' := (Set.ext_iff.1 hpre_V_A' x').1 h
      have hsub : bwd_sum (⟨Sum.inl x', h⟩, y) =
          π_MV ⟨Sum.inl (e'.symm (⟨x', hxV'⟩, y)).val,
            (Set.ext_iff.1 hpre_M_M' _).2 (e'.symm (⟨x', hxV'⟩, y)).property⟩ := rfl
      rw [hsub]
      apply Prod.ext
      · apply Subtype.ext
        change toTop.map q (toTop.map i'_M (e'.symm (⟨x', hxV'⟩, y)).val) = toTop.map A'.ι x'
        have h1 : toTop.map q (toTop.map i'_M (e'.symm (⟨x', hxV'⟩, y)).val) =
            toTop.map A'.ι (toTop.map q' (e'.symm (⟨x', hxV'⟩, y)).val) := by
          change (toTop.map i'_M ≫ toTop.map q) _ = (toTop.map q' ≫ toTop.map A'.ι) _
          rw [← toTop.map_comp, ← toTop.map_comp, hpbX.w]
        rw [h1]
        have h2 := he' (e'.symm (⟨x', hxV'⟩, y))
        rw [e'.apply_symm_apply] at h2
        rw [← h2]
      · change coord (π_MV _) = y
        rw [hcoord_comp]
        change (e' (e'.symm (⟨x', hxV'⟩, y))).2 = y
        rw [e'.apply_symm_apply]
    · have hzW : z ∈ W_Δ := (Set.ext_iff.1 hpre_V_cell z).1 h
      have hsub : bwd_sum (⟨Sum.inr z, h⟩, y) =
          π_MV ⟨Sum.inr (bwd_Δ_aux (⟨z, hzW⟩, y)),
            (bwd_Δ (⟨z, hzW⟩, y)).property⟩ := rfl
      rw [hsub]
      apply Prod.ext
      · apply Subtype.ext
        change toTop.map q (toTop.map cell_M (bwd_Δ_aux (⟨z, hzW⟩, y))) =
          toTop.map cell z
        have h1 : toTop.map q (toTop.map cell_M (bwd_Δ_aux (⟨z, hzW⟩, y))) =
            toTop.map cell (toTop.map q_c (bwd_Δ_aux (⟨z, hzW⟩, y))) := by
          change (toTop.map cell_M ≫ toTop.map q) _ = (toTop.map q_c ≫ toTop.map cell) _
          rw [← toTop.map_comp, ← toTop.map_comp, hpbY.w]
        rw [h1, hbwd_Δ_q]
      · change coord (π_MV _) = y
        rw [hcoord_comp]
        dsimp [fwd_sum, eSM, fwd_Mc]
        let u : |(∂Δ[n + 1] : SSet.{u})| := r ⟨z, hzW.1⟩
        let m' : (toTop.map q' ⁻¹' V') := e'.symm (⟨toTop.map g u, hzW.2⟩, y)
        have hq'm' : toTop.map q' m'.val = toTop.map g u := by
          have := he' m'; rw [e'.apply_symm_apply] at this; exact this.symm
        let m_bd : |M_bd| := α.symm ⟨(m'.val, u), hq'm'⟩
        have hbdW : toTop.map q_c (bwd_Δ_aux (⟨z, hzW⟩, y)) ∈ W_Δ := by
          rw [hbwd_Δ_q]; exact hzW
        have h1 : (e_c (bwd_Δ_aux (⟨z, hzW⟩, y))).1 =
            (e_c (toTop.map i_M m_bd)).1 := by
          dsimp [bwd_Δ_aux]; rw [e_c.apply_symm_apply]
        have h2 : r ⟨toTop.map q_c (bwd_Δ_aux (⟨z, hzW⟩, y)), hbdW.1⟩ = u := by
          congr 1; exact Subtype.ext (hbwd_Δ_q _)
        have h3 : toMbd ((e_c (bwd_Δ_aux (⟨z, hzW⟩, y))).1,
            r ⟨toTop.map q_c (bwd_Δ_aux (⟨z, hzW⟩, y)), hbdW.1⟩) = m_bd := by
          rw [h1, h2]
          have hu : u = toTop.map q_bd m_bd := by rw [← hα_snd m_bd, α.apply_symm_apply]
          rw [hu, htoMbd_eq]
        have h4 : toTop.map g_M m_bd = m'.val := by rw [← hα_fst m_bd, α.apply_symm_apply]
        have h5 : (⟨toTop.map g_M (toMbd ((e_c (bwd_Δ_aux (⟨z, hzW⟩, y))).1,
            r ⟨toTop.map q_c (bwd_Δ_aux (⟨z, hzW⟩, y)), hbdW.1⟩)), by
              change toTop.map q' _ ∈ V'; rw [htoMbd_q']; exact hbdW.2⟩ :
            toTop.map q' ⁻¹' V') = m' := by
          apply Subtype.ext
          change toTop.map g_M _ = m'.val
          rw [h3, h4]
        change (e' ⟨toTop.map g_M (toMbd ((e_c (bwd_Δ_aux (⟨z, hzW⟩, y))).1,
            r ⟨toTop.map q_c (bwd_Δ_aux (⟨z, hzW⟩, y)), hbdW.1⟩)), _⟩).2 = y
        rw [h5]
        dsimp [m']
        rw [e'.apply_symm_apply]
  exact ⟨V, hVopen, Or.inl ⟨b', hbV', rfl⟩, F', htopF',
    { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright,
      continuous_toFun := hfwd_cont, continuous_invFun := hbwd_cont },
    fun _ ↦ rfl⟩

private lemma isLocallyTrivialMap_extend_cell {d : ℕ} {A M : SSet.{u}} {A' : A.Subcomplex}
    [A'.toSSet.Finite]
    {g : (∂Δ[d] : SSet.{u}) ⟶ A'} {cell : (Δ[d] : SSet.{u}) ⟶ A}
    (hpo : IsPushout g (boundary.{u} d).ι A'.ι cell)
    (hpre : A'.preimage cell = boundary.{u} d)
    (q : M ⟶ A) (hq : IsMinimalFibration q)
    (ih : IsLocallyTrivialMap (toTop.map (A'.fromPreimage q))) :
    IsLocallyTrivialMap (toTop.map q) := by
  let M' : SSet.{u} := (A'.preimage q : SSet.{u})
  let i'_M : M' ⟶ M := (A'.preimage q).ι
  let q' : M' ⟶ A' := A'.fromPreimage q
  have hpbX : IsPullback i'_M q' q A'.ι := isPullback_fromPreimage q A'
  let M_c : SSet.{u} := pullback q cell
  let cell_M : M_c ⟶ M := pullback.fst q cell
  let q_c : M_c ⟶ Δ[d] := pullback.snd q cell
  have hpbY : IsPullback cell_M q_c q cell := IsPullback.of_hasPullback q cell
  let M_bd : SSet.{u} := pullback q' g
  let g_M : M_bd ⟶ M' := pullback.fst q' g
  let q_bd : M_bd ⟶ ∂Δ[d] := pullback.snd q' g
  have hpbCX : IsPullback g_M q_bd q' g := IsPullback.of_hasPullback q' g
  let i_M : M_bd ⟶ M_c :=
    pullback.lift (g_M ≫ i'_M) (q_bd ≫ (boundary.{u} d).ι) (by
      rw [Category.assoc, hpbX.w, Category.assoc, ← hpo.w, ← Category.assoc, hpbCX.w,
        Category.assoc])
  have hw_M : g_M ≫ i'_M = i_M ≫ cell_M := (pullback.lift_fst _ _ _).symm
  have hi_M_q : i_M ≫ q_c = q_bd ≫ (boundary.{u} d).ι := pullback.lift_snd _ _ _
  have hpbC : IsPullback i_M q_bd q_c (boundary.{u} d).ι := by
    have hpaste : IsPullback (g_M ≫ i'_M) q_bd q ((boundary.{u} d).ι ≫ cell) := by
      rw [← hpo.w]; exact hpbCX.paste_horiz hpbX
    rw [hw_M] at hpaste
    exact IsPullback.of_right hpaste hi_M_q hpbY
  have hmono_iM : Mono i_M :=
    (monomorphisms SSet.{u}).of_isPullback hpbC.flip (monomorphisms.infer_property _)
  have hpo_M : IsPushout g_M i_M i'_M cell_M :=
    isPushout_pullback_sSet hpo q hpbC hpbX hpbY hpbCX hw_M
  have hpo_topA := hpo.map toTop
  have hpo_topM := hpo_M.map toTop
  obtain ⟨ψ_iso, hψ_snd, _⟩ := exists_trivialization_toTop_pullback_stdSimplex q hq cell
  let F_c : TopCat.{u} := toTop.obj (fiber q (cell.app (op ⦋0⦌) (stdSimplexVertexZero d)))
  let e_c : |M_c| ≃ₜ F_c × |(Δ[d] : SSet.{u})| := (TopCat.homeoOfIso ψ_iso).symm
  have he_c_snd : ∀ m : |M_c|, (e_c m).2 = toTop.map q_c m := fun m ↦ by
    have h := ConcreteCategory.congr_hom hψ_snd (e_c m)
    change toTop.map q_c (e_c.symm (e_c m)) = (e_c m).2 at h
    simpa using h.symm
  have hpre_topA : (toTop.map cell) ⁻¹' Set.range (toTop.map A'.ι) =
      Set.range (toTop.map (boundary.{u} d).ι) := by
    rw [← range_toTop_map_preimage_ι cell A', hpre]
  have hrange_iM : Set.range (toTop.map i'_M) = (toTop.map q) ⁻¹' Set.range (toTop.map A'.ι) :=
    range_toTop_map_preimage_ι q A'
  have hpre_topM : (toTop.map cell_M) ⁻¹' Set.range (toTop.map i'_M) =
      Set.range (toTop.map i_M) := by
    ext m
    constructor
    · intro hm
      have hqm : toTop.map q_c m ∈ Set.range (toTop.map (boundary.{u} d).ι) := by
        rw [← hpre_topA]
        change toTop.map cell (toTop.map q_c m) ∈ Set.range (toTop.map A'.ι)
        have h1 : toTop.map cell (toTop.map q_c m) = toTop.map q (toTop.map cell_M m) := by
          change (toTop.map q_c ≫ toTop.map cell) m = (toTop.map cell_M ≫ toTop.map q) m
          rw [← toTop.map_comp, ← toTop.map_comp, hpbY.w]
        rw [h1]
        exact (Set.ext_iff.1 hrange_iM (toTop.map cell_M m)).1 hm
      obtain ⟨u, hu⟩ := hqm
      have hpb_topC : IsPullback (toTop.map i_M) (toTop.map q_bd)
          (toTop.map q_c) (toTop.map (boundary.{u} d).ι) := by
        have h := isPullback_toTop_of_finite q_c (boundary.{u} d).ι
        exact h.of_iso (toTop.mapIso hpbC.isoPullback.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [← toTop.map_comp]) (by simp [← toTop.map_comp]) (by simp) (by simp)
      have hpbC_ty := (Types.isPullback_iff _ _ _ _).1 (hpb_topC.map (forget TopCat))
      obtain ⟨m_bd, hm_bd1, _⟩ := hpbC_ty.2.2 m u hu.symm
      exact ⟨m_bd, hm_bd1⟩
    · rintro ⟨m_bd, rfl⟩
      refine ⟨toTop.map g_M m_bd, ?_⟩
      change (toTop.map g_M ≫ toTop.map i'_M) m_bd = (toTop.map i_M ≫ toTop.map cell_M) m_bd
      rw [← toTop.map_comp, ← toTop.map_comp, hw_M]
  intro b
  by_cases hb : b ∈ Set.range (toTop.map A'.ι)
  · obtain ⟨b', rfl⟩ := hb
    obtain ⟨V', hV', hbV', F', htopF', e', he'⟩ := ih b'
    cases d with
    | zero =>
      exact isLocallyTrivialMap_extend_cell_zero hpo_topA hpbX hpre_topA hrange_iM
        hV' hbV' e' he'
    | succ n =>
      exact isLocallyTrivialMap_extend_cell_collar hpo hpo_topM hpbX hpbY hpbCX hpbC
        hw_M hi_M_q hpre_topA hpre_topM e_c he_c_snd hV' hbV' e' he'
  · exact isLocallyTrivialMap_extend_cell_interior hpo_topA hpo_topM hpbY hpre_topA
      hpre_topM hrange_iM e_c he_c_snd hb

/-! ### 2. Local Triviality over Finite Bases and Serre Fibration Theorem -/

private lemma isLocallyTrivialMap_toTop_of_isMinimalFibration_finite {M A : SSet.{u}} [A.Finite]
    (q : M ⟶ A) (hq : IsMinimalFibration q) :
    IsLocallyTrivialMap (toTop.map q) := by
  classical
  let hA₀ : Fintype A.N := Fintype.ofFinite A.N
  suffices h : ∀ (k : ℕ) (A : SSet.{u}) [A.Finite] (hA : Fintype A.N),
      @Fintype.card A.N hA = k →
      ∀ {M : SSet.{u}} (q : M ⟶ A), IsMinimalFibration q → IsLocallyTrivialMap (toTop.map q) from
    h (@Fintype.card A.N hA₀) A hA₀ rfl q hq
  intro k
  induction k using Nat.strongRecOn with | ind k ih =>
  intro A _ hA hk M q hq
  by_cases hne : Nonempty A.N
  · obtain ⟨d, A', g, cell, hpo, hpre, hlt⟩ := exists_peel_simplex_of_finite A hne
    let hA' : Fintype A'.toSSet.N := Fintype.ofFinite A'.toSSet.N
    have hlt' : @Fintype.card A'.toSSet.N hA' < k := hk ▸ hlt hA hA'
    have hpb : IsPullback (A'.preimage q).ι (A'.fromPreimage q) q A'.ι :=
      isPullback_fromPreimage q A'
    have hq' : IsMinimalFibration (A'.fromPreimage q) := hq.of_isPullback hpb
    exact isLocallyTrivialMap_extend_cell hpo hpre q hq
      (ih _ hlt' A' hA' rfl (A'.fromPreimage q) hq')
  · intro b
    exfalso
    obtain ⟨n, x, _, _⟩ := exists_toTopObjMk_eq b
    obtain ⟨m, _, _, y, _⟩ := A.exists_nonDegenerate x
    exact hne ⟨N.mk y.val y.property⟩

private lemma fiber_homeo_of_trivialization {E B F : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    {p : E → B} {V : Set B} (φ : (p ⁻¹' V) ≃ₜ V × F)
    (hφ : ∀ z : p ⁻¹' V, (φ z).1.val = p z.val) {b : B} (hb : b ∈ V) :
    Nonempty ((p ⁻¹' {b}) ≃ₜ F) := by
  have hmem : ∀ x : p ⁻¹' {b}, p x.val ∈ V := fun x ↦
    (Set.mem_singleton_iff.1 x.property).symm ▸ hb
  refine ⟨{ toFun := fun x ↦ (φ ⟨x.val, hmem x⟩).2
            invFun := fun f ↦ ⟨(φ.symm (⟨b, hb⟩, f)).val, by
              change p (φ.symm (⟨b, hb⟩, f)).val = b
              have := hφ (φ.symm (⟨b, hb⟩, f))
              rw [φ.apply_symm_apply] at this
              exact this.symm⟩
            left_inv := fun x ↦ by
              apply Subtype.ext
              change (φ.symm (⟨b, hb⟩, (φ ⟨x.val, hmem x⟩).2)).val = x.val
              have h1 : (⟨b, hb⟩ : V) = (φ ⟨x.val, hmem x⟩).1 :=
                Subtype.ext ((Set.mem_singleton_iff.1 x.property).symm.trans
                    (hφ ⟨x.val, hmem x⟩).symm)
              rw [h1, Prod.mk.eta, φ.symm_apply_apply]
            right_inv := fun f ↦ by simp
            continuous_toFun := continuous_snd.comp (φ.continuous.comp
              (Continuous.subtype_mk continuous_subtypeVal _))
            continuous_invFun := Continuous.subtype_mk
              (continuous_subtypeVal.comp (φ.symm.continuous.comp
                (continuous_const.prodMk continuous_id))) fun f ↦ by
                change p (φ.symm (⟨b, hb⟩, f)).val = b
                have := hφ (φ.symm (⟨b, hb⟩, f))
                rw [φ.apply_symm_apply] at this
                exact this.symm }⟩

private lemma mem_serreFibrations_of_isLocallyTrivialMap {E B : TopCat.{u}} (p : E ⟶ B)
    (hloc : IsLocallyTrivialMap p) : TauCeti.TopCat.serreFibrations p := by
  classical
  rw [TauCeti.TopCat.mem_serreFibrations_iff_cube]
  intro n f H hH
  let b₀ : B := H (0, 0)
  let e₀ : p ⁻¹' {b₀} := ⟨f 0, (hH 0).symm⟩
  let F₀ : Type u := p ⁻¹' {b₀}
  let S : Set B := Set.ofPred fun b : B ↦ Nonempty (F₀ ≃ₜ (p ⁻¹' {b}))
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro b hb
    obtain ⟨V, hV, hbV, F, _, φ, hφ⟩ := hloc b
    obtain ⟨eFb⟩ := fiber_homeo_of_trivialization φ hφ hbV
    obtain ⟨e₀b⟩ := hb
    refine ⟨V, fun x hx ↦ ?_, hV, hbV⟩
    obtain ⟨eFx⟩ := fiber_homeo_of_trivialization φ hφ hx
    exact ⟨e₀b.trans (eFb.trans eFx.symm)⟩
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro b hb
    obtain ⟨V, hV, hbV, F, _, φ, hφ⟩ := hloc b
    obtain ⟨eFb⟩ := fiber_homeo_of_trivialization φ hφ hbV
    refine ⟨V, fun x hx hxS ↦ hb ?_, hV, hbV⟩
    obtain ⟨eFx⟩ := fiber_homeo_of_trivialization φ hφ hx
    obtain ⟨e₀x⟩ := hxS
    exact ⟨e₀x.trans (eFx.trans eFb.symm)⟩
  have hH_sub : Set.range H ⊆ S := by
    have hconn : IsPreconnected (Set.range H) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image H H.continuous.continuousOn
    by_contra hnot
    obtain ⟨y, hyR, hyS⟩ := Set.not_subset.1 hnot
    obtain ⟨z, _, hz1, hz2⟩ := hconn S Sᶜ hS_open hS_closed.isOpen_compl
      (fun x _ ↦ Classical.em (x ∈ S))
      ⟨b₀, ⟨(0, 0), rfl⟩, ⟨Homeomorph.refl _⟩⟩ ⟨y, hyR, hyS⟩
    exact hz2 hz1
  let p_S : (p ⁻¹' S : Type u) → (S : Type u) := S.restrictPreimage p
  have htriv_S : ∀ s : S, ∃ e : Bundle.Trivialization F₀ p_S, s ∈ e.baseSet := by
    intro s
    obtain ⟨V, hV, hsV, F, _, φ, hφ⟩ := hloc s.val
    obtain ⟨eFs⟩ := fiber_homeo_of_trivialization φ hφ hsV
    obtain ⟨e₀s⟩ := s.property
    let eF : F ≃ₜ F₀ := eFs.symm.trans e₀s.symm
    let U : Set S := (Subtype.val : S → B) ⁻¹' V
    have hU : IsOpen U := hV.preimage continuous_subtypeVal
    let s₀ : S := ⟨b₀, ⟨Homeomorph.refl _⟩⟩
    let z₀ : (p ⁻¹' S : Type u) := ⟨f 0, by
      change p (f 0) ∈ S; rw [← hH 0]; exact ⟨Homeomorph.refl _⟩⟩
    let φ_U : (p_S ⁻¹' U : Type u) ≃ₜ U × F₀ :=
      { toFun := fun z ↦
          let w := φ ⟨z.val.val, z.property⟩
          (⟨⟨w.1.val, by
              have h1 : w.1.val = p z.val.val := hφ ⟨z.val.val, z.property⟩
              rw [h1]; exact z.val.property⟩, w.1.property⟩, eF w.2)
        invFun := fun q ↦
          let x := φ.symm (⟨q.1.val.val, q.1.property⟩, eF.symm q.2)
          ⟨⟨x.val, by
            have h1 : p x.val = q.1.val.val := by
              have := hφ x; rw [φ.apply_symm_apply] at this; exact this.symm
            change p x.val ∈ S
            rw [h1]; exact q.1.val.property⟩, x.property⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (by simp))
        right_inv := fun q ↦ by
          refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
          · dsimp only
            rw [φ.apply_symm_apply]
          · dsimp only
            rw [φ.apply_symm_apply, eF.apply_symm_apply]
        continuous_toFun :=
          (Continuous.subtype_mk (Continuous.subtype_mk
            (continuous_subtypeVal.comp (continuous_fst.comp (φ.continuous.comp
              (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _)))) _)
            _).prodMk (eF.continuous.comp (continuous_snd.comp (φ.continuous.comp
              (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _))))
        continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
          (continuous_subtypeVal.comp (φ.symm.continuous.comp
            ((Continuous.subtype_mk (continuous_subtypeVal.comp
              (continuous_subtypeVal.comp continuous_fst)) _).prodMk
              (eF.symm.continuous.comp continuous_snd)))) _) _ }
    have hpS_cont : Continuous p_S := p.hom.continuous.restrictPreimage
    let toFun : (p ⁻¹' S : Type u) → S × F₀ := fun z ↦
      if hz : p_S z ∈ U then ((φ_U ⟨z, hz⟩).1.val, (φ_U ⟨z, hz⟩).2) else (s₀, e₀)
    let invFun : S × F₀ → (p ⁻¹' S : Type u) := fun q ↦
      if hq : q.1 ∈ U then (φ_U.symm (⟨q.1, hq⟩, q.2)).val else z₀
    have htoFun : ∀ (z : p ⁻¹' S) (hz : z ∈ p_S ⁻¹' U),
        toFun z = ((φ_U ⟨z, hz⟩).1.val, (φ_U ⟨z, hz⟩).2) := fun z hz ↦ by
      have hz' : p_S z ∈ U := hz
      simp only [toFun, dite_eq_left, hz']
    have hinvFun : ∀ (q : S × F₀) (hq : q.1 ∈ U),
        invFun q = (φ_U.symm (⟨q.1, hq⟩, q.2)).val := fun q hq ↦ by
      simp only [invFun, dite_eq_left, hq]
    refine ⟨{ toFun := toFun
              invFun := invFun
              source := p_S ⁻¹' U
              target := U ×ˢ Set.univ
              map_source' := fun z hz ↦ by
                rw [htoFun z hz]
                exact ⟨(φ_U ⟨z, hz⟩).1.property, trivial⟩
              map_target' := fun q hq ↦ by
                rw [hinvFun q hq.1]
                exact (φ_U.symm (⟨q.1, hq.1⟩, q.2)).property
              left_inv' := fun z hz ↦ by
                rw [htoFun z hz, hinvFun _ (φ_U ⟨z, hz⟩).1.property]
                exact congrArg Subtype.val (φ_U.symm_apply_apply ⟨z, hz⟩)
              right_inv' := fun q hq ↦ by
                have hmem : (φ_U.symm (⟨q.1, hq.1⟩, q.2)).val ∈ p_S ⁻¹' U :=
                  (φ_U.symm (⟨q.1, hq.1⟩, q.2)).property
                rw [hinvFun q hq.1, htoFun _ hmem]
                have h := φ_U.apply_symm_apply (⟨q.1, hq.1⟩, q.2)
                rw [Subtype.coe_eta]
                have h1 : (φ_U (φ_U.symm (⟨q.1, hq.1⟩, q.2))).1.val = q.1 :=
                  congrArg (fun x : U × F₀ ↦ x.1.val) h
                have h2 : (φ_U (φ_U.symm (⟨q.1, hq.1⟩, q.2))).2 = q.2 :=
                  congrArg Prod.snd h
                exact Prod.ext h1 h2
              open_source := hU.preimage hpS_cont
              open_target := hU.prod isOpen_univ
              continuousOn_toFun := by
                rw [continuousOn_iff_continuous_domRestrict]
                have heq : (p_S ⁻¹' U).domRestrict toFun =
                    fun z : p_S ⁻¹' U ↦ ((φ_U z).1.val, (φ_U z).2) := by
                  funext z
                  exact htoFun z.val z.property
                rw [heq]
                exact (continuous_subtypeVal.comp (continuous_fst.comp φ_U.continuous)).prodMk
                  (continuous_snd.comp φ_U.continuous)
              continuousOn_invFun := by
                rw [continuousOn_iff_continuous_domRestrict]
                let e_tgt : (U ×ˢ (Set.univ : Set F₀)) ≃ₜ U × F₀ :=
                  { toFun := fun q ↦ (⟨q.val.1, q.property.1⟩, q.val.2)
                    invFun := fun p ↦ ⟨(p.1.val, p.2), ⟨p.1.property, trivial⟩⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl
                    continuous_toFun :=
                      (Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal) _).prodMk
                        (continuous_snd.comp continuous_subtypeVal)
                    continuous_invFun := Continuous.subtype_mk
                      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd) _ }
                have heq : (U ×ˢ (Set.univ : Set F₀)).domRestrict invFun =
                    fun q ↦ (φ_U.symm (e_tgt q)).val := by
                  funext q
                  exact hinvFun q.val q.property.1
                rw [heq]
                exact continuous_subtypeVal.comp (φ_U.symm.continuous.comp e_tgt.continuous)
              baseSet := U
              open_baseSet := hU
              source_eq := rfl
              target_eq := rfl
              proj_toFun := fun z hz ↦ by
                change (toFun z).1 = p_S z
                rw [htoFun z hz]
                apply Subtype.ext
                exact hφ ⟨z.val, hz⟩ }, hsV⟩
  have hHLP := TauCeti.hasHomotopyLiftingProperty_cube_of_exists_trivialization htriv_S (Fin n)
  let H_S : C(I × (Fin n → I), S) :=
    ⟨fun x ↦ ⟨H x, hH_sub ⟨x, rfl⟩⟩, Continuous.subtype_mk H.continuous fun x ↦ hH_sub ⟨x, rfl⟩⟩
  let f_S : C(Fin n → I, p ⁻¹' S) :=
    ⟨fun y ↦ ⟨f y, by change p (f y) ∈ S; rw [← hH y]; exact hH_sub ⟨(0, y), rfl⟩⟩,
      Continuous.subtype_mk f.continuous fun y ↦ by
        change p (f y) ∈ S; rw [← hH y]; exact hH_sub ⟨(0, y), rfl⟩⟩
  have hHS : ∀ y, H_S (0, y) = p_S (f_S y) := fun y ↦ Subtype.ext (hH y)
  obtain ⟨G_S, hG_S, hG_S0⟩ := hHLP f_S H_S hHS
  refine ⟨⟨fun x ↦ (G_S x).val, continuous_subtypeVal.comp G_S.continuous⟩,
    funext fun x ↦ congrArg Subtype.val (congrFun hG_S x),
    fun y ↦ congrArg Subtype.val (hG_S0 y)⟩

/-- Every minimal Kan fibration `q : M ⟶ B` in `SSet.{u}` realizes to a Serre fibration
`|q| : |M| ⟶ |B|` in `TopCat.{u}`. -/
theorem mem_serreFibrations_toTop_of_isMinimalFibration {M B : SSet.{u}} {q : M ⟶ B}
    (hq : IsMinimalFibration q) :
    TauCeti.TopCat.serreFibrations (toTop.map q) := by
  refine mem_serreFibrations_toTop_of_forall_finite q fun A _ ↦ ?_
  have hpb : IsPullback (A.preimage q).ι (A.fromPreimage q) q A.ι :=
    isPullback_fromPreimage q A
  have hqA : IsMinimalFibration (A.fromPreimage q) := hq.of_isPullback hpb
  exact mem_serreFibrations_of_isLocallyTrivialMap (toTop.map (A.fromPreimage q))
    (isLocallyTrivialMap_toTop_of_isMinimalFibration_finite (A.fromPreimage q) hqA)

end SSet
