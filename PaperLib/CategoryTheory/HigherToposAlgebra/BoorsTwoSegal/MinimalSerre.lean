/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationCell
public import Mathlib.Topology.FiberBundle.Trivialization
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Geometric Realization of Minimal Kan Fibrations is a Serre Fibration

We prove that for any minimal Kan fibration `p : M ⟶ B` whose fibers are all isomorphic to a fixed
simplicial set `F`, the geometric realization `toTop.map p : |M| ⟶ |B|` is a Serre fibration
(`TauCeti.TopCat.serreFibrations (toTop.map p)`).

## Main results

* `SSet.exists_trivialization_of_finite_minimalFibration`: over a finite simplicial base `B`,
  `|p| : |M| → |B|` admits a `Bundle.Trivialization |F| (toTop.map p)` around every point of `|B|`.
* `SSet.serreFibrations_toTop_map_of_isMinimalFibration`: for an arbitrary base `B`,
  `toTop.map p` is a Serre fibration.
-/

public section

universe u

open CategoryTheory Simplicial Limits SSet Convexity Opposite
open scoped MonoidalCategory CartesianMonoidalCategory Topology

namespace SSet

section LocalTriviality

private lemma locallyCompactSpace_of_compact_t2 {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : LocallyCompactSpace X :=
  WeaklyLocallyCompactSpace.locallyCompactSpace

private lemma finite_of_finite_nonDegenerate (X : SSet.{u})
    [Finite (Σ n : ℕ, X.nonDegenerate n)] : X.Finite :=
  ⟨Finite.of_injective
    (fun s : X.N ↦ (⟨s.dim, ⟨s.simplex, s.nonDegenerate⟩⟩ : Σ n : ℕ, X.nonDegenerate n))
    (fun a b h ↦ by
      obtain ⟨d₁, ⟨x₁, hx₁⟩, rfl⟩ := a.mk_surjective
      obtain ⟨d₂, ⟨x₂, hx₂⟩, rfl⟩ := b.mk_surjective
      cases h
      rfl)⟩

private lemma isClosed_union_compl_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {W : Set X} (hW : IsOpen W) {f : X → Y} (hf : ContinuousOn f W)
    {K : Set Y} (hK : IsClosed K) : IsClosed ((f ⁻¹' K ∩ W) ∪ Wᶜ) := by
  rw [← isOpen_compl_iff]
  have heq : ((f ⁻¹' K ∩ W) ∪ Wᶜ)ᶜ = W ∩ f ⁻¹' Kᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage]
    tauto
  rw [heq]
  exact hf.isOpen_inter_preimage hW hK.isOpen_compl

/-- Build a `Bundle.Trivialization` from an explicit homeomorphism `p ⁻¹' U ≃ₜ U × F` over an open
set `U`, assuming `E`, `B`, and `F` are nonempty. -/
noncomputable def mkTrivialization {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] (p : E → B) (hp : Continuous p) {U : Set B} (hU : IsOpen U)
    (e : (p ⁻¹' U) ≃ₜ U × F) (he_fst : ∀ x : p ⁻¹' U, (e x).1.val = p x.val)
    (hE : Nonempty E) (hB : Nonempty B) (hF : Nonempty F) :
    Bundle.Trivialization F p := by
  classical
  refine
    { toFun := fun x ↦
        if hx : x ∈ p ⁻¹' U then ((e ⟨x, hx⟩).1.val, (e ⟨x, hx⟩).2) else (hB.some, hF.some)
      invFun := fun q ↦
        if hq : q.1 ∈ U then (e.symm (⟨q.1, hq⟩, q.2)).val else hE.some
      source := p ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' := fun x hx ↦ by
        simp only [hx, ↓reduceDIte, Set.mem_prod, Set.mem_univ, and_true]
        exact (e ⟨x, hx⟩).1.property
      map_target' := fun q hq ↦ by
        have hq1 : q.1 ∈ U := (Set.mem_prod.1 hq).1
        simp only [hq1, ↓reduceDIte]
        exact (e.symm (⟨q.1, hq1⟩, q.2)).property
      left_inv' := fun x hx ↦ by
        have hmem : (e ⟨x, hx⟩).1.val ∈ U := (e ⟨x, hx⟩).1.property
        simp only [hx, ↓reduceDIte, hmem]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
      right_inv' := fun q hq ↦ by
        have hq1 : q.1 ∈ U := (Set.mem_prod.1 hq).1
        have hmem : (e.symm (⟨q.1, hq1⟩, q.2)).val ∈ p ⁻¹' U := (e.symm (⟨q.1, hq1⟩, q.2)).property
        simp only [hq1, ↓reduceDIte, hmem]
        have heq := e.apply_symm_apply (⟨q.1, hq1⟩, q.2)
        simp only [Subtype.coe_eta, heq, Prod.mk.eta]
      open_source := hU.preimage hp
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hfun : (Set.domRestrict (p ⁻¹' U) (fun x : E ↦
            if hx : x ∈ p ⁻¹' U then ((e ⟨x, hx⟩).1.val, (e ⟨x, hx⟩).2) else (hB.some, hF.some))) =
            fun x : p ⁻¹' U ↦ ((e x).1.val, (e x).2) := by
          funext x
          change (if hx : x.val ∈ p ⁻¹' U then ((e ⟨x.val, hx⟩).1.val, (e ⟨x.val, hx⟩).2)
            else (hB.some, hF.some)) = ((e x).1.val, (e x).2)
          rw [dite_eq_left x.property]
        rw [hfun]
        exact (continuous_subtypeVal.comp (continuous_fst.comp e.continuous)).prodMk
          (continuous_snd.comp e.continuous)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hfun : (Set.domRestrict (U ×ˢ Set.univ) (fun q : B × F ↦
            if hq : q.1 ∈ U then (e.symm (⟨q.1, hq⟩, q.2)).val else hE.some)) =
            fun q : (U ×ˢ Set.univ : Set (B × F)) ↦
              (e.symm (⟨q.val.1, (Set.mem_prod.1 q.property).1⟩, q.val.2)).val := by
          funext q
          change (if hq : q.val.1 ∈ U then (e.symm (⟨q.val.1, hq⟩, q.val.2)).val else hE.some) = _
          exact dite_eq_left (Set.mem_prod.1 q.property).1
        rw [hfun]
        refine continuous_subtypeVal.comp (e.symm.continuous.comp ?_)
        exact ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtypeVal)
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun x hx ↦ by
        change (if hx' : x ∈ p ⁻¹' U then ((e ⟨x, hx'⟩).1.val, (e ⟨x, hx'⟩).2)
          else (hB.some, hF.some)).1 = p x
        rw [dite_eq_left hx]
        exact he_fst ⟨x, hx⟩ }

/-- Transport a trivialization along the open-and-closed subcomplex inclusion when peeling a
`0`-simplex. -/
private noncomputable def trivOfZeroCell {M B F : SSet.{u}} (p : M ⟶ B)
    (P : MaxCellPeel B 0)
    (eA : Bundle.Trivialization |F| (toTop.map (P.sub.fromPreimage p)))
    {a : |P.sub|} (ha : a ∈ eA.baseSet) (hF : Nonempty |F|) :
    { e : Bundle.Trivialization |F| (toTop.map p) // toTop.map P.sub.ι a ∈ e.baseSet } := by
  let A := P.sub
  let M_A := A.preimage p
  let p_A := A.fromPreimage p
  let iA : |A| → |B| := toTop.map A.ι
  let jA : |M_A| → |M| := toTop.map M_A.ι
  have hceA : Topology.IsClosedEmbedding iA := isClosedEmbedding_toTop_subcomplex A
  have hceM : Topology.IsClosedEmbedding jA := isClosedEmbedding_toTop_subcomplex M_A
  let U : Set |B| := iA '' eA.baseSet
  have hU_open : IsOpen U := by
    rw [P.isOpen_iff_peel]
    refine ⟨?_, ?_⟩
    · have hpre : iA ⁻¹' U = eA.baseSet := Set.preimage_image_eq _ (toTop_map_ι_injective A)
      rw [hpre]
      exact eA.open_baseSet
    · have hpre : toTopObjMk P.simplex.val ⁻¹' U = ∅ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨x, -, hx⟩
        exact P.toTopObjMk_simplex_notMem_range_zero w ⟨x, hx⟩
      rw [hpre]
      exact isOpen_empty
  have hpre_eq : (toTop.map p) ⁻¹' U = jA '' eA.source := by
    ext m
    constructor
    · rintro ⟨b, hb, hbm⟩
      have hm : m ∈ Set.range jA := by
        rw [← toTop_preimage_subcomplex_eq_range p A]
        exact ⟨b, hbm⟩
      obtain ⟨mA, rfl⟩ := hm
      refine ⟨mA, ?_, rfl⟩
      rw [eA.source_eq, Set.mem_preimage]
      have hcomm : iA (toTop.map p_A mA) = toTop.map p (jA mA) := by
        change toTop.map A.ι (toTop.map p_A mA) = toTop.map p (toTop.map M_A.ι mA)
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, A.fromPreimage_ι p,
          Functor.map_comp, ConcreteCategory.comp_apply]
      rw [toTop_map_ι_injective A (hcomm.trans hbm.symm)]
      exact hb
    · rintro ⟨mA, hmA, rfl⟩
      rw [eA.source_eq, Set.mem_preimage] at hmA
      refine ⟨toTop.map p_A mA, hmA, ?_⟩
      change toTop.map A.ι (toTop.map p_A mA) = toTop.map p (toTop.map M_A.ι mA)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, A.fromPreimage_ι p,
        Functor.map_comp, ConcreteCategory.comp_apply]
  have hmemU : iA a ∈ U := ⟨a, ha, rfl⟩
  let hA_homeo : eA.baseSet ≃ₜ U :=
    { toFun := fun x ↦ ⟨iA x.val, x.val, x.property, rfl⟩
      invFun := fun y ↦
        ⟨hceA.isEmbedding.toHomeomorph.symm ⟨y.val, let ⟨x, _, hx⟩ := y.property; ⟨x, hx⟩⟩, by
          obtain ⟨x, hx, hxy⟩ := y.property
          have h1 : hceA.isEmbedding.toHomeomorph.symm ⟨y.val, ⟨x, hxy⟩⟩ = x := by
            apply toTop_map_ι_injective A
            exact (congrArg Subtype.val
              (hceA.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.val, ⟨x, hxy⟩⟩)).trans hxy.symm
          simpa [h1] using hx⟩
      left_inv := fun x ↦ Subtype.ext (by
        apply toTop_map_ι_injective A
        exact congrArg Subtype.val
          (hceA.isEmbedding.toHomeomorph.apply_symm_apply ⟨iA x.val, ⟨x.val, rfl⟩⟩))
      right_inv := fun y ↦ Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val
          (hceA.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.val, let ⟨x, _, hx⟩ :=
              y.property; ⟨x, hx⟩⟩))
      continuous_toFun :=
        ((toTop.map A.ι).hom.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk
          (hceA.isEmbedding.toHomeomorph.symm.continuous.comp
            (Continuous.subtype_mk continuous_subtypeVal _)) _ }
  let hM_homeo : ((toTop.map p) ⁻¹' U : Set |M|) ≃ₜ eA.source :=
    { toFun := fun m ↦
        ⟨hceM.isEmbedding.toHomeomorph.symm ⟨m.val, by
          have hm : m.val ∈ jA '' eA.source := hpre_eq ▸ m.property
          obtain ⟨x, -, hx⟩ := hm
          exact ⟨x, hx⟩⟩, by
          have hm : m.val ∈ jA '' eA.source := hpre_eq ▸ m.property
          obtain ⟨x, hx, hxm⟩ := hm
          have h1 : hceM.isEmbedding.toHomeomorph.symm ⟨m.val, ⟨x, hxm⟩⟩ = x := by
            apply toTop_map_ι_injective M_A
            exact (congrArg Subtype.val
              (hceM.isEmbedding.toHomeomorph.apply_symm_apply ⟨m.val, ⟨x, hxm⟩⟩)).trans hxm.symm
          simpa [h1] using hx⟩
      invFun := fun x ↦ ⟨jA x.val, hpre_eq.symm ▸ ⟨x.val, x.property, rfl⟩⟩
      left_inv := fun m ↦ Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val
          (hceM.isEmbedding.toHomeomorph.apply_symm_apply ⟨m.val, by
            have hm : m.val ∈ jA '' eA.source := hpre_eq ▸ m.property
            obtain ⟨x, -, hx⟩ := hm
            exact ⟨x, hx⟩⟩))
      right_inv := fun x ↦ Subtype.ext (by
        apply toTop_map_ι_injective M_A
        exact congrArg Subtype.val
          (hceM.isEmbedding.toHomeomorph.apply_symm_apply ⟨jA x.val, ⟨x.val, rfl⟩⟩))
      continuous_toFun := by
        refine Continuous.subtype_mk
          (hceM.isEmbedding.toHomeomorph.symm.continuous.comp
            (Continuous.subtype_mk continuous_subtypeVal _)) _
      continuous_invFun :=
        ((toTop.map M_A.ι).hom.continuous.comp continuous_subtypeVal).subtype_mk _ }
  let eA_homeo : eA.source ≃ₜ eA.baseSet × |F| :=
    { toFun := fun x ↦ (⟨(eA x.val).1, by
        have hm := eA.map_source x.property
        rw [eA.target_eq] at hm
        exact hm.1⟩, (eA x.val).2)
      invFun := fun q ↦ ⟨eA.invFun (q.1.val, q.2), eA.map_target (by
        rw [eA.target_eq]; exact ⟨q.1.property, trivial⟩)⟩
      left_inv := fun x ↦ Subtype.ext (eA.left_inv x.property)
      right_inv := fun q ↦ by
        dsimp only
        have hr := eA.apply_symm_apply' (x := q.2) q.1.property
        exact Prod.ext (Subtype.ext (congrArg (fun r : |A| × |F| ↦ r.1) hr))
          (congrArg (fun r : |A| × |F| ↦ r.2) hr)
      continuous_toFun := by
        have hc := continuousOn_iff_continuous_domRestrict.1 eA.continuousOn_toFun
        exact (Continuous.subtype_mk (continuous_fst.comp hc) _).prodMk (continuous_snd.comp hc)
      continuous_invFun := by
        have hc := continuousOn_iff_continuous_domRestrict.1 eA.continuousOn_invFun
        refine (hc.comp (((continuous_subtypeVal.comp continuous_fst).prodMk
          continuous_snd).subtype_mk (fun q ↦ by
            rw [eA.target_eq]; exact ⟨q.1.property, trivial⟩))).subtype_mk _ }
  let e_tot : ((toTop.map p) ⁻¹' U : Set |M|) ≃ₜ U × |F| :=
    (hM_homeo.trans eA_homeo).trans (Homeomorph.prodCongr hA_homeo (Homeomorph.refl |F|))
  have he_fst : ∀ x : ((toTop.map p) ⁻¹' U : Set |M|), (e_tot x).1.val = toTop.map p x.val := by
    intro x
    change iA (eA (hM_homeo x).val).1 = toTop.map p x.val
    rw [eA.coe_fst (hM_homeo x).property]
    have hcomm : iA (toTop.map p_A (hM_homeo x).val) = toTop.map p (jA (hM_homeo x).val) := by
      change toTop.map A.ι (toTop.map p_A (hM_homeo x).val) =
        toTop.map p (toTop.map M_A.ι (hM_homeo x).val)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, A.fromPreimage_ι p,
        Functor.map_comp, ConcreteCategory.comp_apply]
    rw [hcomm]
    congr 1
    exact congrArg Subtype.val (hM_homeo.symm_apply_apply x)
  have hM_ne : Nonempty |M| := ⟨(e_tot.symm (⟨iA a, hmemU⟩, hF.some)).val⟩
  exact ⟨mkTrivialization (toTop.map p) (toTop.map p).hom.continuous hU_open e_tot he_fst
    hM_ne ⟨iA a⟩ hF, hmemU⟩

/-- Trivialization on the open interior of a peeled maximal `d`-cell. -/
private noncomputable def trivOfInteriorCell {M B F : SSet.{u}} {d : ℕ} (p : M ⟶ B)
    (P : MaxCellPeel B d)
    (H_σ : |F| × StdSimplex ℝ (Fin (d + 1)) ≃ₜ |pullback p (yonedaEquiv.symm P.simplex.val)|)
    (hH_snd : ∀ q, ⦋d⦌.toTopHomeo
      (toTop.map (pullback.snd p (yonedaEquiv.symm P.simplex.val)) (H_σ q)) = q.2)
    {z : |B|} (hz : z ∉ Set.range (toTop.map P.sub.ι)) (hF : Nonempty |F|) :
    { e : Bundle.Trivialization |F| (toTop.map p) // z ∈ e.baseSet } := by
  let A := P.sub
  let M_A := A.preimage p
  let σHom : Δ[d] ⟶ B := yonedaEquiv.symm P.simplex.val
  let U : Set |B| := (Set.range (toTop.map A.ι))ᶜ
  have hU_open : IsOpen U := (isClosedEmbedding_toTop_subcomplex A).isClosed_range.isOpen_compl
  let W : Set (StdSimplex ℝ (Fin (d + 1))) := toTopObjMk P.simplex.val ⁻¹' U
  have hW_open : IsOpen W := hU_open.preimage (continuous_toTopObjMk P.simplex.val)
  let Φ : |F| × StdSimplex ℝ (Fin (d + 1)) → |M| :=
    fun q ↦ toTop.map (pullback.fst p σHom) (H_σ q)
  have hΦ_cont : Continuous Φ :=
    (toTop.map (pullback.fst p σHom)).hom.continuous.comp H_σ.continuous
  have hΦ_proj : ∀ q, toTop.map p (Φ q) = toTopObjMk P.simplex.val q.2 := by
    intro q
    change toTop.map p (toTop.map (pullback.fst p σHom) (H_σ q)) = toTopObjMk P.simplex.val q.2
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, pullback.condition, Functor.map_comp,
      ConcreteCategory.comp_apply]
    have h1 : toTop.map (pullback.snd p σHom) (H_σ q) = ⦋d⦌.toTopHomeo.symm q.2 :=
      ⦋d⦌.toTopHomeo.injective (by rw [Homeomorph.apply_symm_apply]; exact hH_snd q)
    rw [h1]
    exact toTop_map_yonedaEquiv_symm_toTopHomeo_symm P.simplex.val q.2
  -- Homeomorphism `W ≃ₜ U` induced by `toTopObjMk P.simplex.1`
  have hW_bij : Function.Bijective (fun w : W ↦
      (⟨toTopObjMk P.simplex.val w.val, w.property⟩ : U)) := by
    refine ⟨fun w₁ w₂ h ↦
        Subtype.ext (P.toTopObjMk_simplex_injOn w₁.property w₂.property (congrArg Subtype.val h)),
      fun u ↦ ?_⟩
    obtain ⟨w, hw⟩ := (P.exists_unique_of_notMem_range u.property).exists
    exact ⟨⟨w, by change toTopObjMk P.simplex.val w ∈ U; rw [hw]; exact u.property⟩, Subtype.ext hw⟩
  let eWU_eqv : W ≃ U := Equiv.ofBijective _ hW_bij
  have heWU_cont : Continuous eWU_eqv :=
    ((continuous_toTopObjMk P.simplex.val).comp continuous_subtypeVal).subtype_mk _
  have heWU_inv_cont : Continuous eWU_eqv.symm := by
    rw [continuous_iff_isClosed]
    intro K hK
    rw [isClosed_induced_iff] at hK
    obtain ⟨C, hC_closed, rfl⟩ := hK
    have hS_closed : IsClosed (toTopObjMk P.simplex.val '' C ∪ Set.range (toTop.map A.ι)) := by
      rw [P.isClosed_iff_peel]
      refine ⟨?_, ?_⟩
      · have : toTop.map A.ι ⁻¹' (toTopObjMk P.simplex.val '' C ∪ Set.range (toTop.map A.ι)) =
            Set.univ :=
          Set.eq_univ_iff_forall.2 fun a ↦ Or.inr ⟨a, rfl⟩
        rw [this]; exact isClosed_univ
      · have hpre : toTopObjMk P.simplex.val ⁻¹'
            (toTopObjMk P.simplex.val '' C ∪ Set.range (toTop.map A.ι)) = C ∪ Wᶜ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_compl_iff]
          constructor
          · rintro (⟨c, hc, hcw⟩ | hrange)
            · by_cases hw : w ∈ W
              · have hcW : c ∈ W := by change toTopObjMk P.simplex.val c ∈ U; rw [hcw]; exact hw
                exact Or.inl ((P.toTopObjMk_simplex_injOn hcW hw hcw) ▸ hc)
              · exact Or.inr hw
            · exact Or.inr fun hw ↦ hw hrange
          · rintro (hc | hnw)
            · exact Or.inl ⟨w, hc, rfl⟩
            · exact Or.inr (by simpa [W, U] using hnw)
        rw [hpre]
        exact hC_closed.union hW_open.isClosed_compl
    rw [isClosed_induced_iff]
    refine ⟨toTopObjMk P.simplex.val '' C ∪ Set.range (toTop.map A.ι), hS_closed, ?_⟩
    ext u
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨c, hc, hcu⟩ | hrange)
      · have hcW : c ∈ W := by change toTopObjMk P.simplex.val c ∈ U; rw [hcu]; exact u.property
        have hsym : eWU_eqv.symm u = ⟨c, hcW⟩ := eWU_eqv.symm_apply_eq.2 (Subtype.ext hcu.symm)
        rw [hsym]; exact hc
      · exact False.elim (u.property hrange)
    · intro hu
      refine Or.inl ⟨(eWU_eqv.symm u).val, hu, ?_⟩
      exact congrArg Subtype.val (eWU_eqv.apply_symm_apply u)
  let hWU : W ≃ₜ U :=
    { toEquiv := eWU_eqv
      continuous_toFun := heWU_cont
      continuous_invFun := heWU_inv_cont }
  -- Bijection `|F| × W ≃ |p| ⁻¹' U` induced by `Φ`
  have hΦ_maps : ∀ q : |F| × W, Φ (q.1, q.2.val) ∈ (toTop.map p) ⁻¹' U := fun q ↦ by
    change toTop.map p (Φ (q.1, q.2.val)) ∈ U
    rw [hΦ_proj]; exact q.2.property
  have hΦ_bij : Function.Bijective
      (fun q : |F| × W ↦ (⟨Φ (q.1, q.2.val), hΦ_maps q⟩ : (toTop.map p) ⁻¹' U)) := by
    constructor
    · rintro ⟨f₁, w₁⟩ ⟨f₂, w₂⟩ h
      have hval : Φ (f₁, w₁.val) = Φ (f₂, w₂.val) := congrArg Subtype.val h
      have hw_eq : w₁ = w₂ := by
        apply hWU.injective
        apply Subtype.ext
        change toTopObjMk P.simplex.val w₁.val = toTopObjMk P.simplex.val w₂.val
        rw [← hΦ_proj (f₁, w₁.val), ← hΦ_proj (f₂, w₂.val), hval]
      subst hw_eq
      have hpb_eq : H_σ (f₁, w₁.val) = H_σ (f₂, w₁.val) := by
        apply (toTop_pullback_bijective p σHom).1
        apply Subtype.ext
        ext1
        · exact hval
        · exact ⦋d⦌.toTopHomeo.injective ((hH_snd (f₁, w₁.val)).trans (hH_snd (f₂, w₁.val)).symm)
      have hf_eq : f₁ = f₂ := congrArg Prod.fst (H_σ.injective hpb_eq)
      subst hf_eq
      rfl
    · intro m
      let w : W := hWU.symm ⟨toTop.map p m.val, m.property⟩
      have hw_eq : toTopObjMk P.simplex.val w.val = toTop.map p m.val :=
        congrArg Subtype.val (hWU.apply_symm_apply ⟨toTop.map p m.val, m.property⟩)
      have hσ_eq : toTop.map p m.val = toTop.map σHom (⦋d⦌.toTopHomeo.symm w.val) := by
        rw [← hw_eq, toTop_map_yonedaEquiv_symm_toTopHomeo_symm]
      obtain ⟨pb, hpb⟩ :=
        (toTop_pullback_bijective p σHom).2 ⟨(m.val, ⦋d⦌.toTopHomeo.symm w.val), hσ_eq⟩
      have hpb_fst : toTop.map (pullback.fst p σHom) pb = m.val :=
        congrArg (fun r : { r : |M| × |Δ[d]| // _ } ↦ r.val.1) hpb
      have hpb_snd : toTop.map (pullback.snd p σHom) pb = ⦋d⦌.toTopHomeo.symm w.val :=
        congrArg (fun r : { r : |M| × |Δ[d]| // _ } ↦ r.val.2) hpb
      let q := H_σ.symm pb
      have hq2 : q.2 = w.val := by
        have := hH_snd q
        rw [H_σ.apply_symm_apply, hpb_snd, Homeomorph.apply_symm_apply] at this
        exact this.symm
      refine ⟨(q.1, w), Subtype.ext ?_⟩
      change toTop.map (pullback.fst p σHom) (H_σ (q.1, w.val)) = m.val
      rw [← hq2, Prod.mk.eta, H_σ.apply_symm_apply, hpb_fst]
  let eΦ_eqv : |F| × W ≃ ((toTop.map p) ⁻¹' U : Set |M|) := Equiv.ofBijective _ hΦ_bij
  have heΦ_cont : Continuous eΦ_eqv :=
    (hΦ_cont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  have heΦ_inv_cont : Continuous eΦ_eqv.symm := by
    rw [continuous_iff_isClosed]
    intro K hK
    have hind : Topology.IsInducing
        (fun q : |F| × W ↦ (q.1, q.2.val) : |F| × W → |F| × StdSimplex ℝ (Fin (d + 1))) :=
      Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
    rw [hind.isClosed_iff] at hK
    obtain ⟨C, hC_closed, rfl⟩ := hK
    let S : Set |M| := Φ '' (C ∩ (Set.univ ×ˢ W)) ∪ Set.range (toTop.map M_A.ι)
    have hS_closed : IsClosed S := by
      rw [P.isClosed_total_iff_peel p]
      refine ⟨?_, ?_⟩
      · have : toTop.map M_A.ι ⁻¹' S = Set.univ :=
          Set.eq_univ_iff_forall.2 fun x ↦ Or.inr ⟨x, rfl⟩
        rw [this]; exact isClosed_univ
      · rw [← H_σ.isClosed_preimage]
        change IsClosed (Φ ⁻¹' S)
        have hpre : Φ ⁻¹' S = C ∪ (Set.univ ×ˢ Wᶜ) := by
          ext q
          simp only [Set.mem_preimage, S, Set.mem_union, Set.mem_image, Set.mem_inter_iff,
            Set.mem_prod, Set.mem_univ, true_and, Set.mem_compl_iff]
          constructor
          · rintro (⟨q', ⟨hq'C, hq'W⟩, hqq'⟩ | hrange)
            · by_cases hqW : q.2 ∈ W
              · have heq := eΦ_eqv.injective (Subtype.ext hqq' :
                  eΦ_eqv (q'.1, ⟨q'.2, hq'W⟩) = eΦ_eqv (q.1, ⟨q.2, hqW⟩))
                have hq_eq : q' = q :=
                  Prod.ext (congrArg (fun r : |F| × W ↦ r.1) heq)
                    (congrArg (fun r : |F| × W ↦ r.2.val) heq)
                exact Or.inl (hq_eq ▸ hq'C)
              · exact Or.inr hqW
            · rw [← toTop_preimage_subcomplex_eq_range p A] at hrange
              change toTop.map p (Φ q) ∈ Set.range (toTop.map A.ι) at hrange
              rw [hΦ_proj] at hrange
              exact Or.inr fun hqW ↦ hqW hrange
          · rintro (hqC | hnqW)
            · by_cases hqW : q.2 ∈ W
              · exact Or.inl ⟨q, ⟨hqC, hqW⟩, rfl⟩
              · refine Or.inr ?_
                rw [← toTop_preimage_subcomplex_eq_range p A]
                change toTop.map p (Φ q) ∈ Set.range (toTop.map A.ι)
                rw [hΦ_proj]
                simpa [W, U] using hqW
            · refine Or.inr ?_
              rw [← toTop_preimage_subcomplex_eq_range p A]
              change toTop.map p (Φ q) ∈ Set.range (toTop.map A.ι)
              rw [hΦ_proj]
              simpa [W, U] using hnqW
        rw [hpre]
        exact hC_closed.union (isClosed_univ.prod hW_open.isClosed_compl)
    rw [isClosed_induced_iff]
    refine ⟨S, hS_closed, ?_⟩
    ext m
    simp only [Set.mem_preimage, S, Set.mem_union, Set.mem_image, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_univ, true_and]
    constructor
    · rintro (⟨q, ⟨hqC, hqW⟩, hqm⟩ | hrange)
      · have hsym : eΦ_eqv.symm m = (q.1, ⟨q.2, hqW⟩) :=
          eΦ_eqv.symm_apply_eq.2 (Subtype.ext hqm.symm)
        rw [hsym]; exact hqC
      · rw [← toTop_preimage_subcomplex_eq_range p A] at hrange
        exact False.elim (m.property hrange)
    · intro hm
      refine Or.inl ⟨((eΦ_eqv.symm m).1, (eΦ_eqv.symm m).2.val), ⟨hm,
          (eΦ_eqv.symm m).2.property⟩, ?_⟩
      exact congrArg Subtype.val (eΦ_eqv.apply_symm_apply m)
  let hΦ : |F| × W ≃ₜ ((toTop.map p) ⁻¹' U : Set |M|) :=
    { toEquiv := eΦ_eqv, continuous_toFun := heΦ_cont, continuous_invFun := heΦ_inv_cont }
  let e_tot : ((toTop.map p) ⁻¹' U : Set |M|) ≃ₜ U × |F| :=
    (hΦ.symm.trans (Homeomorph.prodComm |F| W)).trans
      (Homeomorph.prodCongr hWU (Homeomorph.refl |F|))
  have he_fst : ∀ x : ((toTop.map p) ⁻¹' U : Set |M|), (e_tot x).1.val = toTop.map p x.val := by
    intro x
    change toTopObjMk P.simplex.val (hΦ.symm x).2.val = toTop.map p x.val
    rw [← hΦ_proj ((hΦ.symm x).1, (hΦ.symm x).2.val)]
    congr 1
    exact congrArg Subtype.val (hΦ.apply_symm_apply x)
  have hM_ne : Nonempty |M| := ⟨(e_tot.symm (⟨z, hz⟩, hF.some)).val⟩
  exact ⟨mkTrivialization (toTop.map p) (toTop.map p).hom.continuous hU_open e_tot he_fst
    hM_ne ⟨z⟩ hF, hz⟩

/-- Extend a local trivialization `eA` over `P.sub` across an attached `(m + 1)`-cell using the
radial retraction `simplexRadialRetract m`. -/
private noncomputable def trivOfSuccCell {M B F : SSet.{u}} {m : ℕ} (p : M ⟶ B)
    [Finite (Σ n : ℕ, B.nonDegenerate n)]
    (P : MaxCellPeel B (m + 1))
    (eA : Bundle.Trivialization |F| (toTop.map (P.sub.fromPreimage p)))
    {a : |P.sub|} (ha : a ∈ eA.baseSet) (hF : Nonempty |F|)
    (H_σ : |F| × StdSimplex ℝ (Fin (m + 2)) ≃ₜ |pullback p (yonedaEquiv.symm P.simplex.val)|)
    (hH_snd : ∀ q, ⦋m + 1⦌.toTopHomeo
      (toTop.map (pullback.snd p (yonedaEquiv.symm P.simplex.val)) (H_σ q)) = q.2) :
    { e : Bundle.Trivialization |F| (toTop.map p) // toTop.map P.sub.ι a ∈ e.baseSet } := by
  classical
  let A := P.sub
  let M_A := A.preimage p
  let p_A := A.fromPreimage p
  let σHom : Δ[m + 1] ⟶ B := yonedaEquiv.symm P.simplex.val
  let iA : |A| → |B| := toTop.map A.ι
  let jA : |M_A| → |M| := toTop.map M_A.ι
  haveI : B.Finite := finite_of_finite_nonDegenerate B
  have hcompB : CompactSpace |B| := compactSpace_toTop_of_finite B
  have ht2B : T2Space |B| := t2Space_toTop_of_finite B
  have hlcB : LocallyCompactSpace |B| := @locallyCompactSpace_of_compact_t2 |B| _ hcompB ht2B
  have hcompA : CompactSpace |A| := compactSpace_toTop_of_finite A
  have hp_comm : ∀ x : |M_A|, toTop.map p (jA x) = iA (toTop.map p_A x) := fun x ↦ by
    change toTop.map p (toTop.map M_A.ι x) = toTop.map A.ι (toTop.map p_A x)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← A.fromPreimage_ι p,
      Functor.map_comp, ConcreteCategory.comp_apply]
  let Φ : |F| × StdSimplex ℝ (Fin (m + 2)) → |M| :=
    fun q ↦ toTop.map (pullback.fst p σHom) (H_σ q)
  have hΦ_cont : Continuous Φ :=
    (toTop.map (pullback.fst p σHom)).hom.continuous.comp H_σ.continuous
  have hΦ_proj : ∀ q, toTop.map p (Φ q) = toTopObjMk P.simplex.val q.2 := by
    intro q
    change toTop.map p (toTop.map (pullback.fst p σHom) (H_σ q)) = toTopObjMk P.simplex.val q.2
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, pullback.condition, Functor.map_comp,
      ConcreteCategory.comp_apply]
    have h1 : toTop.map (pullback.snd p σHom) (H_σ q) = ⦋m + 1⦌.toTopHomeo.symm q.2 :=
      ⦋m + 1⦌.toTopHomeo.injective (by rw [Homeomorph.apply_symm_apply]; exact hH_snd q)
    rw [h1]
    exact toTop_map_yonedaEquiv_symm_toTopHomeo_symm P.simplex.val q.2
  -- Attaching map `att : simplexBdry m → |A|`
  have hbdry_mem : ∀ w : simplexBdry m, toTopObjMk P.simplex.val w.val ∈ Set.range iA := fun w ↦
    (P.toTopObjMk_simplex_mem_range_iff_succ w.val).2 w.property
  let attPair := liftIntoSubcomplex A (fun w : simplexBdry m ↦ toTopObjMk P.simplex.val w.val)
    ((continuous_toTopObjMk P.simplex.val).comp continuous_subtypeVal) hbdry_mem
  let att : C(simplexBdry m, |A|) := attPair.val
  have hatt : ∀ w : simplexBdry m, iA (att w) = toTopObjMk P.simplex.val w.val := attPair.property
  -- Open sets `Vb ⊆ simplexBdry m`, `V ⊆ Δ^{m+1}`, `U ⊆ |B|`
  let Vb : Set (simplexBdry m) := att ⁻¹' eA.baseSet
  have hVb_open : IsOpen Vb := eA.open_baseSet.preimage att.continuous
  let r := simplexRadialRetract m
  let V : Set (StdSimplex ℝ (Fin (m + 2))) :=
    Set.ofPred fun w ↦ ∃ hw : w ≠ simplexBary m, r ⟨w, hw⟩ ∈ Vb
  have hV_open : IsOpen V := by
    have hopen_sub : IsOpen (r ⁻¹' Vb) := hVb_open.preimage (continuous_simplexRadialRetract m)
    have ht2S : T2Space (StdSimplex ℝ (Fin (m + 2))) :=
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).t2Space
    have hopen_compl : IsOpen ({simplexBary m}ᶜ : Set (StdSimplex ℝ (Fin (m + 2)))) :=
      (@isClosed_singleton _ _ ht2S.t1Space (simplexBary m)).isOpen_compl
    have hV_eq : V = Subtype.val '' (r ⁻¹' Vb) := by
      ext w
      simp only [V, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Subtype.exists]
      exact ⟨fun ⟨hw, hr⟩ ↦ ⟨w, hw, hr, rfl⟩,
        fun ⟨w', hw', hr, hww⟩ ↦ ⟨hww ▸ hw', by subst hww; exact hr⟩⟩
    rw [hV_eq]
    exact hopen_compl.isOpenMap_subtypeVal _ hopen_sub
  have hV_bdry : ∀ w : simplexBdry m, w.val ∈ V ↔ w ∈ Vb := fun w ↦ by
    have hne : w.val ≠ simplexBary m := fun h ↦ simplexBary_notMem_simplexBdry m (h ▸ w.property)
    have hreq : r ⟨w.val, hne⟩ = w :=
        Subtype.ext (simplexRadialRetract_eq_self m ⟨w.val, hne⟩ w.property)
    exact ⟨fun ⟨hw, hr⟩ ↦ by simpa [hreq] using hr, fun hw ↦ ⟨hne, by simpa [hreq] using hw⟩⟩
  let U : Set |B| := iA '' eA.baseSet ∪ toTopObjMk P.simplex.val '' V
  have hU_pre_A : iA ⁻¹' U = eA.baseSet := by
    ext x
    constructor
    · rintro (⟨y, hy, hyx⟩ | ⟨w, hwV, hwx⟩)
      · exact (toTop_map_ι_injective A hyx) ▸ hy
      · have hwb : w ∈ simplexBdry m :=
          (P.toTopObjMk_simplex_mem_range_iff_succ w).1 ⟨x, hwx.symm⟩
        have hwVb : (⟨w, hwb⟩ : simplexBdry m) ∈ Vb := (hV_bdry ⟨w, hwb⟩).1 hwV
        have hax : att ⟨w, hwb⟩ = x := toTop_map_ι_injective A ((hatt ⟨w, hwb⟩).trans hwx)
        exact hax ▸ hwVb
    · intro hx; exact Or.inl ⟨x, hx, rfl⟩
  have hU_pre_σ : toTopObjMk P.simplex.val ⁻¹' U = V := by
    ext w
    constructor
    · rintro (⟨x, hx, hxw⟩ | ⟨w', hw'V, hw'w⟩)
      · have hwb : w ∈ simplexBdry m := (P.toTopObjMk_simplex_mem_range_iff_succ w).1 ⟨x, hxw⟩
        refine (hV_bdry ⟨w, hwb⟩).2 ?_
        have hax : att ⟨w, hwb⟩ = x := toTop_map_ι_injective A ((hatt ⟨w, hwb⟩).trans hxw.symm)
        simpa [Vb, hax] using hx
      · by_cases hwb : w' ∈ simplexBdry m
        · have hw'range : toTopObjMk P.simplex.val w' ∈ Set.range iA := hbdry_mem ⟨w', hwb⟩
          have hw_b : w ∈ simplexBdry m :=
            (P.toTopObjMk_simplex_mem_range_iff_succ w).1 (hw'w ▸ hw'range)
          refine (hV_bdry ⟨w, hw_b⟩).2 ?_
          have hax : att ⟨w, hw_b⟩ = att ⟨w', hwb⟩ :=
            toTop_map_ι_injective A
              ((hatt ⟨w, hw_b⟩).trans (hw'w.symm.trans (hatt ⟨w', hwb⟩).symm))
          simpa [Vb, hax] using (hV_bdry ⟨w', hwb⟩).1 hw'V
        · have hnr : toTopObjMk P.simplex.val w' ∉ Set.range iA := fun hr ↦
            hwb ((P.toTopObjMk_simplex_mem_range_iff_succ w').1 hr)
          have hnr' : toTopObjMk P.simplex.val w ∉ Set.range iA := hw'w ▸ hnr
          exact (P.toTopObjMk_simplex_injOn hnr hnr' hw'w) ▸ hw'V
    · intro hw; exact Or.inr ⟨w, hw, rfl⟩
  have hU_open : IsOpen U := by
    rw [P.isOpen_iff_peel]
    exact ⟨by rw [hU_pre_A]; exact eA.open_baseSet, by rw [hU_pre_σ]; exact hV_open⟩
  -- Transition map `g : Vb × |F| → |F|`
  have hΦ_bdry_mem : ∀ q : Vb × |F|, Φ (q.2, q.1.val.val) ∈ Set.range jA := fun q ↦ by
    rw [← toTop_preimage_subcomplex_eq_range p A]
    change toTop.map p (Φ (q.2, q.1.val.val)) ∈ Set.range iA
    rw [hΦ_proj]
    exact hbdry_mem q.1.val
  let liftΦ := liftIntoSubcomplex M_A (fun q : Vb × |F| ↦ Φ (q.2, q.1.val.val))
    (hΦ_cont.comp (continuous_snd.prodMk
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst))))
    hΦ_bdry_mem
  have hliftΦ_src : ∀ q : Vb × |F|, liftΦ.val q ∈ eA.source := fun q ↦ by
    rw [eA.source_eq, Set.mem_preimage]
    have h1 : iA (toTop.map p_A (liftΦ.val q)) = iA (att q.1.val) := by
      rw [← hp_comm]
      dsimp only [jA]
      rw [liftΦ.property, hΦ_proj, hatt]
    rw [toTop_map_ι_injective A h1]
    exact q.1.property
  let g : Vb × |F| → |F| := fun q ↦ (eA (liftΦ.val q)).2
  have hg_cont : Continuous g :=
    continuous_snd.comp (eA.continuousOn_toFun.comp_continuous liftΦ.val.continuous hliftΦ_src)
  -- Inverse transition map `gInv : Vb × |F| → |F|`
  have heA_symm_proj : ∀ (w : Vb) (f' : |F|),
      toTop.map p (jA (eA.invFun (att w.val, f'))) =
        toTop.map σHom (⦋m + 1⦌.toTopHomeo.symm w.val.val) := fun w f' ↦ by
    rw [hp_comm]
    have hproj : toTop.map p_A (eA.invFun (att w.val, f')) = att w.val :=
      eA.proj_symm_apply' (x := f') w.property
    rw [hproj, hatt, toTop_map_yonedaEquiv_symm_toTopHomeo_symm]
  let pbEquiv := Equiv.ofBijective _ (toTop_pullback_bijective p σHom)
  let gInv : Vb × |F| → |F| := fun q ↦
    (H_σ.symm (pbEquiv.symm ⟨(jA (eA.invFun (att q.1.val, q.2)),
      ⦋m + 1⦌.toTopHomeo.symm q.1.val.val), heA_symm_proj q.1 q.2⟩)).1
  have hgInv_Φ : ∀ (w : Vb) (f' : |F|),
      Φ (gInv (w, f'), w.val.val) = jA (eA.invFun (att w.val, f')) := fun w f' ↦ by
    set pb := pbEquiv.symm ⟨(jA (eA.invFun (att w.val, f')),
      ⦋m + 1⦌.toTopHomeo.symm w.val.val), heA_symm_proj w f'⟩
    have hpb := pbEquiv.apply_symm_apply ⟨(jA (eA.invFun (att w.val, f')),
      ⦋m + 1⦌.toTopHomeo.symm w.val.val), heA_symm_proj w f'⟩
    have hfst : toTop.map (pullback.fst p σHom) pb = jA (eA.invFun (att w.val, f')) :=
      congrArg (fun r : { r : |M| × |Δ[m + 1]| // _ } ↦ r.val.1) hpb
    have hsnd : toTop.map (pullback.snd p σHom) pb = ⦋m + 1⦌.toTopHomeo.symm w.val.val :=
      congrArg (fun r : { r : |M| × |Δ[m + 1]| // _ } ↦ r.val.2) hpb
    have h2 : (H_σ.symm pb).2 = w.val.val := by
      have := hH_snd (H_σ.symm pb)
      rw [H_σ.apply_symm_apply, hsnd, Homeomorph.apply_symm_apply] at this
      exact this.symm
    change toTop.map (pullback.fst p σHom) (H_σ ((H_σ.symm pb).1, w.val.val)) = _
    rw [← h2, Prod.mk.eta, H_σ.apply_symm_apply, hfst]
  have hg_left : ∀ (w : Vb) (f : |F|), gInv (w, g (w, f)) = f := fun w f ↦ by
    have hsrc := hliftΦ_src (w, f)
    have hproj : (eA (liftΦ.val (w, f))).1 = att w.val := by
      rw [eA.coe_fst hsrc]
      apply toTop_map_ι_injective A
      change iA (toTop.map p_A (liftΦ.val (w, f))) = iA (att w.val)
      rw [← hp_comm]
      dsimp only [jA]
      rw [liftΦ.property, hΦ_proj, hatt]
    have hsymm : eA.invFun (att w.val, g (w, f)) = liftΦ.val (w, f) := by
      have : (att w.val, g (w, f)) = eA (liftΦ.val (w, f)) := Prod.ext hproj.symm rfl
      rw [this]
      exact eA.toOpenPartialHomeomorph.left_inv hsrc
    have hpb_eq : pbEquiv.symm ⟨(jA (eA.invFun (att w.val, g (w, f))),
        ⦋m + 1⦌.toTopHomeo.symm w.val.val), heA_symm_proj w (g (w, f))⟩ = H_σ (f, w.val.val) := by
      apply pbEquiv.injective
      rw [pbEquiv.apply_symm_apply]
      apply Subtype.ext
      ext1
      · change jA (eA.invFun (att w.val, g (w, f))) = Φ (f, w.val.val)
        rw [hsymm]
        exact liftΦ.property (w, f)
      · exact ⦋m + 1⦌.toTopHomeo.injective (by
          rw [Homeomorph.apply_symm_apply]; exact (hH_snd (f, w.val.val)).symm)
    change (H_σ.symm _).1 = f
    rw [hpb_eq, H_σ.symm_apply_apply]
  have hg_right : ∀ (w : Vb) (f' : |F|), g (w, gInv (w, f')) = f' := fun w f' ↦ by
    have hlift_eq : liftΦ.val (w, gInv (w, f')) = eA.invFun (att w.val, f') := by
      apply toTop_map_ι_injective M_A
      exact (liftΦ.property (w, gInv (w, f'))).trans (hgInv_Φ w f')
    change (eA (liftΦ.val (w, gInv (w, f')))).2 = f'
    rw [hlift_eq]
    exact congrArg Prod.snd (eA.apply_symm_apply' (x := f') w.property)
  -- Continuity of `gInv : Vb × |F| → |F|` via `continuous_prod_toTop_iff` + finite subcomplex
  have ht2S : T2Space (StdSimplex ℝ (Fin (m + 2))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).t2Space
  have hlcS : LocallyCompactSpace (StdSimplex ℝ (Fin (m + 2))) :=
    @locallyCompactSpace_of_compact_t2 _ _ inferInstance ht2S
  have hlcBdry : LocallyCompactSpace (simplexBdry m) :=
    @IsClosed.locallyCompactSpace _ _ hlcS _ (isClosed_simplexBdry m)
  have hlcVb : LocallyCompactSpace Vb :=
    @IsOpen.locallyCompactSpace _ _ hlcBdry _ hVb_open
  have hgInv_cont : Continuous gInv := by
    rw [@continuous_prod_toTop_iff F Vb |F| _ hlcVb _ gInv]
    intro n x
    rw [continuous_iff_continuousAt]
    rintro ⟨w₀, u₀⟩
    obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds w₀
    let ψ : K × StdSimplex ℝ (Fin (n + 1)) → |M| :=
      fun q ↦ jA (eA.invFun (att q.1.val.val, toTopObjMk x q.2))
    have hψ_cont : Continuous ψ := by
      refine (toTop.map M_A.ι).hom.continuous.comp
        (eA.continuousOn_invFun.comp_continuous ?_ fun q ↦ by
          rw [eA.target_eq]; exact ⟨q.1.val.property, trivial⟩)
      exact (att.continuous.comp (continuous_subtypeVal.comp
        (continuous_subtypeVal.comp continuous_fst))).prodMk
        ((continuous_toTopObjMk x).comp continuous_snd)
    have hK_comp : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have hrange_comp : IsCompact (Set.range ψ) := isCompact_range hψ_cont
    obtain ⟨M₀, hM₀_fin, hM₀_sub⟩ := exists_finite_subcomplex_of_isCompact M hrange_comp
    let liftψ := liftIntoSubcomplex M₀ ψ hψ_cont (fun q ↦ hM₀_sub ⟨q, rfl⟩)
    have : (M₀ : SSet.{u}).Finite := @finite_of_finite_nonDegenerate M₀ hM₀_fin
    have : T2Space |M₀| := @t2Space_toTop_of_finite M₀ hM₀_fin
    have hfinΔ : Finite (Σ k : ℕ, (Δ[m + 1] : SSet.{u}).nonDegenerate k) :=
      finite_nonDegenerate_stdSimplex (m + 1)
    have : (Δ[m + 1] : SSet.{u}).Finite := @finite_of_finite_nonDegenerate Δ[m + 1] hfinΔ
    have : T2Space |Δ[m + 1]| := @t2Space_toTop_of_finite Δ[m + 1] hfinΔ
    have : CompactSpace |pullback (M₀.ι ≫ p) σHom| :=
      compactSpace_toTop_of_finite (pullback (M₀.ι ≫ p) σHom)
    let ePB₀ : |pullback (M₀.ι ≫ p) σHom| ≃
        { r : |M₀| × |Δ[m + 1]| // toTop.map (M₀.ι ≫ p) r.1 = toTop.map σHom r.2 } :=
      Equiv.ofBijective _ (toTop_pullback_bijective (M₀.ι ≫ p) σHom)
    let hpb₀ : |pullback (M₀.ι ≫ p) σHom| ≃ₜ
        { r : |M₀| × |Δ[m + 1]| // toTop.map (M₀.ι ≫ p) r.1 = toTop.map σHom r.2 } :=
      Continuous.homeoOfEquivCompactToT2 (f := ePB₀) (Continuous.subtype_mk
        ((toTop.map (pullback.fst (M₀.ι ≫ p) σHom)).hom.continuous.prodMk
          (toTop.map (pullback.snd (M₀.ι ≫ p) σHom)).hom.continuous) _)
    let pbMap : pullback (M₀.ι ≫ p) σHom ⟶ pullback p σHom :=
      pullback.map (M₀.ι ≫ p) σHom p σHom M₀.ι (𝟙 Δ[m + 1]) (𝟙 B) (by simp) (by simp)
    let locMap : K × StdSimplex ℝ (Fin (n + 1)) → |F| := fun q ↦
      (H_σ.symm (toTop.map pbMap (hpb₀.symm ⟨(liftψ.val q, ⦋m +
          1⦌.toTopHomeo.symm q.1.val.val.val), by
        change toTop.map (M₀.ι ≫ p) (liftψ.val q) = _
        rw [Functor.map_comp, ConcreteCategory.comp_apply, liftψ.property]
        exact heA_symm_proj q.1.val (toTopObjMk x q.2)⟩))).1
    have hloc_cont : Continuous locMap := by
      refine continuous_fst.comp (H_σ.symm.continuous.comp
        ((toTop.map pbMap).hom.continuous.comp (hpb₀.symm.continuous.comp ?_)))
      exact (liftψ.val.continuous.prodMk (⦋m + 1⦌.toTopHomeo.symm.continuous.comp
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp
          (continuous_subtypeVal.comp continuous_fst))))).subtype_mk _
    have hloc_eq : ∀ q : K × StdSimplex ℝ (Fin (n + 1)),
        locMap q = gInv (q.1.val, toTopObjMk x q.2) := by
      intro q
      dsimp only [locMap, gInv]
      congr 2
      apply pbEquiv.injective
      rw [pbEquiv.apply_symm_apply]
      set q₀ := hpb₀.symm ⟨(liftψ.val q, ⦋m + 1⦌.toTopHomeo.symm q.1.val.val.val), by
        change toTop.map (M₀.ι ≫ p) (liftψ.val q) = _
        rw [Functor.map_comp, ConcreteCategory.comp_apply, liftψ.property]
        exact heA_symm_proj q.1.val (toTopObjMk x q.2)⟩
      have hq₀ := hpb₀.apply_symm_apply ⟨(liftψ.val q, ⦋m + 1⦌.toTopHomeo.symm q.1.val.val.val), by
        change toTop.map (M₀.ι ≫ p) (liftψ.val q) = _
        rw [Functor.map_comp, ConcreteCategory.comp_apply, liftψ.property]
        exact heA_symm_proj q.1.val (toTopObjMk x q.2)⟩
      have hq₀_fst : toTop.map (pullback.fst (M₀.ι ≫ p) σHom) q₀ = liftψ.val q :=
        congrArg (fun r : { r : |M₀| × |Δ[m + 1]| // _ } ↦ r.val.1) hq₀
      have hq₀_snd : toTop.map (pullback.snd (M₀.ι ≫ p) σHom) q₀ =
          ⦋m + 1⦌.toTopHomeo.symm q.1.val.val.val :=
        congrArg (fun r : { r : |M₀| × |Δ[m + 1]| // _ } ↦ r.val.2) hq₀
      apply Subtype.ext
      ext1
      · change toTop.map (pullback.fst p σHom) (toTop.map pbMap q₀) = _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, pullback.lift_fst,
          Functor.map_comp, ConcreteCategory.comp_apply, hq₀_fst, liftψ.property]
      · change toTop.map (pullback.snd p σHom) (toTop.map pbMap q₀) = _
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, pullback.lift_snd,
          Category.comp_id, hq₀_snd]
    have hcontOn : ContinuousOn (fun p : Vb × StdSimplex ℝ (Fin (n + 1)) ↦
        gInv (p.1, toTopObjMk x p.2)) (K ×ˢ Set.univ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let eK : (K ×ˢ Set.univ : Set (Vb × StdSimplex ℝ (Fin (n + 1)))) ≃ₜ
          K × StdSimplex ℝ (Fin (n + 1)) :=
        { toFun := fun q ↦ (⟨q.val.1, q.property.1⟩, q.val.2)
          invFun := fun q ↦ ⟨(q.1.val, q.2), q.1.property, trivial⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
            (continuous_snd.comp continuous_subtypeVal)
          continuous_invFun :=
            ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).subtype_mk _ }
      have hfun : Set.domRestrict (K ×ˢ Set.univ) (fun p : Vb × StdSimplex ℝ (Fin (n + 1)) ↦
          gInv (p.1, toTopObjMk x p.2)) = locMap ∘ eK := by
        funext q
        exact (hloc_eq (eK q)).symm
      rw [hfun]
      exact hloc_cont.comp eK.continuous
    exact hcontOn.continuousAt (prod_mem_nhds hKnhds Filter.univ_mem)
  -- Retract `w ∈ V` to `Vb`
  let rV : V → Vb := fun w ↦ ⟨r ⟨w.val, w.property.choose⟩, w.property.choose_spec⟩
  have hrV_cont : Continuous rV :=
    Continuous.subtype_mk
      ((continuous_simplexRadialRetract m).comp (continuous_subtypeVal.subtype_mk _)) _
  have hrV_bdry : ∀ (w : V) (hwb : w.val ∈ simplexBdry m),
      rV w = ⟨⟨w.val, hwb⟩, (hV_bdry ⟨w.val, hwb⟩).1 w.property⟩ :=
    fun w hwb ↦ Subtype.ext (Subtype.ext
        (simplexRadialRetract_eq_self m ⟨w.val, w.property.choose⟩ hwb))
  -- Forward and inverse maps between `|p| ⁻¹' U` and `U × |F|`
  let toF : ((toTop.map p) ⁻¹' U : Set |M|) → |F| := fun x ↦
    if hx : x.val ∈ Set.range jA then
      (eA (Classical.choose hx)).2
    else
      let hbx : toTop.map p x.val ∉ Set.range iA := fun hr ↦
        hx ((toTop_preimage_subcomplex_eq_range p A).symm ▸ hr)
      let w0 : StdSimplex ℝ (Fin (m + 2)) :=
        Classical.choose (P.exists_unique_of_notMem_range hbx).exists
      have hw0_eq : toTopObjMk P.simplex.val w0 = toTop.map p x.val :=
        Classical.choose_spec (P.exists_unique_of_notMem_range hbx).exists
      have hw0_V : w0 ∈ V := by rw [← hU_pre_σ, Set.mem_preimage, hw0_eq]; exact x.property
      have hσ_eq : toTop.map p x.val = toTop.map σHom (⦋m + 1⦌.toTopHomeo.symm w0) := by
        rw [← hw0_eq, toTop_map_yonedaEquiv_symm_toTopHomeo_symm]
      let f0 : |F| := (H_σ.symm (pbEquiv.symm ⟨(x.val, ⦋m + 1⦌.toTopHomeo.symm w0), hσ_eq⟩)).1
      g (rV ⟨w0, hw0_V⟩, f0)
  let toMap : ((toTop.map p) ⁻¹' U : Set |M|) → U × |F| := fun x ↦
    (⟨toTop.map p x.val, x.property⟩, toF x)
  have htoF_A : ∀ (mA : |M_A|) (hmA : mA ∈ eA.source),
      toF ⟨jA mA, by
        change toTop.map p (jA mA) ∈ U
        rw [hp_comm]
        exact Or.inl ⟨toTop.map p_A mA, eA.mem_source.1 hmA, rfl⟩⟩ = (eA mA).2 := by
    intro mA hmA
    have hmem : jA mA ∈ Set.range jA := ⟨mA, rfl⟩
    simp only [toF, hmem, ↓reduceDIte]
    congr 2
    exact toTop_map_ι_injective M_A (Classical.choose_spec hmem)
  have htoF_Φ : ∀ (f : |F|) (w : V),
      toF ⟨Φ (f, w.val), by
        change toTop.map p (Φ (f, w.val)) ∈ U
        rw [hΦ_proj]; exact Or.inr ⟨w.val, w.property, rfl⟩⟩ = g (rV w, f) := by
    intro f w
    by_cases hmem : Φ (f, w.val) ∈ Set.range jA
    · have hwb : w.val ∈ simplexBdry m := by
        rw [← toTop_preimage_subcomplex_eq_range p A] at hmem
        change toTop.map p (Φ (f, w.val)) ∈ Set.range iA at hmem
        rw [hΦ_proj] at hmem
        exact (P.toTopObjMk_simplex_mem_range_iff_succ w.val).1 hmem
      rw [hrV_bdry w hwb]
      simp only [toF, hmem, ↓reduceDIte]
      change (eA (Classical.choose hmem)).2 =
        (eA (liftΦ.val (⟨⟨w.val, hwb⟩, (hV_bdry ⟨w.val, hwb⟩).1 w.property⟩, f))).2
      congr 2
      apply toTop_map_ι_injective M_A
      exact (Classical.choose_spec hmem).trans
        (liftΦ.property (⟨⟨w.val, hwb⟩, (hV_bdry ⟨w.val, hwb⟩).1 w.property⟩, f)).symm
    · simp only [toF, hmem, ↓reduceDIte]
      have hbx : toTop.map p (Φ (f, w.val)) ∉ Set.range iA := fun hr ↦
        hmem ((toTop_preimage_subcomplex_eq_range p A).symm ▸ hr)
      have hw0 : Classical.choose (P.exists_unique_of_notMem_range hbx).exists = w.val :=
        (P.exists_unique_of_notMem_range hbx).unique
          (Classical.choose_spec (P.exists_unique_of_notMem_range hbx).exists)
          (hΦ_proj (f, w.val)).symm
      have hpb_eq : pbEquiv.symm ⟨(Φ (f, w.val), ⦋m + 1⦌.toTopHomeo.symm w.val), by
          rw [hΦ_proj, toTop_map_yonedaEquiv_symm_toTopHomeo_symm]⟩ = H_σ (f, w.val) := by
        apply pbEquiv.injective
        rw [pbEquiv.apply_symm_apply]
        apply Subtype.ext
        ext1
        · rfl
        · exact ⦋m + 1⦌.toTopHomeo.injective (by
            rw [Homeomorph.apply_symm_apply]; exact (hH_snd (f, w.val)).symm)
      congr 1
      ext1
      · exact congrArg rV (Subtype.ext hw0)
      · change (H_σ.symm _).1 = f
        have h1 : pbEquiv.symm ⟨(Φ (f, w.val), ⦋m + 1⦌.toTopHomeo.symm
            (Classical.choose (P.exists_unique_of_notMem_range hbx).exists)),
              (hΦ_proj (f, w.val)).trans
                ((toTop_map_yonedaEquiv_symm_toTopHomeo_symm _ _).symm.trans
                  (congrArg (fun u ↦ toTop.map σHom (⦋m + 1⦌.toTopHomeo.symm u)) hw0.symm))⟩ =
            H_σ (f, w.val) := by
          rw [← hpb_eq]
          congr 1
          exact Subtype.ext (Prod.ext rfl (congrArg ⦋m + 1⦌.toTopHomeo.symm hw0))
        rw [h1, H_σ.symm_apply_apply]
  let invVal : U × |F| → |M| := fun q ↦
    if hq : q.1.val ∈ Set.range iA then
      jA (eA.invFun (Classical.choose hq, q.2))
    else
      let w0 : StdSimplex ℝ (Fin (m + 2)) :=
        Classical.choose (P.exists_unique_of_notMem_range hq).exists
      have hw0_eq : toTopObjMk P.simplex.val w0 = q.1.val :=
        Classical.choose_spec (P.exists_unique_of_notMem_range hq).exists
      have hw0_V : w0 ∈ V := by rw [← hU_pre_σ, Set.mem_preimage, hw0_eq]; exact q.1.property
      Φ (gInv (rV ⟨w0, hw0_V⟩, q.2), w0)
  have hinvVal_proj : ∀ q : U × |F|, toTop.map p (invVal q) = q.1.val := by
    intro q
    by_cases hq : q.1.val ∈ Set.range iA
    · simp only [invVal, hq, ↓reduceDIte]
      have ha_mem : Classical.choose hq ∈ eA.baseSet := by
        rw [← hU_pre_A, Set.mem_preimage, Classical.choose_spec hq]
        exact q.1.property
      rw [hp_comm]
      have hproj : toTop.map p_A (eA.invFun (Classical.choose hq, q.2)) = Classical.choose hq :=
        eA.proj_symm_apply' (x := q.2) ha_mem
      rw [hproj, Classical.choose_spec hq]
    · simp only [invVal, hq, ↓reduceDIte, hΦ_proj]
      exact Classical.choose_spec (P.exists_unique_of_notMem_range hq).exists
  have hinvVal_A : ∀ (a' : |A|) (ha' : a' ∈ eA.baseSet) (f' : |F|),
      invVal (⟨iA a', Or.inl ⟨a', ha', rfl⟩⟩, f') = jA (eA.invFun (a', f')) := by
    intro a' ha' f'
    have hq : iA a' ∈ Set.range iA := ⟨a', rfl⟩
    simp only [invVal, hq, ↓reduceDIte]
    have hch : Classical.choose hq = a' := toTop_map_ι_injective A (Classical.choose_spec hq)
    rw [hch]
  have hinvVal_V : ∀ (w : V) (f' : |F|),
      invVal (⟨toTopObjMk P.simplex.val w.val, Or.inr ⟨w.val, w.property, rfl⟩⟩, f') =
        Φ (gInv (rV w, f'), w.val) := by
    intro w f'
    by_cases hq : toTopObjMk P.simplex.val w.val ∈ Set.range iA
    · have hwb : w.val ∈ simplexBdry m := (P.toTopObjMk_simplex_mem_range_iff_succ w.val).1 hq
      rw [hrV_bdry w hwb, hgInv_Φ]
      simp only [invVal, hq, ↓reduceDIte]
      have hch : Classical.choose hq = att ⟨w.val, hwb⟩ :=
        toTop_map_ι_injective A ((Classical.choose_spec hq).trans (hatt ⟨w.val, hwb⟩).symm)
      rw [hch]
    · simp only [invVal, hq, ↓reduceDIte]
      have hw0 : Classical.choose (P.exists_unique_of_notMem_range hq).exists = w.val :=
        (P.exists_unique_of_notMem_range hq).unique
          (Classical.choose_spec (P.exists_unique_of_notMem_range hq).exists) rfl
      refine congrArg Φ (Prod.ext ?_ hw0)
      exact congrArg (fun u ↦ gInv (rV u, f')) (Subtype.ext hw0)
  let invMap : U × |F| → ((toTop.map p) ⁻¹' U : Set |M|) := fun q ↦
    ⟨invVal q, by change toTop.map p (invVal q) ∈ U; rw [hinvVal_proj]; exact q.1.property⟩
  -- Left and right inverses
  have hleft : Function.LeftInverse invMap toMap := by
    intro x
    apply Subtype.ext
    by_cases hx : x.val ∈ Set.range jA
    · obtain ⟨mA, hmA⟩ := hx
      have hmA_src : mA ∈ eA.source := by
        rw [eA.source_eq, Set.mem_preimage, ← hU_pre_A, Set.mem_preimage, ← hp_comm, hmA]
        exact x.property
      have h1 : x = ⟨jA mA, by
          change toTop.map p (jA mA) ∈ U
          rw [hp_comm]; exact Or.inl ⟨toTop.map p_A mA, eA.mem_source.1 hmA_src, rfl⟩⟩ :=
        Subtype.ext hmA.symm
      rw [h1]
      change invVal (⟨toTop.map p (jA mA), _⟩, toF _) = jA mA
      rw [htoF_A mA hmA_src]
      have hbase : toTop.map p_A mA ∈ eA.baseSet := eA.mem_source.1 hmA_src
      have hpair : (⟨toTop.map p (jA mA), by
          rw [hp_comm]; exact Or.inl ⟨toTop.map p_A mA, hbase, rfl⟩⟩ : U) =
          ⟨iA (toTop.map p_A mA), Or.inl ⟨toTop.map p_A mA, hbase, rfl⟩⟩ :=
        Subtype.ext (hp_comm mA)
      rw [hpair, hinvVal_A (toTop.map p_A mA) hbase (eA mA).2]
      congr 1
      have hfst := eA.coe_fst hmA_src
      have : (toTop.map p_A mA, (eA mA).2) = eA mA := Prod.ext hfst.symm rfl
      rw [this]
      exact eA.toOpenPartialHomeomorph.left_inv hmA_src
    · have hbx : toTop.map p x.val ∉ Set.range iA := fun hr ↦
        hx ((toTop_preimage_subcomplex_eq_range p A).symm ▸ hr)
      obtain ⟨w, hw⟩ := (P.exists_unique_of_notMem_range hbx).exists
      have hw_V : w ∈ V := by rw [← hU_pre_σ, Set.mem_preimage, hw]; exact x.property
      have hσ_eq : toTop.map p x.val = toTop.map σHom (⦋m + 1⦌.toTopHomeo.symm w) := by
        rw [← hw, toTop_map_yonedaEquiv_symm_toTopHomeo_symm]
      set pb := pbEquiv.symm ⟨(x.val, ⦋m + 1⦌.toTopHomeo.symm w), hσ_eq⟩
      have hpb := pbEquiv.apply_symm_apply ⟨(x.val, ⦋m + 1⦌.toTopHomeo.symm w), hσ_eq⟩
      have hfst : toTop.map (pullback.fst p σHom) pb = x.val :=
        congrArg (fun r : { r : |M| × |Δ[m + 1]| // _ } ↦ r.val.1) hpb
      have hsnd : toTop.map (pullback.snd p σHom) pb = ⦋m + 1⦌.toTopHomeo.symm w :=
        congrArg (fun r : { r : |M| × |Δ[m + 1]| // _ } ↦ r.val.2) hpb
      have hq2 : (H_σ.symm pb).2 = w := by
        have := hH_snd (H_σ.symm pb)
        rw [H_σ.apply_symm_apply, hsnd, Homeomorph.apply_symm_apply] at this
        exact this.symm
      have hxΦ : Φ ((H_σ.symm pb).1, w) = x.val := by
        change toTop.map (pullback.fst p σHom) (H_σ ((H_σ.symm pb).1, w)) = x.val
        rw [← hq2, Prod.mk.eta, H_σ.apply_symm_apply, hfst]
      have h1 : x = ⟨Φ ((H_σ.symm pb).1, w), by
          change toTop.map p (Φ ((H_σ.symm pb).1, w)) ∈ U
          rw [hΦ_proj]; exact Or.inr ⟨w, hw_V, rfl⟩⟩ := Subtype.ext hxΦ.symm
      rw [h1]
      change invVal (⟨toTop.map p (Φ ((H_σ.symm pb).1, w)), _⟩, toF _) = _
      rw [htoF_Φ (H_σ.symm pb).1 ⟨w, hw_V⟩]
      have hpair : (⟨toTop.map p (Φ ((H_σ.symm pb).1, w)), by
          rw [hΦ_proj]; exact Or.inr ⟨w, hw_V, rfl⟩⟩ : U) =
          ⟨toTopObjMk P.simplex.val w, Or.inr ⟨w, hw_V, rfl⟩⟩ := Subtype.ext (hΦ_proj _)
      rw [hpair, hinvVal_V ⟨w, hw_V⟩ _, hg_left]
  have hright : Function.RightInverse invMap toMap := by
    rintro ⟨u, f'⟩
    ext1
    · exact Subtype.ext (hinvVal_proj (u, f'))
    · rcases u with ⟨b, hb⟩
      rcases hb with ⟨a', ha', rfl⟩ | ⟨w, hw, rfl⟩
      · have h1 : invMap (⟨iA a', Or.inl ⟨a', ha', rfl⟩⟩, f') =
            ⟨jA (eA.invFun (a', f')), by
              change toTop.map p (jA (eA.invFun (a', f'))) ∈ U
              rw [hp_comm]
              have hsrc : eA.invFun (a', f') ∈ eA.source :=
                eA.map_target (by rw [eA.target_eq]; exact ⟨ha', trivial⟩)
              exact Or.inl ⟨toTop.map p_A (eA.invFun (a', f')), eA.mem_source.1 hsrc, rfl⟩⟩ :=
          Subtype.ext (hinvVal_A a' ha' f')
        change toF (invMap (⟨iA a', Or.inl ⟨a', ha', rfl⟩⟩, f')) = f'
        rw [h1, htoF_A (eA.invFun (a', f'))
          (eA.map_target (by rw [eA.target_eq]; exact ⟨ha', trivial⟩))]
        exact congrArg Prod.snd (eA.apply_symm_apply' (x := f') ha')
      · have h1 : invMap (⟨toTopObjMk P.simplex.val w, Or.inr ⟨w, hw, rfl⟩⟩, f') =
            ⟨Φ (gInv (rV ⟨w, hw⟩, f'), w), by
              change toTop.map p (Φ (gInv (rV ⟨w, hw⟩, f'), w)) ∈ U
              rw [hΦ_proj]; exact Or.inr ⟨w, hw, rfl⟩⟩ :=
          Subtype.ext (hinvVal_V ⟨w, hw⟩ f')
        change toF (invMap (⟨toTopObjMk P.simplex.val w, Or.inr ⟨w, hw, rfl⟩⟩, f')) = f'
        rw [h1, htoF_Φ (gInv (rV ⟨w, hw⟩, f')) ⟨w, hw⟩, hg_right]
  -- Continuity of `toMap` via `P.isClosed_total_iff_peel`
  have hto_cont : Continuous toMap := by
    let toExt : |M| → |B| × |F| := fun x ↦
      if hx : x ∈ (toTop.map p) ⁻¹' U then (toTop.map p x, toF ⟨x, hx⟩) else (iA a, hF.some)
    suffices hOn : ContinuousOn toExt ((toTop.map p) ⁻¹' U) by
      have hdom := continuousOn_iff_continuous_domRestrict.1 hOn
      have hdom_eq : Set.domRestrict ((toTop.map p) ⁻¹' U) toExt =
          fun x : ((toTop.map p) ⁻¹' U : Set |M|) ↦ ((toMap x).1.val, (toMap x).2) := by
        funext x; exact dite_eq_left x.property
      rw [hdom_eq] at hdom
      exact (continuous_fst.comp hdom).subtype_mk _ |>.prodMk (continuous_snd.comp hdom)
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
    intro K hK
    let S : Set |M| := (toExt ⁻¹' K ∩ (toTop.map p) ⁻¹' U) ∪ ((toTop.map p) ⁻¹' U)ᶜ
    have hS_closed : IsClosed S := by
      rw [P.isClosed_total_iff_peel p]
      refine ⟨?_, ?_⟩
      · let fA : |M_A| → |B| × |F| := fun mA ↦ (iA (eA mA).1, (eA mA).2)
        have hfA_on : ContinuousOn fA eA.source :=
          ((toTop.map A.ι).hom.continuous.comp_continuousOn
            (continuous_fst.comp_continuousOn eA.continuousOn_toFun)).prodMk
            (continuous_snd.comp_continuousOn eA.continuousOn_toFun)
        have hpreA : jA ⁻¹' S = (fA ⁻¹' K ∩ eA.source) ∪ eA.sourceᶜ := by
          ext mA
          simp only [Set.mem_preimage, S, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
          have hsrc_iff : jA mA ∈ (toTop.map p) ⁻¹' U ↔ mA ∈ eA.source := by
            rw [Set.mem_preimage, hp_comm, eA.source_eq, Set.mem_preimage, ← hU_pre_A,
              Set.mem_preimage]
          by_cases hmA : mA ∈ eA.source
          · have hjm : jA mA ∈ (toTop.map p) ⁻¹' U := hsrc_iff.2 hmA
            have heq : toExt (jA mA) = fA mA := by
              simp only [toExt, hjm, ↓reduceDIte, fA]
              ext1
              · rw [hp_comm, eA.coe_fst hmA]
              · exact htoF_A mA hmA
            have hjm' : toTop.map p (jA mA) ∈ U := hjm
            simp [hmA, hjm', heq]
          · have hnjm : toTop.map p (jA mA) ∉ U := fun h ↦ hmA (hsrc_iff.1 h)
            simp [hmA, hnjm]
        rw [hpreA]
        exact isClosed_union_compl_of_continuousOn eA.open_source hfA_on hK
      · rw [← H_σ.isClosed_preimage]
        change IsClosed (Φ ⁻¹' S)
        let fσ : |F| × StdSimplex ℝ (Fin (m + 2)) → |B| × |F| := fun q ↦
          if hq : q.2 ∈ V then (toTopObjMk P.simplex.val q.2, g (rV ⟨q.2, hq⟩, q.1))
          else (iA a, hF.some)
        have hfσ_on : ContinuousOn fσ (Set.univ ×ˢ V) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hfun : Set.domRestrict (Set.univ ×ˢ V) fσ =
              fun q : (Set.univ ×ˢ V : Set (|F| × StdSimplex ℝ (Fin (m + 2)))) ↦
                (toTopObjMk P.simplex.val q.val.2, g (rV ⟨q.val.2, q.property.2⟩, q.val.1)) := by
            funext q; exact dite_eq_left q.property.2
          rw [hfun]
          exact ((continuous_toTopObjMk P.simplex.val).comp
            (continuous_snd.comp continuous_subtypeVal)).prodMk
            (hg_cont.comp ((hrV_cont.comp
              ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)).prodMk
              (continuous_fst.comp continuous_subtypeVal)))
        have hpreσ : Φ ⁻¹' S = (fσ ⁻¹' K ∩ (Set.univ ×ˢ V)) ∪ (Set.univ ×ˢ V)ᶜ := by
          ext q
          simp only [Set.mem_preimage, S, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
          have hV_iff : Φ q ∈ (toTop.map p) ⁻¹' U ↔ q ∈ Set.univ ×ˢ V := by
            simp only [Set.mem_preimage, hΦ_proj, Set.mem_prod, Set.mem_univ, true_and]
            rw [← hU_pre_σ, Set.mem_preimage]
          by_cases hqV : q.2 ∈ V
          · have hqprod : q ∈ Set.univ ×ˢ V := ⟨trivial, hqV⟩
            have hΦm : Φ q ∈ (toTop.map p) ⁻¹' U := hV_iff.2 hqprod
            have heq : toExt (Φ q) = fσ q := by
              simp only [toExt, hΦm, ↓reduceDIte, fσ, hqV]
              ext1
              · exact hΦ_proj q
              · exact htoF_Φ q.1 ⟨q.2, hqV⟩
            have hΦm' : toTop.map p (Φ q) ∈ U := hΦm
            simp [hqprod, hΦm', heq]
          · have hnqprod : q ∉ Set.univ ×ˢ V := fun h ↦ hqV h.2
            have hnΦm : toTop.map p (Φ q) ∉ U := fun h ↦ hnqprod (hV_iff.1 h)
            simp [hnqprod, hnΦm]
        rw [hpreσ]
        exact isClosed_union_compl_of_continuousOn (isOpen_univ.prod hV_open) hfσ_on hK
    rw [isClosed_induced_iff]
    refine ⟨S, hS_closed, ?_⟩
    ext x
    simp only [Set.mem_preimage, S, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    have hxU : toTop.map p x.val ∈ U := x.property
    simp [hxU]
  -- Continuity of `invMap` via `continuous_prod_toTop_iff` + compact-to-T2 closed surjection
  have hlcU : LocallyCompactSpace U := @IsOpen.locallyCompactSpace |B| _ hlcB U hU_open
  have hinv_cont : Continuous invMap := by
    refine Continuous.subtype_mk ?_ _
    rw [@continuous_prod_toTop_iff F U |M| _ hlcU _ invVal]
    intro n x
    let qMap : (|A| ⊕ StdSimplex ℝ (Fin (m + 2))) × StdSimplex ℝ (Fin (n + 1)) →
        |B| × StdSimplex ℝ (Fin (n + 1)) :=
      fun p ↦ (Sum.elim iA (toTopObjMk P.simplex.val) p.1, p.2)
    have hq_cont : Continuous qMap :=
      ((toTop.map A.ι).hom.continuous.sumElim
        (continuous_toTopObjMk P.simplex.val)).prodMap continuous_id
    have hq_surj : Function.Surjective qMap := by
      rintro ⟨b, u⟩
      by_cases hb : b ∈ Set.range iA
      · obtain ⟨a', rfl⟩ := hb
        exact ⟨(Sum.inl a', u), rfl⟩
      · obtain ⟨w, hw⟩ := (P.exists_unique_of_notMem_range hb).exists
        exact ⟨(Sum.inr w, u), Prod.ext hw rfl⟩
    have ht2Δn : T2Space (StdSimplex ℝ (Fin (n + 1))) :=
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
    have hq_closed : IsClosedMap qMap := hq_cont.isClosedMap
    rw [continuous_def]
    intro O hO
    let T : Set (|B| × StdSimplex ℝ (Fin (n + 1))) :=
      Set.ofPred fun p ↦ ∃ hp : p.1 ∈ U, invVal (⟨p.1, hp⟩, toTopObjMk x p.2) ∈ O
    suffices hT_open : IsOpen T by
      have hpre : (fun p : U × StdSimplex ℝ (Fin (n + 1)) ↦ (p.1.val, p.2)) ⁻¹' T =
          (fun p : U × StdSimplex ℝ (Fin (n + 1)) ↦ invVal (p.1, toTopObjMk x p.2)) ⁻¹' O := by
        ext p
        simp only [Set.mem_preimage, T, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨p.1.property, h⟩⟩
      rw [← hpre]
      exact hT_open.preimage ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
    rw [← isClosed_compl_iff]
    have hT_pre_open : IsOpen (qMap ⁻¹' T) := by
      let eSum : (|A| ⊕ StdSimplex ℝ (Fin (m + 2))) × StdSimplex ℝ (Fin (n + 1)) ≃ₜ
          (|A| × StdSimplex ℝ (Fin (n + 1))) ⊕
            (StdSimplex ℝ (Fin (m + 2)) × StdSimplex ℝ (Fin (n + 1))) :=
        Homeomorph.sumProdDistrib
      rw [← eSum.symm.isOpen_preimage, isOpen_sum_iff]
      constructor
      · have hL : (Sum.inl ⁻¹' (eSum.symm ⁻¹' (qMap ⁻¹' T))) =
            (eA.baseSet ×ˢ Set.univ) ∩
              (fun p : |A| × StdSimplex ℝ (Fin (n + 1)) ↦
                jA (eA.invFun (p.1, toTopObjMk x p.2))) ⁻¹' O := by
          ext ⟨a', u⟩
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
            T, Set.mem_ofPred_eq, eSum, Homeomorph.sumProdDistrib_symm_apply, qMap]
          constructor
          · rintro ⟨haU, hOmem⟩
            have ha' : a' ∈ eA.baseSet := by rwa [← hU_pre_A]
            refine ⟨ha', ?_⟩
            simpa [hinvVal_A a' ha' (toTopObjMk x u)] using hOmem
          · rintro ⟨ha', hOmem⟩
            refine ⟨Or.inl ⟨a', ha', rfl⟩, ?_⟩
            simpa [hinvVal_A a' ha' (toTopObjMk x u)] using hOmem
        rw [hL]
        have hcontL : ContinuousOn
            (fun p : |A| × StdSimplex ℝ (Fin (n + 1)) ↦ jA (eA.invFun (p.1, toTopObjMk x p.2)))
            (eA.baseSet ×ˢ Set.univ) :=
          (toTop.map M_A.ι).hom.continuous.comp_continuousOn
            (eA.continuousOn_invFun.comp
              (continuous_fst.prodMk ((continuous_toTopObjMk x).comp continuous_snd)).continuousOn
              (fun p hp ↦ by rw [eA.target_eq]; exact ⟨hp.1, trivial⟩))
        exact hcontL.isOpen_inter_preimage (eA.open_baseSet.prod isOpen_univ) hO
      · let fR : StdSimplex ℝ (Fin (m + 2)) × StdSimplex ℝ (Fin (n + 1)) → |M| := fun p ↦
          if hw : p.1 ∈ V then Φ (gInv (rV ⟨p.1, hw⟩, toTopObjMk x p.2), p.1)
          else jA (eA.invFun (a, hF.some))
        have hR : (Sum.inr ⁻¹' (eSum.symm ⁻¹' (qMap ⁻¹' T))) =
            (V ×ˢ Set.univ) ∩ fR ⁻¹' O := by
          ext ⟨w, u⟩
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
            T, Set.mem_ofPred_eq, eSum, Homeomorph.sumProdDistrib_symm_apply, qMap]
          constructor
          · rintro ⟨hwU, hOmem⟩
            have hwV : w ∈ V := by rwa [← hU_pre_σ]
            refine ⟨hwV, ?_⟩
            simp only [fR, hwV, ↓reduceDIte]
            simpa [hinvVal_V ⟨w, hwV⟩ (toTopObjMk x u)] using hOmem
          · rintro ⟨hwV, hOmem⟩
            simp only [fR, hwV, ↓reduceDIte] at hOmem
            refine ⟨Or.inr ⟨w, hwV, rfl⟩, ?_⟩
            simpa [hinvVal_V ⟨w, hwV⟩ (toTopObjMk x u)] using hOmem
        rw [hR]
        have hcontR : ContinuousOn fR (V ×ˢ Set.univ) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hfun : Set.domRestrict (V ×ˢ Set.univ) fR =
              fun p : (V ×ˢ Set.univ :
                  Set (StdSimplex ℝ (Fin (m + 2)) × StdSimplex ℝ (Fin (n + 1)))) ↦
                Φ (gInv (rV ⟨p.val.1, p.property.1⟩, toTopObjMk x p.val.2), p.val.1) := by
            funext p; exact dite_eq_left p.property.1
          rw [hfun]
          exact hΦ_cont.comp ((hgInv_cont.comp
            ((hrV_cont.comp ((continuous_fst.comp continuous_subtypeVal).subtype_mk _)).prodMk
              ((continuous_toTopObjMk x).comp
                (continuous_snd.comp continuous_subtypeVal)))).prodMk
            (continuous_fst.comp continuous_subtypeVal))
        exact hcontR.isOpen_inter_preimage (hV_open.prod isOpen_univ) hO
    have himg : qMap '' (qMap ⁻¹' Tᶜ) = Tᶜ := Set.image_preimage_eq Tᶜ hq_surj
    rw [← himg]
    exact hq_closed _ (by rw [Set.preimage_compl]; exact hT_pre_open.isClosed_compl)
  let e_tot : ((toTop.map p) ⁻¹' U : Set |M|) ≃ₜ U × |F| :=
    { toFun := toMap
      invFun := invMap
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hto_cont
      continuous_invFun := hinv_cont }
  have hmemU : iA a ∈ U := Or.inl ⟨a, ha, rfl⟩
  have hM_ne : Nonempty |M| := ⟨(e_tot.symm (⟨iA a, hmemU⟩, hF.some)).val⟩
  exact ⟨mkTrivialization (toTop.map p) (toTop.map p).hom.continuous hU_open e_tot
    (fun _ ↦ rfl) hM_ne ⟨iA a⟩ hF, hmemU⟩

/-- Every minimal Kan fibration over a finite simplicial set whose fibers are all isomorphic to
`F` realizes to a locally trivial bundle with fiber `|F|`. -/
theorem exists_trivialization_of_finite_minimalFibration {M B F : SSet.{u}} (p : M ⟶ B)
    [Finite (Σ n : ℕ, B.nonDegenerate n)] [IsMinimalFibration p]
    (hfib : ∀ b : B _⦋0⦌, Nonempty (F ≅ (fiber p b : SSet.{u}))) :
    ∀ z : |B|, ∃ e : Bundle.Trivialization |F| (toTop.map p), z ∈ e.baseSet := by
  by_cases hF : IsEmpty |F|
  · intro z
    have hM_empty : IsEmpty |M| := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨n, σ, w, hx⟩ := toTopObjMk_surjective M x
      let v : M _⦋0⦌ := M.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ
      let b : B _⦋0⦌ := p.app (op ⦋0⦌) v
      have hv_fib : v ∈ (fiber p b).obj (op ⦋0⦌) := by
        rw [mem_fiber_iff]
        have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
          ext i; simp [Fin.eq_zero]
        simp [this, b]
      obtain ⟨eF⟩ := hfib b
      exact hF.false (toTop.map eF.inv (toTopPoint (⟨v, hv_fib⟩ : (fiber p b : SSet.{u}) _⦋0⦌)))
    refine ⟨{
      toFun := fun x ↦ hM_empty.elim x
      invFun := fun q ↦ hF.elim q.2
      source := Set.univ
      target := Set.univ ×ˢ Set.univ
      map_source' := fun x _ ↦ hM_empty.elim x
      map_target' := fun q _ ↦ hF.elim q.2
      left_inv' := fun x _ ↦ hM_empty.elim x
      right_inv' := fun q _ ↦ hF.elim q.2
      open_source := isOpen_univ
      open_target := isOpen_univ.prod isOpen_univ
      continuousOn_toFun := fun x _ ↦ hM_empty.elim x
      continuousOn_invFun := fun q _ ↦ hF.elim q.2
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun x _ ↦ hM_empty.elim x }, trivial⟩
  · rw [not_isEmpty_iff] at hF
    suffices h : ∀ (k : ℕ) (M B : SSet.{u}) (p : M ⟶ B)
        [Finite (Σ n : ℕ, B.nonDegenerate n)] [IsMinimalFibration p],
        Nat.card (Σ n : ℕ, B.nonDegenerate n) = k →
        (∀ b : B _⦋0⦌, Nonempty (F ≅ (fiber p b : SSet.{u}))) →
        ∀ z : |B|, ∃ e : Bundle.Trivialization |F| (toTop.map p), z ∈ e.baseSet by
      exact h _ M B p rfl hfib
    intro k
    induction k with
    | zero =>
      intro M B p _ _ hcard _ z
      have hemp : IsEmpty (Σ n : ℕ, B.nonDegenerate n) := by
        by_contra hne
        rw [not_isEmpty_iff] at hne
        have hpos : 0 < Nat.card (Σ n : ℕ, B.nonDegenerate n) := Nat.card_pos
        omega
      exact hemp.elim ⟨(toTopNormalForm B z).1, (toTopNormalForm B z).2.1⟩
    | succ k ih =>
      intro M B p _ _ hcard hfibB z
      have hne : Nonempty (Σ n : ℕ, B.nonDegenerate n) := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        have h0 : Nat.card (Σ n : ℕ, B.nonDegenerate n) = 0 := Nat.card_eq_zero.2 (Or.inl hemp)
        omega
      rcases peelMaxCell B with ⟨d, P⟩
      let σHom : Δ[d] ⟶ B := yonedaEquiv.symm P.simplex.val
      obtain ⟨e_σ, he_σ⟩ := minimalFibration_iso_prod_stdSimplex_of_fiberIso p σHom (hfibB _).some
      let H_σ : |F| × StdSimplex ℝ (Fin (d + 1)) ≃ₜ |pullback p σHom| :=
        (toTopProdStdSimplexHomeo F d).symm.trans (TopCat.homeoOfIso (toTop.mapIso e_σ))
      have hH_snd : ∀ q, ⦋d⦌.toTopHomeo (toTop.map (pullback.snd p σHom) (H_σ q)) = q.2 := by
        intro q
        change ⦋d⦌.toTopHomeo (toTop.map (pullback.snd p σHom)
          (toTop.map e_σ.hom ((toTopProdStdSimplexHomeo F d).symm q))) = q.2
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, he_σ,
          ← toTopProdStdSimplexHomeo_snd]
        exact congrArg Prod.snd ((toTopProdStdSimplexHomeo F d).apply_symm_apply q)
      by_cases hz : z ∈ Set.range (toTop.map P.sub.ι)
      · obtain ⟨a, rfl⟩ := hz
        have hfinA : Finite (Σ n : ℕ, (P.sub : SSet.{u}).nonDegenerate n) :=
          P.finite_nonDegenerate_sub
        have hcardA : Nat.card (Σ n : ℕ, (P.sub : SSet.{u}).nonDegenerate n) = k := by
          have := P.natCard_sub_add_one; omega
        have hminA : IsMinimalFibration (P.sub.fromPreimage p) :=
          IsMinimalFibration.of_isPullback (isPullback_preimage_fromPreimage P.sub p)
        have hfibA : ∀ b : (P.sub : SSet.{u}) _⦋0⦌,
            Nonempty (F ≅ (fiber (P.sub.fromPreimage p) b : SSet.{u})) := fun b ↦
          ⟨(hfibB (P.sub.ι.app (op ⦋0⦌) b)).some ≪≫ (fiberPreimageIso P.sub p b).symm⟩
        obtain ⟨eA, ha⟩ := @ih (P.sub.preimage p) P.sub (P.sub.fromPreimage p) hfinA hminA
          hcardA hfibA a
        cases d with
        | zero =>
          let res := trivOfZeroCell p P eA ha hF
          exact ⟨res.val, res.property⟩
        | succ m =>
          let res := trivOfSuccCell p P eA ha hF H_σ hH_snd
          exact ⟨res.val, res.property⟩
      · let res := trivOfInteriorCell p P H_σ hH_snd hz hF
        exact ⟨res.val, res.property⟩

/-- The geometric realization of any minimal Kan fibration whose fibers are all isomorphic to a
fixed simplicial set `F` is a Serre fibration. -/
theorem serreFibrations_toTop_map_of_isMinimalFibration {M B F : SSet.{u}} (p : M ⟶ B)
    [IsMinimalFibration p]
    (hfib : ∀ b : B _⦋0⦌, Nonempty (F ≅ (fiber p b : SSet.{u}))) :
    TauCeti.TopCat.serreFibrations (toTop.map p) := by
  rw [TauCeti.TopCat.mem_serreFibrations_iff_cube]
  intro n f H hH
  have hcomp : IsCompact (Set.range H) := isCompact_range H.continuous
  obtain ⟨A, hAfin, hAsub⟩ := exists_finite_subcomplex_of_isCompact B hcomp
  let M_A := A.preimage p
  let p_A := A.fromPreimage p
  have hminA : IsMinimalFibration p_A :=
    IsMinimalFibration.of_isPullback (isPullback_preimage_fromPreimage A p)
  have hfibA : ∀ a : (A : SSet.{u}) _⦋0⦌, Nonempty (F ≅ (fiber p_A a : SSet.{u})) := fun a ↦
    ⟨(hfib (A.ι.app (op ⦋0⦌) a)).some ≪≫ (fiberPreimageIso A p a).symm⟩
  have hserreA : TauCeti.TopCat.serreFibrations (toTop.map p_A) :=
    TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization
      (@exists_trivialization_of_finite_minimalFibration M_A A F p_A hAfin hminA hfibA)
  have hhlpA := (TauCeti.TopCat.mem_serreFibrations_iff_cube.1 hserreA) n
  let HA := liftIntoSubcomplex A H H.continuous (fun x ↦ hAsub ⟨x, rfl⟩)
  let fA := liftIntoSubcomplex M_A f f.continuous (fun y ↦ by
    rw [← toTop_preimage_subcomplex_eq_range p A]
    change toTop.map p (f y) ∈ Set.range (toTop.map A.ι)
    rw [← hH y]
    exact hAsub ⟨(0, y), rfl⟩)
  have hcompat : ∀ y, HA.val (0, y) = toTop.map p_A (fA.val y) := fun y ↦ by
    apply toTop_map_ι_injective A
    rw [HA.property, hH y]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, A.fromPreimage_ι p,
      Functor.map_comp, ConcreteCategory.comp_apply, fA.property]
  obtain ⟨GA, hGA_proj, hGA_zero⟩ := hhlpA fA.val HA.val hcompat
  refine ⟨(toTop.map M_A.ι).hom.comp GA, funext fun x ↦ ?_, fun y ↦ ?_⟩
  · change toTop.map p (toTop.map M_A.ι (GA x)) = H x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← A.fromPreimage_ι p,
      Functor.map_comp, ConcreteCategory.comp_apply]
    have hx := congrFun hGA_proj x
    dsimp only [Function.comp_apply] at hx
    rw [hx, HA.property]
  · change toTop.map M_A.ι (GA (0, y)) = f y
    rw [hGA_zero y, fA.property]

end LocalTriviality

end SSet
