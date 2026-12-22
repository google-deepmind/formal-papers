module

public import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice

import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Parametrized
import TauCeti.AlgebraicTopology.SimplicialSet.Horn
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Groupoid
import TauCeti.CategoryTheory.Codiscrete

/-!
# Left Fibrations, Coslices of Quasicategories, and Joyal's Special Final Outer Horn Theorem

Building on the horn-reversal and opposite-duality foundation in
`PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Basic` and the upstream `TauCeti`
slice/coslice and outer-horn modules, this module develops additional opposite-duality results for
left fibrations, coslices of quasicategories, and special final outer horns:

1. **Left fibrations and coslices of quasicategories**: horn-lifting forms for left fibrations
   (`SSet.Edge.exists_compStruct_of_hasLiftingProperty_horn₂₀`,
   `SSet.Edge.exists_edge_of_hasLiftingProperty_horn₁₀`) and lifting equivalences with prescribed
   target (`SSet.LeftFibration.hasLift_of_isEquivalence`), together with the natural
   opposite-duality identification `SSet.coslice.opCosliceToSlice` and `SSet.slice.mapIso`.
2. **Sharpness and separating witnesses**: nontrivial witnesses on `Δ[1]` and `coherentIso`
   demonstrating non-vacuity and sharpness of the equivalence hypothesis in
   `SSet.Quasicategory.hornFilling_last` as well as strict separation between left and right
   fibrations.

## Main declarations

- `SSet.Edge.exists_compStruct_of_hasLiftingProperty_horn₂₀`,
  `SSet.Edge.exists_edge_of_hasLiftingProperty_horn₁₀`,
  `SSet.LeftFibration.hasLift_of_isEquivalence`: horn-lifting forms and target-prescribed lifting of
  equivalences along left fibrations.
- `SSet.join.yonedaEquiv_stdSimplexIso_inv_map_hom`: explicit vertex formula for `join.map`
  conjugated by `SSet.join.stdSimplexIso`.
- `SSet.slice.mapIso`, `SSet.coslice.opCosliceToSlice`, `SSet.coslice.isIso_opCosliceToSlice`,
  `SSet.coslice.opCosliceToSlice_map`, `SSet.coslice.hasLiftingProperty_horn_ι_π`,
  `SSet.coslice.quasicategory_iff`, `SSet.coslice.hasLiftingProperty_horn_ι_map`,
  `SSet.coslice.hasLift_of_isEquivalence`: natural opposite-duality identification of coslices with
  opposite slices, slice functoriality on isomorphisms, and lifting properties of coslices.
- `SSet.stdSimplex.nontrivial_obj_zero`, `SSet.coherentIso.nontrivial_obj_zero`,
  `SSet.stdSimplex.exists_horn₂₂_no_filler`, `SSet.coherentIso.hornFilling_last`,
  `SSet.coslice.not_rightFibration_π_const_one`, `SSet.slice.not_leftFibration_π_const_zero`:
  `[Nontrivial]` non-vacuity and separating witnesses on `Δ[1]` and `coherentIso`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

/-! ### Left fibrations and coslices of quasicategories -/

namespace Edge

variable {X Y : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌}

/-- If `q : X ⟶ Y` has the right lifting property with respect to `Λ[2, 0] ⟶ Δ[2]`, edges
`e₀₁ : x₀ ⟶ x₁` and `e₀₂ : x₀ ⟶ x₂` of `X` lying over the faces `δ 2 s` and `δ 1 s` of a
`2`-simplex `s` of `Y` extend to a composition structure `e₀₁ ≫ e₁₂ = e₀₂` whose remaining face
`e₁₂ : x₁ ⟶ x₂` lies over `δ 0 s`. -/
lemma exists_compStruct_of_hasLiftingProperty_horn₂₀ (q : X ⟶ Y)
    [HasLiftingProperty Λ[2, 0].ι q] (e₀₁ : Edge x₀ x₁) (e₀₂ : Edge x₀ x₂) (s : Y _⦋2⦌)
    (h₂ : Y.δ 2 s = q.app _ e₀₁.edge) (h₁ : Y.δ 1 s = q.app _ e₀₂.edge) :
    ∃ e₁₂ : Edge x₁ x₂, Nonempty (CompStruct e₀₁ e₁₂ e₀₂) ∧ q.app _ e₁₂.edge = Y.δ 0 s := by
  have : HasLiftingProperty Λ[2, 2].ι (opFunctor.map q) :=
    (hasLiftingProperty_horn_ι_opFunctor_map_iff q (2 : Fin 3)).2 ‹_›
  obtain ⟨e', ⟨c'⟩, he'⟩ := exists_compStruct_of_hasLiftingProperty_horn₂₂ (opFunctor.map q)
    (Edge.opEquiv e₀₁) (Edge.opEquiv e₀₂) (Y.opObjEquiv.symm s)
    (by simp [opFunctor_map, h₂]) (by simp [opFunctor_map, h₁])
  refine ⟨Edge.opEquiv.symm e', ⟨CompStruct.opEquiv.symm
    (c'.ofEq (congrArg Edge.edge (Edge.opEquiv.apply_symm_apply e')).symm rfl rfl)⟩, ?_⟩
  have hedge : (Edge.opEquiv.symm e').edge = X.opObjEquiv e'.edge :=
    X.opObjEquiv.symm.injective <| by
      rw [Equiv.symm_apply_apply, ← Edge.opEquiv_edge, Edge.opEquiv.apply_symm_apply]
  apply Y.opObjEquiv.symm.injective
  simpa [hedge, opFunctor_map, op_δ] using he'

/-- If `q : X ⟶ Y` has the right lifting property with respect to `Λ[1, 0] ⟶ Δ[1]`, every edge of
`Y` starting at the image of a vertex `x` of `X` lifts to an edge of `X` starting at `x`. -/
lemma exists_edge_of_hasLiftingProperty_horn₁₀ (q : X ⟶ Y) [HasLiftingProperty Λ[1, 0].ι q]
    (x : X _⦋0⦌) (f : Y _⦋1⦌) (hf : Y.δ 1 f = q.app _ x) :
    ∃ g : X _⦋1⦌, X.δ 1 g = x ∧ q.app _ g = f := by
  have : HasLiftingProperty Λ[1, 1].ι (opFunctor.map q) :=
    (hasLiftingProperty_horn_ι_opFunctor_map_iff q (1 : Fin 2)).2 ‹_›
  obtain ⟨g', hg'₀, hg'q⟩ := exists_edge_of_hasLiftingProperty_horn₁₁ (opFunctor.map q)
    (X.opObjEquiv.symm x) (Y.opObjEquiv.symm f)
    (by rw [op_δ, opFunctor_map, Equiv.apply_symm_apply]; exact congrArg Y.opObjEquiv.symm hf)
  refine ⟨X.opObjEquiv g', ?_, ?_⟩
  · apply X.opObjEquiv.symm.injective
    simpa [op_δ] using hg'₀
  · apply Y.opObjEquiv.symm.injective
    simpa [opFunctor_map] using hg'q

end Edge

/-- **Left fibrations lift equivalences with prescribed target**: for a left fibration `q : X ⟶ Y`,
every commutative square from `Λ[1, 1] ⟶ Δ[1]` to `q` whose bottom edge is an equivalence in `Y`
admits a lift. -/
theorem LeftFibration.hasLift_of_isEquivalence {X Y : SSet.{u}} (q : X ⟶ Y) [LeftFibration q]
    {t : (Λ[1, 1] : SSet) ⟶ X} {b : Δ[1] ⟶ Y} (sq : CommSq t Λ[1, 1].ι q b)
    (hb : (Edge.mk' (yonedaEquiv b)).IsEquivalence) : sq.HasLift := by
  let t' : (Λ[1, 0] : SSet) ⟶ X.op := (horn.opIsoLast 1).inv ≫ opFunctor.map t
  let b' : Δ[1] ⟶ Y.op := (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map b
  have sq' : CommSq t' Λ[1, 0].ι (opFunctor.map q) b' := ⟨by
    dsimp [t', b']
    rw [Category.assoc, ← opFunctor.map_comp, sq.w, opFunctor.map_comp]
    exact horn.opIsoLast_inv_opFunctor_map_ι_assoc 1 (opFunctor.map b)⟩
  have hb' : (Edge.mk' (yonedaEquiv b')).IsEquivalence := by
    have hye : yonedaEquiv b' = Y.opObjEquiv.symm (yonedaEquiv b) := by
      have hb_eq : b = yonedaEquiv.symm (yonedaEquiv b) :=
        (yonedaEquiv.symm_apply_apply b).symm
      dsimp [b']
      conv_lhs => rw [hb_eq, stdSimplex.opIso_inv_comp_opFunctor_map_yonedaEquiv_symm]
      exact yonedaEquiv.apply_symm_apply _
    exact ((Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' (yonedaEquiv b'))
      (e' := Edge.mk' (Y.opObjEquiv.symm (yonedaEquiv b))) hye).trans
      (Edge.isEquivalence_mk'_opObjEquiv_symm_iff _)).2 hb
  have := RightFibration.hasLift_of_isEquivalence (opFunctor.map q) sq' hb'
  refine ⟨⟨{ l := opFunctor.preimage ((stdSimplex.opIso ⦋1⦌).hom ≫ sq'.lift)
             fac_left := opFunctor.map_injective (by
               rw [opFunctor.map_comp, Functor.map_preimage, ← Category.assoc]
               have hι : opFunctor.map Λ[1, 1].ι ≫ (stdSimplex.opIso ⦋1⦌).hom =
                   (horn.opIsoLast 1).hom ≫ Λ[1, 0].ι := (horn.opIsoLast_hom_ι 1).symm
               rw [hι, Category.assoc, sq'.fac_left]
               simp [t'])
             fac_right := opFunctor.map_injective (by
               rw [opFunctor.map_comp, Functor.map_preimage, Category.assoc, sq'.fac_right]
               simp [b']) }⟩⟩

section Coslice

variable {K L C : SSet.{u}} {m : ℕ} {i : Fin (m + 1)}

/-- Under the standard-simplex join isomorphism `Δ[n] ⋆ Δ[m] ≅ Δ[n + m + 1]`, the induced map
`join.map (stdSimplex.map f) (stdSimplex.map g)` acts on vertices `k : Fin (n₁ + m₁ + 2)` by
evaluating `f` on the first `n₁ + 1` vertices and shifting `g` by `n₂ + 1` on the remaining
`m₁ + 1` vertices. -/
theorem join.yonedaEquiv_stdSimplexIso_inv_map_hom {n₁ n₂ m₁ m₂ : ℕ}
    (f : ⦋n₁⦌ ⟶ ⦋n₂⦌) (g : ⦋m₁⦌ ⟶ ⦋m₂⦌) (k : Fin (n₁ + m₁ + 2)) :
    yonedaEquiv ((join.stdSimplexIso.{u} n₁ m₁).inv ≫
      join.map (SSet.stdSimplex.{u}.map f) (SSet.stdSimplex.{u}.map g) ≫
      (join.stdSimplexIso n₂ m₂).hom) k =
      if hk : (k : ℕ) ≤ n₁ then
        Fin.castLE (by dsimp; omega) (f.toOrderHom ⟨k, by dsimp; omega⟩)
      else
        Fin.cast (by dsimp; omega)
          (Fin.natAdd (n₂ + 1) (g.toOrderHom ⟨k - (n₁ + 1), by dsimp; omega⟩)) := by
  set F := (join.stdSimplexIso.{u} n₁ m₁).inv ≫
    join.map (SSet.stdSimplex.{u}.map f) (SSet.stdSimplex.{u}.map g) ≫
    (join.stdSimplexIso n₂ m₂).hom
  have hval {p q : ℕ} (G : Δ[p] ⟶ (Δ[q] : SSet.{u})) (j : Fin (p + 1)) :
      yonedaEquiv G j =
        yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ j) ≫ G) 0 := by
    rw [yonedaEquiv_comp, stdSimplex.hom_app_apply]
    rfl
  rw [hval]
  by_cases hk : (k : ℕ) ≤ n₁
  · rw [dite_eq_left hk]
    have hk' : (k : ℕ) < n₁ + 1 := by omega
    have hinl : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n₁ + m₁ + 1⦌ k) ≫
        (join.stdSimplexIso.{u} n₁ m₁).inv =
        SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ ⟨k, hk'⟩) ≫
          join.inl Δ[n₁] Δ[m₁] := by
      rw [Iso.comp_inv_eq]
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ ?_
      fin_cases t
      change _ = yonedaEquiv (SSet.stdSimplex.{u}.map
        (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ ⟨k, hk'⟩) ≫
        (join.inl Δ[n₁] Δ[m₁] ≫ (join.stdSimplexIso n₁ m₁).hom)) 0
      rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply, ← hval]
      exact (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (m := m₁) ⟨k, hk'⟩).symm
    dsimp [F]
    rw [reassoc_of% hinl, join.inl_map_assoc, ← SSet.stdSimplex.map_comp_assoc]
    have hcomp : SimplexCategory.const ⦋0⦌ ⦋n₁⦌ ⟨k, hk'⟩ ≫ f =
        SimplexCategory.const ⦋0⦌ ⦋n₂⦌ (f.toOrderHom ⟨k, by dsimp; omega⟩) := by
      ext t; fin_cases t; rfl
    rw [hcomp, ← hval]
    exact join.yonedaEquiv_inl_comp_stdSimplexIso_hom (m := m₂) _
  · rw [dite_eq_right hk]
    have hk' : (k : ℕ) - (n₁ + 1) < m₁ + 1 := by omega
    have hinr : SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n₁ + m₁ + 1⦌ k) ≫
        (join.stdSimplexIso.{u} n₁ m₁).inv =
        SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋m₁⦌ ⟨k - (n₁ + 1), hk'⟩) ≫
          join.inr Δ[n₁] Δ[m₁] := by
      rw [Iso.comp_inv_eq]
      apply yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ ?_
      fin_cases t
      change _ = yonedaEquiv (SSet.stdSimplex.{u}.map
        (SimplexCategory.const ⦋0⦌ ⦋m₁⦌ ⟨k - (n₁ + 1), hk'⟩) ≫
        (join.inr Δ[n₁] Δ[m₁] ≫ (join.stdSimplexIso n₁ m₁).hom)) 0
      rw [yonedaEquiv_map, stdSimplex.objEquiv_symm_apply, ← hval]
      refine Eq.trans ?_
        (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n₁) ⟨k - (n₁ + 1), hk'⟩).symm
      ext; dsimp; omega
    dsimp [F]
    rw [reassoc_of% hinr, join.inr_map_assoc, ← SSet.stdSimplex.map_comp_assoc]
    have hcomp : SimplexCategory.const ⦋0⦌ ⦋m₁⦌ ⟨k - (n₁ + 1), hk'⟩ ≫ g =
        SimplexCategory.const ⦋0⦌ ⦋m₂⦌ (g.toOrderHom ⟨k - (n₁ + 1), by dsimp; omega⟩) := by
      ext t; fin_cases t; rfl
    rw [hcomp, ← hval]
    exact join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n₂) _

/-- Isomorphisms `i : L ≅ K` and `g : C ≅ D` intertwining diagrams `p : K ⟶ C` and `q : L ⟶ D`
via `i.hom ≫ p ≫ g.hom = q` induce an isomorphism of slices `C_{/p} ≅ D_{/q}`. -/
noncomputable def slice.mapIso {K L C D : SSet.{u}} {p : K ⟶ C} {q : L ⟶ D}
    (i : L ≅ K) (g : C ≅ D) (h : i.hom ≫ p ≫ g.hom = q) : slice p ≅ slice q where
  hom := slice.map i.hom g.hom h
  inv := slice.map i.inv g.inv (by rw [← h]; simp)
  hom_inv_id := slice.hom_ext (by simp)
  inv_hom_id := slice.hom_ext (by simp)

/-- Propositional unfolding of `SSet.slice.mapIso`. -/
lemma slice.mapIso_def {K L C D : SSet.{u}} {p : K ⟶ C} {q : L ⟶ D}
    (i : L ≅ K) (g : C ≅ D) (h : i.hom ≫ p ≫ g.hom = q) :
    slice.mapIso i g h =
      { hom := slice.map i.hom g.hom h
        inv := slice.map i.inv g.inv (by rw [← h]; simp)
        hom_inv_id := slice.hom_ext (by simp)
        inv_hom_id := slice.hom_ext (by simp) } :=
  (rfl)

@[simp, grind =]
lemma slice.mapIso_hom {K L C D : SSet.{u}} {p : K ⟶ C} {q : L ⟶ D}
    (i : L ≅ K) (g : C ≅ D) (h : i.hom ≫ p ≫ g.hom = q) :
    (slice.mapIso i g h).hom = slice.map i.hom g.hom h :=
  (rfl)

@[simp, grind =]
lemma slice.mapIso_inv {K L C D : SSet.{u}} {p : K ⟶ C} {q : L ⟶ D}
    (i : L ≅ K) (g : C ≅ D) (h : i.hom ≫ p ≫ g.hom = q) :
    (slice.mapIso i g h).inv = slice.map i.inv g.inv (by rw [← h]; simp) :=
  (rfl)

namespace coslice

/-- The canonical comparison morphism `(C_{p/})ᵒᵖ ⟶ Cᵒᵖ_{/pᵒᵖ}` sending the universal cocone
`K ⋆ C_{p/} ⟶ C` to its opposite cone `(C_{p/})ᵒᵖ ⋆ Kᵒᵖ ⟶ Cᵒᵖ` along `SSet.join.opIso`. -/
noncomputable def opCosliceToSlice {K C : SSet.{u}} (p : K ⟶ C) :
    opFunctor.obj (coslice p) ⟶ slice (opFunctor.map p) :=
  slice.homEquiv.symm
    ⟨(join.opIso K (coslice p)).inv ≫ opFunctor.map (homEquiv (𝟙 (coslice p))).val, by
      rw [← join.opFunctor_map_inl_comp_opIso_hom_assoc, Iso.hom_inv_id_assoc,
        ← opFunctor.map_comp, (homEquiv (𝟙 (coslice p))).property]⟩

/-- Propositional unfolding of `SSet.coslice.opCosliceToSlice`. -/
lemma opCosliceToSlice_def {K C : SSet.{u}} (p : K ⟶ C) :
    opCosliceToSlice p =
      slice.homEquiv.symm
        ⟨(join.opIso K (coslice p)).inv ≫ opFunctor.map (homEquiv (𝟙 (coslice p))).val, by
          rw [← join.opFunctor_map_inl_comp_opIso_hom_assoc, Iso.hom_inv_id_assoc,
            ← opFunctor.map_comp, (homEquiv (𝟙 (coslice p))).property]⟩ :=
  (rfl)

/-- The comparison morphism `(C_{p/})ᵒᵖ ⟶ Cᵒᵖ_{/pᵒᵖ}` intertwines the opposite coslice projection
with the slice projection. -/
-- Not `@[simp]`: `SSet.slice.comp_π` rewrites the left-hand side.
@[reassoc]
lemma opCosliceToSlice_π {K C : SSet.{u}} (p : K ⟶ C) :
    opCosliceToSlice p ≫ slice.π (opFunctor.map p) = opFunctor.map (π p) := by
  dsimp [opCosliceToSlice]
  rw [slice.comp_π, Equiv.apply_symm_apply, ← join.opFunctor_map_inr_comp_opIso_hom_assoc,
    Iso.hom_inv_id_assoc, ← opFunctor.map_comp, ← comp_π, Category.id_comp]

/-- Under the universal properties of slices and coslices, postcomposing `Fᵒᵖ : Yᵒᵖ ⟶ (C_{p/})ᵒᵖ`
with `SSet.coslice.opCosliceToSlice p` reverses the corresponding join map `K ⋆ Y ⟶ C` along
`SSet.join.opIso K Y`. -/
lemma homEquiv_comp_opCosliceToSlice {Y K C : SSet.{u}} (p : K ⟶ C) (F : Y ⟶ coslice p) :
    (slice.homEquiv (opFunctor.map F ≫ opCosliceToSlice p)).val =
      (join.opIso K Y).inv ≫ opFunctor.map (homEquiv F).val := by
  dsimp [opCosliceToSlice]
  rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, ← cancel_epi (join.opIso K Y).hom,
    Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_id opFunctor K,
    ← join.opFunctor_map_map_comp_opIso_hom_assoc, Iso.hom_inv_id_assoc, ← opFunctor.map_comp,
    ← homEquiv_comp_coe, Category.comp_id]

/-- The comparison morphism `SSet.coslice.opCosliceToSlice p : (C_{p/})ᵒᵖ ⟶ Cᵒᵖ_{/pᵒᵖ}` is an
isomorphism. -/
instance isIso_opCosliceToSlice {K C : SSet.{u}} (p : K ⟶ C) :
    IsIso (opCosliceToSlice p) := by
  refine isIso_of_yoneda_map_bijective _ fun Y ↦ ⟨fun f₁ f₂ h ↦ ?_, fun g ↦ ?_⟩
  · dsimp at h
    let g' (f : Y ⟶ opFunctor.obj (coslice p)) : Y.op ⟶ coslice p :=
      opFunctor.preimage (opFunctorCompOpFunctorIso.hom.app Y ≫ f)
    have hg' (f : Y ⟶ opFunctor.obj (coslice p)) :
        f = opFunctorCompOpFunctorIso.inv.app Y ≫ opFunctor.map (g' f) := by
      rw [Functor.map_preimage, Iso.inv_hom_id_app_assoc]
    rw [hg' f₁, hg' f₂] at h ⊢
    rw [Category.assoc, Category.assoc, cancel_epi] at h
    have h' := congrArg (fun F ↦ (slice.homEquiv F).val) h
    rw [homEquiv_comp_opCosliceToSlice, homEquiv_comp_opCosliceToSlice, cancel_epi] at h'
    rw [hom_ext (opFunctor.map_injective h')]
  · let τ' : join K Y.op ⟶ C :=
      opFunctor.preimage ((join.opIso K Y.op).hom ≫
        join.map (opFunctorCompOpFunctorIso.hom.app Y) (𝟙 K.op) ≫ (slice.homEquiv g).val)
    have hτ' : join.inl K Y.op ≫ τ' = p := by
      apply opFunctor.map_injective
      dsimp [τ']
      rw [opFunctor.map_comp, Functor.map_preimage, join.opFunctor_map_inl_comp_opIso_hom_assoc,
        join.inr_map_assoc, Category.id_comp, (slice.homEquiv g).property]
    let f' : Y.op ⟶ coslice p := homEquiv.symm ⟨τ', hτ'⟩
    refine ⟨opFunctorCompOpFunctorIso.inv.app Y ≫ opFunctor.map f', slice.hom_ext ?_⟩
    change (slice.homEquiv ((opFunctorCompOpFunctorIso.inv.app Y ≫ opFunctor.map f') ≫
      opCosliceToSlice p)).val = (slice.homEquiv g).val
    rw [Category.assoc, slice.homEquiv_comp_coe, homEquiv_comp_opCosliceToSlice]
    dsimp [f', τ']
    rw [Equiv.apply_symm_apply, Functor.map_preimage, Iso.inv_hom_id_assoc,
      ← join.map_comp_assoc, Iso.inv_hom_id_app, Category.comp_id]
    change join.map (𝟙 Y) (𝟙 K.op) ≫ (slice.homEquiv g).val = (slice.homEquiv g).val
    rw [join.map_id, Category.id_comp]

/-- The comparison isomorphism `SSet.coslice.opCosliceToSlice` is natural with respect to
functorial maps of coslices and slices. -/
@[reassoc]
lemma opCosliceToSlice_map {K L C D : SSet.{u}} {p : K ⟶ C} {q : L ⟶ D}
    (i : L ⟶ K) (g : C ⟶ D) (h : i ≫ p ≫ g = q) :
    opFunctor.map (map i g h) ≫ opCosliceToSlice q =
      opCosliceToSlice p ≫ slice.map (opFunctor.map i) (opFunctor.map g)
        (by rw [← opFunctor.map_comp, ← opFunctor.map_comp, h]) := by
  apply slice.hom_ext
  rw [homEquiv_comp_opCosliceToSlice, slice.homEquiv_comp_map_coe]
  dsimp [opCosliceToSlice]
  rw [Equiv.apply_symm_apply, ← Category.id_comp (map i g h), homEquiv_comp_map_coe,
    opFunctor.map_comp, opFunctor.map_comp]
  simp only [Category.assoc]
  rw [← cancel_epi (join.opIso L (coslice p)).hom, Iso.hom_inv_id_assoc,
    ← CategoryTheory.Functor.map_id opFunctor (coslice p),
    ← join.opFunctor_map_map_comp_opIso_hom_assoc, Iso.hom_inv_id_assoc]

/-- The projection `C_{p/} ⟶ C` from the coslice of a quasicategory has the right lifting
property with respect to the left horn inclusion `Λ[m, i] ⟶ Δ[m]` for `i < Fin.last m`. -/
theorem hasLiftingProperty_horn_ι_π [Quasicategory C] (p : K ⟶ C) (hi : i < Fin.last m) :
    HasLiftingProperty Λ[m, i].ι (π p) :=
  (leftFibration_iff_hasLiftingProperty (π p)).1 inferInstance i hi

/-- Under `SSet.coslice.opSliceIso`, the coslice `C_{p/}` is a quasicategory if and only if the
opposite slice `Cᵒᵖ_{/pᵒᵖ}` is a quasicategory. -/
theorem quasicategory_iff (p : K ⟶ C) :
    Quasicategory (coslice p) ↔ Quasicategory (slice (opFunctor.map p)) := by
  rw [quasicategory_iff_innerFibration (coslice p), ← quasicategory_op_iff,
    quasicategory_iff_innerFibration, innerFibration_iff, innerFibration_iff]
  exact innerFibrations.arrow_mk_iso_iff
    (Arrow.isoMk (opSliceIso p) (Iso.refl _) (terminalIsTerminal.hom_ext _ _))

/-- For a quasicategory `C`, a diagram `p : K ⟶ C`, a monomorphism `j : L ⟶ K`, and
`i < Fin.last m`, the restriction of cocones `C_{p/} ⟶ C_{j ≫ p/}` has the right lifting property
with respect to `Λ[m, i] ⟶ Δ[m]`. -/
theorem hasLiftingProperty_horn_ι_map [Quasicategory C] (p : K ⟶ C) (j : L ⟶ K) [Mono j]
    (hi : i < Fin.last m) :
    HasLiftingProperty Λ[m, i].ι (map j (𝟙 C) (by simp) : coslice p ⟶ coslice (j ≫ p)) :=
  (leftFibration_iff_hasLiftingProperty _).1 inferInstance i hi

/-- For a quasicategory `C`, a diagram `p : K ⟶ C`, and a monomorphism `j : L ⟶ K`, the
restriction of cocones `C_{p/} ⟶ C_{j ≫ p/}` lifts, with prescribed target, every edge whose
projection to `C` is an equivalence. -/
theorem hasLift_of_isEquivalence [Quasicategory C] (p : K ⟶ C) (j : L ⟶ K) [Mono j]
    {t : (Λ[1, 1] : SSet) ⟶ coslice p} {b : Δ[1] ⟶ coslice (j ≫ p)}
    (sq : CommSq t Λ[1, 1].ι (map j (𝟙 C) (by simp)) b)
    (hb : (Edge.mk' (yonedaEquiv (b ≫ π (j ≫ p)))).IsEquivalence) : sq.HasLift :=
  LeftFibration.hasLift_of_isEquivalence _ sq
    ((Edge.isEquivalence_map_iff_of_leftFibration (π (j ≫ p)) _).1
      ((Edge.isEquivalence_iff_of_edge_eq
        (by rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, yonedaEquiv_comp])).2 hb))

end coslice

end Coslice

/-! ### Non-vacuity and separating witnesses on nontrivial carriers -/

/-- Every standard simplex `Δ[n + 1]` of positive dimension has at least two distinct vertices. -/
instance stdSimplex.nontrivial_obj_zero (n : ℕ) : Nontrivial ((Δ[n + 1] : SSet.{u}) _⦋0⦌) :=
  ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1, fun h ↦
    absurd (stdSimplex.obj₀Equiv.symm.injective h) (by simp)⟩

/-- The coherent isomorphism `coherentIso` has distinct source and target vertices `x₀ ≠ x₁`. -/
instance coherentIso.nontrivial_obj_zero : Nontrivial (coherentIso.{u} _⦋0⦌) :=
  ⟨coherentIso.x₀, coherentIso.x₁, fun h ↦ by
    have h' : WalkingIso.zero.{u} = WalkingIso.one.{u} :=
      congrArg (fun z : ComposableArrows WalkingIso.{u} 0 ↦ z.obj 0) h
    have h'' := congrArg WalkingIso.equivBool h'
    simp [WalkingIso.equivBool, WalkingIso.zero, WalkingIso.one] at h''⟩

/-- Sharpness of the equivalence hypothesis in `SSet.Quasicategory.hornFilling_last` on the
nontrivial quasicategory `Δ[1]`: there exists a final outer horn `Λ[2, Fin.last 2] ⟶ Δ[1]` whose
final edge is the non-equivalence `0 → 1` and which admits no filler `Δ[2] ⟶ Δ[1]`. -/
theorem stdSimplex.exists_horn₂₂_no_filler :
    ∃ σ₀ : (Λ[2, Fin.last 2] : SSet.{u}) ⟶ Δ[1],
      ¬ (Edge.mk' (σ₀.app _ (horn.edge 2 (Fin.last 2) (Fin.castSucc (Fin.last 1)) (Fin.last 2)
          (Fin.le_last _) (by simp)))).IsEquivalence ∧
        ¬ ∃ σ : Δ[2] ⟶ Δ[1], σ₀ = Λ[2, Fin.last 2].ι ≫ σ := by
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let e₀₁ : Edge v₀ v₁ := Edge.mk (yonedaEquiv (𝟙 Δ[1]))
    (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
    (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  let f : ∀ (j : Fin 3) (_ : j ≠ Fin.last 2), (Δ[1] : SSet.{u}) ⟶ Δ[1] := fun j _ ↦
    ![yonedaEquiv.symm e₀₁.edge, yonedaEquiv.symm (Edge.id v₁).edge, 𝟙 Δ[1]] j
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk ⊢
    simp [f, stdSimplex.δ_comp_yonedaEquiv_symm, -Edge.id_edge]
  refine ⟨hf.desc, ?_, ?_⟩
  · have hedge : horn.edge.{u} 2 (Fin.last 2) (Fin.castSucc (Fin.last 1)) (Fin.last 2)
        (Fin.le_last _) (by simp) =
        (horn.ι (Fin.last 2) 0 (by decide)).app _ (yonedaEquiv (𝟙 Δ[1])) := by
      refine (horn.ι_app_edge (Fin.last 2) 0 (by decide) 0 1 (Fin.zero_le _)).symm.trans
        (congrArg _ ?_)
      ext k
      fin_cases k <;> rfl
    have happ : hf.desc.app _ (horn.edge 2 (Fin.last 2) (Fin.castSucc (Fin.last 1)) (Fin.last 2)
        (Fin.le_last _) (by simp)) = e₀₁.edge := by
      rw [hedge, hf.desc_app_ι_app, ← yonedaEquiv_comp, Category.id_comp]
      exact yonedaEquiv.apply_symm_apply _
    rw [Edge.isEquivalence_iff_of_edge_eq (e' := e₀₁) (by rw [Edge.mk'_edge, happ])]
    intro he
    have hne : Nonempty (Edge v₁ v₀) := ⟨he.invStruct.inv⟩
    rw [stdSimplex.nonempty_edge_iff] at hne
    exact absurd hne (by decide)
  · rintro ⟨σ, hσ⟩
    have hd₀ : (Δ[1] : SSet.{u}).δ 0 (yonedaEquiv σ) = e₀₁.edge := by
      simpa [f] using hf.δ_yonedaEquiv_of_desc_eq hσ 0 (by decide)
    have hd₁ : (Δ[1] : SSet.{u}).δ 1 (yonedaEquiv σ) = (Edge.id v₁).edge := by
      simpa [f, -Edge.id_edge] using hf.δ_yonedaEquiv_of_desc_eq hσ 1 (by decide)
    have hv₀ : yonedaEquiv σ 0 = 1 := by
      have := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ s 0) hd₁
      simpa [v₁, SimplicialObject.σ_def, stdSimplex.δ_apply] using this
    have hv₁ : yonedaEquiv σ 1 = 0 := by
      have := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ s 0) hd₀
      simpa [e₀₁, stdSimplex.δ_apply] using this
    have hle : yonedaEquiv σ 0 ≤ yonedaEquiv σ 1 :=
      stdSimplex.monotone_apply (yonedaEquiv σ) (by decide)
    rw [hv₀, hv₁] at hle
    exact absurd hle (by decide)

/-- Non-vacuity of `SSet.Quasicategory.hornFilling_last` on the nontrivial quasicategory
`coherentIso`: its forward edge between distinct vertices `x₀ ≠ x₁` is an equivalence, and every
final outer horn `Λ[n + 2, Fin.last (n + 2)] ⟶ coherentIso` admits a filler. -/
theorem coherentIso.hornFilling_last :
    coherentIso.x₀.{u} ≠ coherentIso.x₁ ∧ coherentIso.hom.{u}.IsEquivalence ∧
      ∀ (n : ℕ) (σ₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ coherentIso.{u}),
        ∃ σ : Δ[n + 2] ⟶ coherentIso.{u}, σ₀ = Λ[n + 2, Fin.last (n + 2)].ι ≫ σ := by
  refine ⟨?_, coherentIso.invStructHom.isEquivalence, fun n σ₀ ↦
    Quasicategory.hornFilling_last σ₀ (Edge.isEquivalence_of_kanComplex _)⟩
  intro h
  have h' : WalkingIso.zero.{u} = WalkingIso.one.{u} :=
    congrArg (fun z : ComposableArrows WalkingIso.{u} 0 ↦ z.obj 0) h
  have h'' := congrArg WalkingIso.equivBool h'
  simp [WalkingIso.equivBool, WalkingIso.zero, WalkingIso.one] at h''

/-- Strict separation of left fibrations from right fibrations on `Δ[1]`: the coslice projection
`(Δ[1])_{1/} ⟶ Δ[1]` under the terminal vertex `1` is a left fibration, but is not a right
fibration. -/
theorem coslice.not_rightFibration_π_const_one :
    LeftFibration (coslice.π (SSet.const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) :
        Δ[0] ⟶ Δ[1])) ∧
      ¬ RightFibration (coslice.π (SSet.const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) :
        Δ[0] ⟶ Δ[1])) := by
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let p : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const v₁
  refine ⟨inferInstance, fun hR ↦ ?_⟩
  have := (rightFibration_iff_hasLiftingProperty (coslice.π p)).1 hR (1 : Fin 2) (by decide)
  let c₁ : (coslice p) _⦋0⦌ := coslice.objEquiv.symm ⟨SSet.const v₁, comp_const _ _⟩
  have hc₁ : (coslice.π p).app _ c₁ = v₁ := by
    simp [c₁, comp_const, yonedaEquiv_const]
  obtain ⟨g, -, hg⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁ (coslice.π p) c₁
    (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) (by
      rw [hc₁]
      exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  let c₀ : (coslice p) _⦋0⦌ := (coslice p).δ 1 g
  have hc₀ : join.inr Δ[0] Δ[0] ≫ (coslice.objEquiv c₀).val = SSet.const v₀ := by
    have hπ : (coslice.π p).app _ c₀ = v₀ := by
      rw [show (coslice.π p).app _ c₀ = (Δ[1] : SSet.{u}).δ 1 ((coslice.π p).app _ g) from
        δ_naturality_apply (coslice.π p) 1 g, hg]
      exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
    apply yonedaEquiv.injective
    rw [← coslice.π_app, hπ, yonedaEquiv_const]
  have hne : Nonempty (Edge v₁ v₀) :=
    ⟨join.coneEdgeEquiv v₀ v₁ ⟨(coslice.objEquiv c₀).val, (coslice.objEquiv c₀).property, hc₀⟩⟩
  rw [stdSimplex.nonempty_edge_iff] at hne
  exact absurd hne (by decide)

/-- Dual strict separation on `Δ[1]`: the slice projection `(Δ[1])_{/0} ⟶ Δ[1]` over the initial
vertex `0` is a right fibration, but is not a left fibration. -/
theorem slice.not_leftFibration_π_const_zero :
    RightFibration (slice.π (SSet.const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) :
        Δ[0] ⟶ Δ[1])) ∧
      ¬ LeftFibration (slice.π (SSet.const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) :
        Δ[0] ⟶ Δ[1])) := by
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let q : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const v₀
  refine ⟨inferInstance, fun hL ↦ ?_⟩
  have := (leftFibration_iff_hasLiftingProperty (slice.π q)).1 hL (0 : Fin 2) (by decide)
  let c₀ : (slice q) _⦋0⦌ := slice.objEquiv.symm ⟨SSet.const v₀, comp_const _ _⟩
  have hc₀ : (slice.π q).app _ c₀ = v₀ := by
    simp [c₀, comp_const, yonedaEquiv_const]
  obtain ⟨g, -, hg⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₀ (slice.π q) c₀
    (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) (by
      rw [hc₀]
      exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  let c₁ : (slice q) _⦋0⦌ := (slice q).δ 0 g
  have hc₁ : join.inl Δ[0] Δ[0] ≫ (slice.objEquiv c₁).val = SSet.const v₁ := by
    have hπ : (slice.π q).app _ c₁ = v₁ := by
      rw [show (slice.π q).app _ c₁ = (Δ[1] : SSet.{u}).δ 0 ((slice.π q).app _ g) from
        δ_naturality_apply (slice.π q) 0 g, hg]
      exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
    apply yonedaEquiv.injective
    rw [← slice.π_app, hπ, yonedaEquiv_const]
  have hne : Nonempty (Edge v₁ v₀) :=
    ⟨join.coneEdgeEquiv v₀ v₁ ⟨(slice.objEquiv c₁).val, hc₁, (slice.objEquiv c₁).property⟩⟩
  rw [stdSimplex.nonempty_edge_iff] at hne
  exact absurd hne (by decide)

end SSet
